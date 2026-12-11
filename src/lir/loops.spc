// The loop transforms of an optimizing build, on innermost loops, by copying a loop's blocks.
//
// Full unrolling: a loop whose trip count the body's constants fix is peeled that many times, when the
// copies' instructions that do not fold (`LoopOpt::residual`) fit the budget. Each copy of the loop's
// blocks runs one iteration and continues into the next copy, the last one into the loop itself: any peel
// count keeps the body's meaning, and the exact one leaves the loop unreachable. The optimizer's next walk
// forwards each copy's parameters, folds its exit test, and the rebuild drops the loop (GCC's complete
// peeling, LLVM's full unrolling).
//
// A loop qualifies when it holds no other loop, has a preheader and one back edge, no value it defines is
// used outside it (each one leaves through an edge's arguments), it holds no inline assembly (whose labels
// a copy would repeat), and its header or latch ends in a branch on an integer comparison of a constant
// with a header parameter, or that parameter plus or minus a constant, the parameter starting at a
// constant and stepping by that addition. Its iterations then follow by the evaluator's own arithmetic.
//
// Final values (LLVM's IndVarSimplify exit values over SCEV's chains of recurrences, GCC's final value
// replacement): a loop whose instructions have no effect and cannot trap, which leaves only by a branch on
// a comparison of a counter (a header parameter stepping by a constant) plus an invariant with a bound it
// does not define, goes when each value it leaves with is a polynomial of the iteration. The facts of
// each value (`Poly`) follow its operations: a constant or invariant is of degree 0; a header parameter
// that steps by itself plus a polynomial that does not read it (`lin`) is one degree above that polynomial,
// resolved in rounds, so a chain of accumulators of any order resolves; sums, differences and products add
// or take the larger degree; a conversion keeps the bits it keeps (an extension keeps the polynomial when
// the interval of its integer values fits); an exact right shift divides it; a select whose condition the
// intervals decide (the counter's run from its start to the bound) takes that side, one on an invariant
// condition either. A header parameter that steps by an `xor` with an invariant alternates between two
// values, and so does any value of such ones and invariants: it leaves with its value on the iteration
// the trip count's parity gives. A loop that runs while a value is not 0, the value losing its lowest set
// bit per iteration (`x &= x - 1`) or shifting right by 1, counts its iterations by `popcnt` or the bit
// length (`clz`): LLVM's loop idiom recognition of bit counts. A block that replaces the loop computes the values the loop's instructions take on
// iterations 0 to the degree (copies of them, so any combination of these operations works), takes their
// differences (the polynomial's coefficients in the binomial basis), and sums each coefficient times the
// binomial of the trip count, its factorial's twos shifted out (`lshr.exact`) in a type twice as wide and
// its odd part multiplied out by its inverse: exact modulo the value's bits. The trip count, from the
// start, the step and the bound, is 0 when the start is past the bound; a bound that would let the
// counter wrap past it takes a guard that runs the loop instead. A loop around one that went is innermost
// in the next round, and its own analysis reads the block's arithmetic: nested sums go too.
//
// Vectorization (LLVM's LoopVectorize, GCC's tree-vectorize, for the simplest of their loops): a loop of
// a header that tests `i <u n` (or `i <s n` from a constant of at least 0) and one block that steps `i`
// by 1, whose other values are loads and stores of `base[i]` (each `base` the loop does not define), loads
// of one place the loop's stores keep apart from (their alias classes; the copy loads it once before
// its iterations, which run only when the body would),
// lane-wise arithmetic of them and of values defined before the loop, and reductions (a header parameter
// the block only combines with one such value by an integer `add`, `and`, `or` or `xor`, or a float
// `fadd` when the build allows reassociation) gets a copy that runs 16 bytes of lanes at a time,
// `vector` copies of them interleaved (fewer when the reductions' lanes would take more than
// `Package.vec_accs` registers), while at least that many iterations are left; the loop runs the rest. A
// guard before the copy tests the count by a branch of its own, then checks, in a block that branch
// alone enters, that each stored range overlaps no other range the loop reads or writes through
// another base (same base, same element: an update in place). A loop of up
// to ILV_SIZE instructions that does not vectorize (a 64-bit product, a lane of 8 bytes on a 16-byte
// vector's terms) runs `vector` scalar copies of its body the same way (LLVM's interleaving at a vector
// factor of 1): each instruction's copies together, so their loads and stores pair (`ldp`, `stp`). Its
// counter may be narrower than a pointer or count down to 0 (`r *= b` while `e != 0`), each copy reads its
// own counter value, and a reduction may combine a value from before the loop.
//
// Beyond that shape: a load through every 2nd or 4th element unzips its vectors (`vunzip`); a group of
// stores that writes every element of such a step zips its vectors and stores them whole (`vziplo`,
// `vziphi`: `store_groups`); a header parameter that a select of a lane value and itself on their
// comparison updates is a min or max reduction (`minmax`); the counter truncated is a lane value (a splat
// plus each lane's iteration); a body with one branch whose sides meet again runs both as selects
// (`linearize`). Where the target converts vectors and shifts their lanes in registers (`Package.vops`),
// a plan mixes lane widths up to a factor of two (narrower vectors fill half a register), converts and
// shifts. `SC_VEC_REPORT=1` prints why each loop that stays scalar does (a debugging aid).
//
// Lane counts (`count_lanes`): a counted loop that adds the count of the set lanes of lane masks to an
// integer (`c += mask.count()`, a `reduce_add` of the masks negated) adds the masks to lane accumulators
// in an inner loop that runs at most as many iterations as a lane counts (255 for bytes); a block between
// its runs adds the accumulators' lanes to the integer by a widening sum. The vectorizer keeps a scalar
// loop's count of flags the same way (`c += (x == v) as T`, `if x == v { c += 1 }`: `count_bytes`,
// `cond_count`): the accumulators are vectors of the flags' masks' lanes, the guard bounds the vector
// iterations of one entry, and the vector loop's exit adds the lanes to the sum (`lanes_sum`) and enters
// the guard again after a full run.
//
// Rotation (LLVM's LoopRotate, GCC's loop header copying): a loop whose header only tests whether to run
// the body gets a copy of the header the latch enters instead, so each iteration ends in one conditional
// branch back into the body rather than a jump to the test. The header stays as the test before the
// first iteration. The values the header defines that the body uses enter the body as its parameters,
// from the header and from the copy.
import lir::ir as *;
import lir::eval as le;
import lir::verify as lv;
import ir::core as core;
import ast::ast as ast;
import stdlib;
import std::spec::arith as arith;

/// A loop peels at most MAX_PEEL times.
pub(package) const MAX_PEEL: u32 = 32;
// `LoopOpt::residual` follows a chain of RESIDUAL_PASSES instructions of the counter.
const RESIDUAL_PASSES: u32 = 4;
// At most MAX_OUT of a loop's values are used outside it (`LoopOpt::close`).
const MAX_OUT: usize = 32;
// A vectorized loop interleaves at most MOD_COPIES vectors to cover a modulo address's lanes (`vcopies`).
const MOD_COPIES: u32 = 8;
// An early exit's aligned-block loads (`vblk`) read at most BLOCK_BYTES per vector iteration: a block that
// never crosses a page (MEM_BLOCK).
const BLOCK_BYTES: u32 = 64;
// A loop versions on at most MAX_CHECKS bounds checks; a vectorized loop checks at most MAX_CHECKS pairs
// of ranges.
const MAX_CHECKS: usize = 8;
// The most edges of a switch `linearize_switch` takes.
const SWITCH_SIDES: usize = 8;
// `LoopOpt::inv_expr` reads sums of invariants at most INV_DEPTH deep.
const INV_DEPTH: u32 = 3;
// The fewest bytes of a vector the vectorizer makes; it makes the target's widest (`LoopOpt.vbytes`).
const VBYTES: u32 = 16;
// The blocks of a chain unroll and jam takes before or after the inner loop (`jam_chain`).
const JAM_CHAIN: u32 = 4;
// The fewest lanes an iteration of an interleaved vector loop covers (lanes times copies) for one vector at a
// time to run what it leaves, as LLVM's vectorizer chooses: past fewer, at most a few scalar iterations are left
// (but where one masked iteration runs the rest, `masked_tail`).
const EPI_LANES: u32 = 16;
// `zero_lanes` follows at most ZERO_DEPTH operations.
const ZERO_DEPTH: u32 = 4;
// `LoopOpt::flag_bytes` follows at most FLAG_DEPTH operations.
const FLAG_DEPTH: u32 = 4;
// The fewest lanes of a vector loop that runs what it leaves as one masked iteration (`masked_tail`): with
// fewer, the at most 3 scalar iterations it replaces cost less than its lane comparison, predicated accesses
// and selects.
const TAIL_LANES: u32 = 8;
// The most instructions of a loop's body the vectorizer interleaves as scalars.
const ILV_SIZE: u32 = 12;
// `LoopOpt::guard_le` reads at most GUARD_UP blocks before a preheader, GUARD_AND conditions of each.
const GUARD_UP: u32 = 4;
const GUARD_AND: u32 = 16;
// `min_of_len` reads minimums of lengths GUARD_MIN deep.
const GUARD_MIN: u32 = 8;
// `cold` follows at most COLD_HOPS blocks.
const COLD_HOPS: u32 = 3;
// Final values: loops of at most CF_SIZE instructions, values of degree at most CF_DEG.
const CF_SIZE: u32 = 256;
const CF_DEG: u32 = 8;
// General multi-branch DAG if-conversion (`linearize_dag`): bounded body blocks and edges.
const DAG_MAX: usize = 16;
const DAG_EDGES: usize = 64;

// No condition (`LoopOpt::minmax`).
const NONE16: u16 = 0xFFFF;

// How the copies of a partially unrolled loop keep a header parameter (`LoopOpt.ured`).
const RED_NONE: u8 = 0; // each copy takes the value the copy before passes back
const RED_ID: u8 = 1; // a reduction: an accumulator per copy, the others from the operation's identity
const RED_SAME: u8 = 2; // a reduction of an idempotent operation: the others from the parameter's own start

// What a vectorized loop's instruction is (`LoopOpt.vk`).
const VK_STEP: u8 = 1; // the counter's step
const VK_ADDR: u8 = 2; // `base + i * size + offset`
const VK_LANE: u8 = 3; // a lane value: a load or arithmetic
const VK_STORE: u8 = 4;
const VK_RED: u8 = 5; // a reduction's update
const VK_INV: u8 = 6; // a load of an address the loop does not define, which no store of it touches
const VK_MASK: u8 = 7; // a comparison of lane values, or `and`/`or` of two: a select's condition
const VK_GADDR: u8 = 8; // `base + lane value * size + offset`: a gathered load's or a scattered store's address
const VK_RCMP: u8 = 9; // the comparison of a min or max reduction's select (`minmax`)
// A counter narrower than a pointer extended to a pointer's width without wrapping in the loop: an index
// of the addresses it alone feeds (`VK_ADDR`)
const VK_XIV: u8 = 10;
// A part of an idiom (`idioms`) or of a widening sum (`widening`) that only it reads: its root computes it.
const VK_IDI: u8 = 11;
// A truncation of an absolute difference to its narrow lanes (`abs_diff`): a lane value, the root's vector.
const VK_TLANE: u8 = 12;
// The counter subtracted from a pointer-wide value from before the loop (`n - 1 - i`): an index of the
// addresses it alone feeds (`VK_RADDR`).
const VK_RIDX: u8 = 13;
// `base + (k - i) * size + offset`: a vector access of the elements below, its lanes reversed (`vreverse`).
const VK_RADDR: u8 = 14;
// The counter (or its extension, `VK_XIV`) modulo a constant `K` (`i % K`, `i & (K - 1)`): an index of the
// addresses it alone feeds (`VK_MADDR`).
const VK_MIDX: u8 = 15;
// `base + (i % K) * size + offset`: a vector access of consecutive elements, which wraps in no vector when
// the copies' lanes divide `K` and the counter's start (`vmodk`); each element again `K` iterations on, in
// order (`l[i % K] += x`).
const VK_MADDR: u8 = 16;
// A `T_PTR` load of an invariant address used as a `VK_ADDR` base, hoisted after overlap checks.
const VK_INVP: u8 = 17;
// A last-match carried select (`if c { acc = x }`): tracks `(val, pos)` vectors and picks the max-pos hit at exit.
const VK_LM: u8 = 18;
// An `O_ASSUME` instruction or pure instruction inside a loop body whose only uses feed `O_ASSUME`.
const VK_ASSUME: u8 = 19;

// The idioms a plan computes at the narrow lanes (`LoopOpt.vid`): a saturating sum, an absolute difference
// of zero-extended or of sign-extended lanes.
const ID_SAT: u8 = 1;
const ID_ABSD: u8 = 2;
const ID_ABSDS: u8 = 3;
// A checked sum or difference saturated on its overflow flag (`sat_ovf`): unsigned difference, signed sum,
// signed difference (ID_SAT the unsigned sum).
const ID_SATU_SUB: u8 = 4;
const ID_SATS_ADD: u8 = 5;
const ID_SATS_SUB: u8 = 6;
// A product of two zero-extended or two sign-extended values (`mul_wide`): their narrow lanes' widening
// product (`O_VMULW`), extended further when the extensions are more than twice as wide.
const ID_MULW: u8 = 7;
const ID_MULWS: u8 = 8;

// The kinds of a scan's header values (`aligned_scan`): none, a lane value, a lane mask.
const SK_NONE: u8 = 0;
const SK_LANE: u8 = 1;
const SK_MASK: u8 = 2;
const SK_ADDR: u8 = 3; // `compress_loop`: an element's address through the counter

/// The peeling's scratch, reused from body to body.
pub(package) struct VecEvent {
    pub(package) loc: Loc,
    pub(package) lanes: u32,
    pub(package) copies: u32,
    pub(package) kind: str<'static>,
}

pub(package) struct LoopOpt {
    owner: Vector<u32>, // per instruction, its block
    powner: Vector<u32>, // per block parameter, its block
    inl: Vector<bool>, // per block, whether it is in the loop at hand
    lblocks: Vector<u32>, // the loop's blocks, in body order
    imap: Vector<u32>, // per instruction of the loop, its value in the copy at hand
    pmap: Vector<u32>, // per block parameter of the loop, the copy's
    bmap: Vector<u32>, // per block of the loop, the copy's
    uses: Vector<Value>,
    edges: Vector<u32>,
    args: Vector<Value>,
    lout: Vector<Value>, // the loop's values the blocks outside it use (`close`)
    tgts: Vector<u32>, // the loop's exit targets
    tmask: Vector<u32>, // per exit target, bitmask of `lout` values read by blocks it dominates
    lbase: Vector<u32>, // per exit target, its landing block's first parameter for its `tmask` values (NONE: none)
    tgt_of: Vector<u32>, // per block, the exit target that dominates its uses of `lout` (NONE: no use)
    tused: Vector<bool>, // per block, whether it is an exit target `tgt_of` names
    tblk: Vector<u32>, // the blocks `tgt_of` names a target for, in order
    bmask: Vector<u32>, // per block in `tblk`, bitmask of `lout` values it reads
    lmask: u32, // active exit target's `tmask` during `land_edges` and `relanded`
    inl_at: Vector<u32>, // the blocks `shape` marked in `inl`
    // Per header of a candidate loop, the blocks before the transforms (`xnb` of them) outside the loop that
    // read its values: `xs[xs_at[h]..xs_at[h + 1]]` (`close_index`). Per candidate done since that changed
    // the body (`close_step`): its header, its blocks a transform may have changed (`xb[..]`) and the blocks
    // it made; `xcur` the first block the candidate at hand made, `xscan` the blocks `close_plan` reads.
    xs_at: Vector<u32>,
    xs: Vector<u32>,
    ps_at: Vector<u32>, // per block before the transforms, the blocks then with an edge into it: `ps[..]`
    ps: Vector<u32>,
    xnb: u32,
    xdone: Vector<(u32, u32, u32, u32, u32)>,
    xb: Vector<u32>,
    xof: Vector<u32>, // per block before the transforms, the `xdone` entry whose `xb` holds it (NONE: none)
    xchain: Vector<u32>, // per `xdone` entry, the enclosing `xdone` entry it shadowed in `xof` (NONE: none)
    xloose: Vector<u32>, // the `xdone` entries of the candidates no transform changed
    xseen: Vector<u32>, // per `xdone` entry, the last `close_scan` that took it (`xstamp`)
    xstamp: u32,
    xcur: u32,
    xscan: Vector<u32>,
    xdom: Vector<bool>, // per block, whether `close_index` reads its uses
    xord: Vector<u32>, // per preorder number of the dominator tree, its block (`close_index`)
    // Per block, the block of the body before the first transform whose dominators it has: itself, a
    // copy's original, a landing block's target, a guard block's preheader.
    proxy: Vector<u32>,
    latch: u32, // the loop's block whose edge goes back to its header (`shape`)
    ctr: Value, // the counted loop's counter, a header parameter (`trip`)
    fixed: Vector<bool>, // per instruction, whether a copy computes it from constants (`residual`)
    fixed_at: Vector<u32>, // the instructions `fixed` holds true for
    // Bounds-check versioning (`checks`): the blocks whose branches the fast copy drops, the side each one
    // keeps (0: its taken edge, 1: the other), and the guard's comparisons (`n <= len` each; for a check of
    // `q << gsh + goff`, or `q << gsh + gbase` with `gbase` not VNONE, `n <= bound(len)`; of `q - gsub`,
    // `n <= len + gsub`; of `q - gsubv` with `gsubv` not VNONE, `n <= len + gsubv` after the start test
    // `gsubv <= q0`; of `q * gmul + c` with `gmul` not VNONE (`c` `gbase`, or `goff` where that is VNONE),
    // `(n - 1) * gmul + c <u len` without a wrap: `checks`).
    fixes: Vector<u32>,
    fside: Vector<u8>,
    gx: Vector<Value>,
    gy: Vector<Value>,
    gsh: Vector<u8>,
    goff: Vector<u64>,
    // Per comparison, what the guard (not `clip`, whose bound limits each value) takes off `goff`: a
    // counter stepping by `k` reaches at most `n - k` (`step_of`).
    gred: Vector<u64>,
    gbase: Vector<Value>,
    // `checks` of a condition the loop does not compute: the condition, and whether it holds on the edge
    // that does not fail (the guard requires that value).
    ginv: Vector<Value>,
    ginh: Vector<bool>,
    gsub: Vector<u64>,
    gsubv: Vector<Value>,
    gmul: Vector<Value>,
    gcond: u16,
    // `checks` of a rotated loop (`rotated_test`): the counter's header parameter index the guard tests
    // below `gn` at the start, NONE for another loop.
    grot: u32,
    // `checks`: the bounds checks the fixes drop, one against the least of two lengths (`bound_min`'s
    // select) counting as two.
    gchecks: u32,
    // `checks` of an index its form bounds (`capped`): per length `cap_len` the bound, a value from before
    // the loop (`cap_v`; VNONE: the constant `cap_k`) the index is at most, or below where `cap_x`. The
    // guard tests `cap <u len` (`cap <=u len` for `cap_x`).
    cap_len: Vector<Value>,
    cap_v: Vector<Value>,
    cap_k: Vector<u64>,
    cap_x: Vector<bool>,
    // `checks`: the exit test's bound and comparison, whether its in-loop side is the taken edge, whether
    // every check is of the counter plus a constant or a value from before the loop (`q + c <u len`);
    // `clip_ok` of that loop and its latch.
    gn: Value,
    gcmp: u16,
    gin: bool,
    gplain: bool,
    gclip: bool,
    gu: u32,
    // Persistent scratch for `collapse_outer` / `single_trip_outer` / `elide_countdown` (zero per-loop allocs).
    ot_has_inner: Vector<bool>,
    ot_reach: Vector<bool>,
    ot_pred_cnt: Vector<u32>,
    ot_pred_of: Vector<u32>,
    ot_q: Vector<u32>,
    // Rotation: the header's values the body uses (`hvals`), and per header parameter, instruction and
    // flag its index there (NONE: not used); the body's parameters' first new number and old range; the
    // header copy's parameters and instructions.
    hvals: Vector<Value>,
    hp: Vector<u32>,
    hi: Vector<u32>,
    hf: Vector<u32>,
    bnew: u32,
    bold: u32,
    blen: u32,
    cps: u32,
    cis: u32,
    ebody: u32,
    // Vectorization (`vplan`): per instruction of the loop's body its kind (VK_*, 0: none); the counter
    // parameter, the bound, whether the test is signed; the reductions' parameters, update
    // instructions and operations; the accesses (instructions); the range pairs to check; the lane
    // bytes and lanes. The copy's values (`vmap`, per interleaved copy and body instruction), the
    // splats of the values the lanes read from outside the loop (`vinv`, `vspl`).
    vk: Vector<u8>,
    viv: Value,
    vn: Value,
    vsigned: bool,
    vred: Vector<Value>,
    vrup: Vector<u32>,
    // Per reduction, 0 for an arithmetic one; for a min or max one the condition under which a lane value
    // `x` replaces the accumulator `m` (`x < m` for a min, `x > m` for a max: signed, unsigned or ordered).
    vrel: Vector<u16>,
    // Per reduction, whether it keeps its order (a float one the build does not reassociate): one scalar
    // accumulator that the update takes each lane of each copy into in turn (`vextract`).
    vord: Vector<bool>,
    // Per reduction, whether it is a float min or max with signed zeros: the lanes keep their own extreme,
    // and a result of zero (whose sign the order of equal values decides) runs the loop again from its
    // start, in order. Only for a loop that stores nothing.
    vzr: Vector<bool>,
    // Per reduction, the operation (`lane_fn`: SIMD_MIN, SIMD_MAX) of the C `fmin` or `fmax` call that
    // updates it, 0 for another: each lane keeps its own, and the exit takes the lanes into the start value
    // through the call, which orders signed zeros and skips NaNs alike in any order.
    vfr: Vector<u8>,
    // Per reduction, the update a select on a lane condition takes or skips (`cond_red`), VNONE for
    // another: the lanes take the update's operation with its operand where the select takes the update,
    // else with the operation's identity.
    vcw: Vector<u32>,
    // Per reduction, for a flag that only grows or only shrinks (`bool_red`: `f = f || c`, `f = f && c`),
    // its operation (O_OR, O_AND) with the comparison's mask lanes; 0 for another.
    vbo: Vector<u8>,
    vnv: u32, // the vector copies a vector loop interleaves (`Budgets.vector`)
    vne: bool, // the counted test is `i != n` (`counted_by`)
    // The counter counts down by 1 while it is not 0 (`counted_by`): a vector iteration runs the counter's
    // next `k` values, its lanes in the order of their elements (the reverse of the iterations').
    vrev: bool,
    // The body leaves the loop early too (`counted_by`): its branch's back edge `vback`, which runs while
    // condition `vxc` is `vxs` (true or false). A vector iteration whose lanes would leave hands its
    // iterations to the loop, which leaves at the right one.
    vexit: bool,
    vqk: u32, // the counter's constant step (1..=16): each access steps by its scale times it
    // The loop maps elements (no reduction, no early exit, no store through a base it loads through):
    // its last vector iteration runs at `n - k` (the tail block past the new preheader), over iterations
    // an earlier one ran too, and leaves the loop nothing.
    vtail: bool,
    // The loop runs what its vectors leave as one masked iteration (`masked_tail`); `vtr`, while that
    // iteration's body is made, the count of its lanes that run (else VNONE).
    vmt: bool,
    vtr: Value,
    // `tail_lanes`' values in the masked iteration at hand: the bits, then the lane masks, by lanes of 1, 2,
    // 4 and 8 bytes (VNONE: not made yet).
    vtl: [Value; 8],
    vback: u32,
    vxc: Value,
    vxs: bool,
    // The vector loop's branch whose edge out enters the block that finds the first lane that leaves
    // (`vexit_test`, `first_lane`); NONE: none.
    vxbr: u32,
    gq: u32, // `checks` of a test `i != n`: the counter's index among the header's parameters, else NONE
    // `narrow_head`: the narrow counter's index among the header's parameters (NONE: none), its type and
    // greatest value, the pointer-wide bound: `version` guards on `wn <=u wtop` and tests `q <u trunc(wn)`.
    wq: u32,
    wty: u8,
    wtop: u64,
    wn: Value,
    /// A round of the body at hand made such a copy: from then on, after each round, a header's extension of
    /// the counter that only the body reads moves to the body (`opt::Opt::sink_heads`).
    pub(package) narrowed: bool,
    /// The last `run` applied a transform (unroll, peel, version, unswitch, jam, dead-loop or final-values)
    /// that can expose newly scalarizable stack slots or threadable branches (`opt::Opt::loop_opts`).
    pub(package) exposed: bool,
    grev: bool, // `checks` of a counter down by 1 while not 0 (`gq` its index): each check of `i - 1` needs `i0 <= len`
    // `checks` of a test of the counter plus a constant (`offset_head`): the bounds `n` with `q + hoff <u n`
    // in the loop for each; empty for a test of the counter alone.
    hn: Vector<Value>,
    hoff: u64,
    vacc: Vector<u32>,
    // Contiguous loads before an early exit through no slice the loop counts (`vplan_with`): the vector
    // loop reads them as aligned blocks (MEM_BLOCK), its guard checks the alignment at the first iteration;
    // `vblkt` the pointer's integer type.
    vblk: Vector<u32>,
    vblkt: u8,
    // `apart_plan`: the loads' base and the stores' (each `base + q * scale`), their scales, and the least offset
    // and the byte past the greatest access of each; `asink` while `version` copies the loop with its
    // stores after its loads.
    abase: [Value; 2],
    ascale: [u32; 2],
    alo: [i64; 2],
    ahi: [i64; 2],
    asink: bool,
    vdummy: u32, // the slot a side's load reads when no lane picks its side (`lcl`); NONE until made
    vca: Vector<u32>,
    vcb: Vector<u32>,
    vsz: u32,
    vlanes: u32,
    vone: bool, // the plan runs scalar copies (a lane per copy)
    // `SC_VEC_REPORT=1` / `--opt-report`: why the last plan failed (`no`), and per loop `run` left
    // scalar, its header's location (later transforms renumber the instructions) and that reason.
    pub(package) report: bool,
    why: str<'static>,
    why_op: u8,
    pub(package) rejected: Vector<(Loc, String)>,
    pub(package) vectorized: Vector<VecEvent>,
    pub(package) bce_versioned: Vector<Loc>,
    // Per refusal, whether its loop took a transform that makes copies of it (interleaving, unrolling,
    // jamming): a later round's reason, about a copy, does not replace it.
    rkept: Vector<bool>,
    /// A plan made vectors wider than a register (`plan_lanes`): `lir::opt` splits them (`lir::wide`).
    pub(package) wide: bool,
    vbytes: u32, // the bytes of the vectors (`run`'s `vec`)
    vstrided: bool, // a vector load reads every 2nd or 4th element: the loop runs the last iteration
    vgroups: bool, // stores write every 2nd or 4th element, each group of them every element (`store_groups`)
    vind: Vector<u32>, // the truncations of the counter the plan reads as lanes (`vclass`)
    vctr: bool, // the plan reads the counter itself as lanes, an operand of a lane operation (`vclass`)
    vptr: u32, // the plan's pointer bytes
    vpre: u32, // the plan's preheader (`counted_slice`)
    vctrv: Vector<Value>, // per copy, the counter's lanes (`vector_ctr`)
    // The counter's next value when the body also reads it as a value (VNONE when not), and per copy its
    // lanes: the counter's lanes stepped.
    vstep: Value,
    vstepv: Vector<Value>,
    // The header parameters that step by a constant (inductions), their steps, and per induction and copy
    // their lanes: the start value plus the counter's iterations times the step (`ind_at`, `vector_ramp`).
    vivp: Vector<Value>,
    // First-order recurrences (`first_order`): the header parameters that take a lane value `vfox` of the
    // body each iteration, and per recurrence and copy (`vnc` copies) their lanes: the value's lanes one
    // iteration back, the last of the copy before (or of the vector loop's parameter) then the copy's own
    // but its last (`vslide`).
    vfop: Vector<Value>,
    vfox: Vector<Value>,
    // Carried modulo accumulators (`carry`): per one, its body access's address and offset; the copies'
    // values as the vector loop's body runs.
    vcar: Vector<(Value, u32, u16)>,
    vcur: Vector<Value>,
    vfov: Vector<Value>,
    vivk: Vector<u64>,
    vivv: Vector<Value>,
    // Per induction, its step when a value from before the loop (VNONE: the constant `vivk`), and whether
    // it steps down by it.
    vivs: Vector<Value>,
    vivn: Vector<bool>,
    vnc: u32, // the copies the vector loop being built interleaves
    vqc: Vector<Value>, // scalar copies: each copy's counter value
    vic: Vector<u64>, // the order the copies' instructions go in: copy << 32 | body instruction
    vlord: Vector<u32>, // the body's instructions in the vector loop's order (`ahead_load`)
    vpow: Vector<Value>, // scalar copies: per reduction, the power its invariant factor takes (`vpowers`), VNONE
    vmax: u32, // the bytes of the widest vector of the target (`run`); `vbytes` the plan's
    vmin: u32, // the narrowest lane's bytes; `vsz` the widest's (at most twice as wide: `lane_size`)
    /// How the target converts vectors and shifts their lanes (`Package.vops`): with VOPS_SOME or
    /// VOPS_ALL a plan may mix lane widths and shift.
    pub(package) vops: u8,
    /// Whether the target joins two accesses of adjacent bytes (`Package.apairs`): the copies of each
    /// access go together (`vectorize`).
    pub(package) apairs: bool,
    /// The lane sizes whose vectors the target multiplies to their high halves (`Package.vec_mulh`): a plan
    /// divides such lanes by a constant.
    pub(package) vmulh: u8,
    /// The vector registers the reductions may hold over all the copies (`Package.vec_accs`, 0: no bound):
    /// `vcopies`.
    pub(package) vaccs: u32,
    /// The vector registers the generator gives the body's values that live past their block
    /// (`Package.vec_homes`, or `Package.vec_homes_call` of a body that calls; 0: no bound) and those it
    /// keeps beside for a block's own values (`Package.vec_temps`): `split_plan`.
    pub(package) vhomes: u32,
    pub(package) vtemps: u32,
    /// How the target computes a minimumNumber of float vectors (`Package.vminnum`): `num_red`.
    pub(package) vminnum: u8,
    /// Per symbol of the body, the vector operation a call of it computes per lane (`lane_fn`), 0 for none.
    pub(package) vfn: Vector<u8>,
    /// The target computes fused multiply-adds of float vectors in registers (`Package.vfloat` and
    /// `Package.fma`): an `O_FMA` is a lane operation (SIMD_FMA).
    pub(package) vfma: bool,
    /// The target computes C's `fmin` and `fmax` of float vectors in registers (`Package.vfloat`): a
    /// reduction by `f32::maximum` or `minimum` keeps its lanes' SIMD_MAXIMUM or SIMD_MINIMUM (`ieee_red`).
    pub(package) vfloat: bool,
    /// The target rounds float vectors halfway away from zero in one instruction (`Package.vround_away`).
    pub(package) vrnda: bool,
    /// The lane sizes whose saturating sums the target computes in registers (`Package.vec_sat`), a bit per
    /// size in bytes (1, 2, 4).
    pub(package) vsat: u8,
    /// The lane sizes whose absolute differences the target computes in registers (`Package.vec_absd`).
    pub(package) vabsd: u8,
    /// The lane sizes whose `clz`, `popcnt` and `bswap` the target computes in registers (`Package.vec_bits`).
    pub(package) vbits: u32,
    /// The target, or a run-time copy level (`Package.copy_flags`), counts a scalar's set bits in one
    /// instruction: a count of lanes past one byte the vector registers do not compute stays scalar
    /// (`swar_count`).
    pub(package) vpopcnt: bool,
    /// The target looks up bytes by a vector of indices in registers (`Package.vtbl`): a count of lanes the
    /// vector registers do not compute is by a table of nibbles (`nibble_count`), where cheaper.
    pub(package) vtbl: bool,
    /// The target governs vector loads and stores by a lane comparison's predicate (`Cpu.vpred`): a vector
    /// loop of one copy runs what it leaves as one masked iteration (`masked_tail`).
    pub(package) vpred: bool,
    /// The start-up tests whether the processor has SVE (`Package.sve_byte`) and the body lacks `vpred`: a
    /// masked last iteration runs where it does (`SYS_SVE`), the scalar loop elsewhere.
    pub(package) vsve: bool,
    /// The target makes the bits of a 16-byte lane mask of bytes in one instruction (`Package.mask_bits`):
    /// an unbounded scan's lane masks become bits so (`scan_bits`).
    pub(package) vmsk: bool,
    /// The cost of a permutation of three vectors' lanes in registers, 0 for none (`Package.vec_perm3`):
    /// groups of every third element load and store through them.
    pub(package) vperm3: u8,
    /// The widening sums the target computes in registers (`Package.vec_sumw`, `sumw_bit`).
    pub(package) vsumw: u16,
    /// The cost of a group-of-3 load's field, 0 for `vperm3` after the loads (`Package.vec_ld3`).
    pub(package) vld3: u8,
    /// The widening products the target computes in registers (`Package.vec_mulw`).
    pub(package) vmulw: u16,
    /// The dot products the target computes in registers (`Package.vec_dot`).
    pub(package) vdot: u16,
    // Per instruction of the body, the idiom it is the root of (ID_*, 0: none) and its narrow operands
    // (`vida`, `vidb`; VNONE for the constant `vidk`).
    vid: Vector<u8>,
    vida: Vector<Value>,
    vidb: Vector<Value>,
    vidk: Vector<u64>,
    vtried: bool, // the plan took an idiom or a widening sum
    vnoid: bool, // the plan takes neither (`vplan`'s second try)
    // Per reduction, for a widening sum, its accumulators' lane bytes (0: its own lanes), the narrow value it
    // sums and that value's lane bytes; for a count of a flag (`count_red`), the flag and its mask's lane
    // bytes as both.
    vwa: Vector<u32>,
    vrn: Vector<Value>,
    vwn: Vector<u32>,
    // Per reduction, for a dot product (a widening sum of a widening product, `O_VDOT`), its product's
    // instruction index in the body plus 1 (`vid`, `vida`, `vidb`, `vidk`); 0: none. `vdot_at`: the last
    // `widening` call's.
    vdr: Vector<u32>,
    vdot_at: u32,
    vmodk: u32, // the greatest common divisor of the modulo addresses' `K` and the counter's start (`VK_MIDX`; 0: none)
    // Per extreme with its index (`arg_pair`): the value's and the index's parameters, the relation
    // `x REL value` that takes `x`, whether ties keep the last iteration (`<=`/`>=`); per pair at the exit,
    // the two results (`arg_exit`).
    vam: Vector<Value>,
    vak: Vector<Value>,
    vapr: Vector<u16>,
    vapl: Vector<bool>,
    vares: Vector<Value>,
    // Per last-match carried select (`last_match`, `VK_LM`): header param, select inst, inverted polarity
    // (`select(c, pv, x)`), and current `(val, pos)` vectors per copy in `vectorize`/`vbody`.
    vlmp: Vector<Value>,
    vlma: Vector<u32>,
    vlminv: Vector<bool>,
    vlm_cur: Vector<Value>,
    vgat: Vector<u32>, // the gathered loads and scattered stores (`vgather`)
    vmap: Vector<Value>,
    vinv: Vector<Value>,
    vspl: Vector<Value>,
    // If-conversion (`linearize`): the body's sizes before it (instructions, parameters, pool, blocks), the
    // branch's block and the latch; the loop's blocks before, the header's edge into the branch's block,
    // and per new instruction its original (`lorig`, for the alias classes).
    lsave: [u32; 6],
    // `linearize_exit`: the instructions of the new block before the exit test's block ends (NONE: no
    // such block), and whether the rest does what the scalar loop may not do past the exit (a store, a
    // load of any element), so that the loop keeps its own body for the scalar iterations.
    lsplit: u32,
    lkeep: bool,
    lold: Vector<u32>,
    ledge: u32,
    // `linearize`'s stores of a side: each store, the branch's condition, and whether it stores when the
    // condition holds. The vector loop stores the lanes the condition picks alone (`store_masked_ptr`).
    lcs: Vector<u32>,
    lcc: Vector<Value>,
    lcw: Vector<bool>,
    // A store of a side's own branch's side (a nested branch): that branch's condition and whether it stores
    // when it holds, VNONE for the others.
    lcc2: Vector<Value>,
    lcw2: Vector<bool>,
    // `linearize`'s loads of a side through no slice the loop counts: each load, the branch's condition and
    // whether the side is the one where it holds. The vector loop reads the aligned block of a copy's
    // elements when a lane picks the side, else a slot of its own (`vdummy`).
    lcl: Vector<u32>,
    lclc: Vector<Value>,
    lclw: Vector<bool>,
    lorig: Vector<u32>,
    // Reused scratch for `close_index` (avoids per-body pair/pred heap allocations).
    ci_pairs: Vector<(u32, u32)>,
    ci_preds: Vector<(u32, u32)>,
    // Final values (`final_values`): the header; its counted test (the tested value, the counter, the
    // bound, the step's size and direction, whether the test lets the bound through, tests inequality,
    // compares signed, the counter's bits, needs a guard that the bound is at most or at least `cf_limit`);
    // the instruction whose location the new ones take; per header parameter its start and back edge
    // values and facts (`cf_hp`); per instruction its facts (`cf_st`, `cf_fv`) and its linear form for the
    // parameter at hand (`cf_lst`, `cf_lco`, `cf_lre`; from the loop's first instruction `cf_base` to its
    // last, an instruction outside the loop has none); the instructions copied in order (`cf_order`, per
    // instruction its place `cf_idx`), the header parameters they read (`cf_need`), and per iteration the
    // copies' values (`cf_val`) and the parameters' (`cf_pv`); per value the loop leaves with, whether its
    // closed form replaces it (`cf_poly`). `cf_bits` is a bit count's exit (CB_*), CB_NONE for a counter.
    cf_h: u32,
    cf_bits: u8,
    cf_x: Value,
    cf_q: Value,
    cf_bound: Value,
    cf_c: u64,
    cf_up: bool,
    cf_ns: bool,
    cf_ne: bool,
    cf_signed: bool,
    cf_w: u32,
    cf_guard: bool,
    cf_limit: u64,
    cf_at: u32,
    cf_base: u32,
    cf_init: Vector<Value>,
    cf_next: Vector<Value>,
    cf_hp: Vector<Poly>,
    cf_st: Vector<u8>,
    cf_fv: Vector<Poly>,
    cf_lst: Vector<u8>,
    cf_lco: Vector<i64>,
    cf_lre: Vector<Poly>,
    cf_order: Vector<u32>,
    cf_idx: Vector<u32>,
    cf_need: Vector<bool>,
    cf_poly: Vector<bool>,
    cf_leave: Vector<Value>, // the values the loop leaves with: the exit edge's arguments, then its target's `lout` values
    cf_val: Vector<Value>,
    cf_pv: Vector<Value>,
    // Unroll and jam (`jam_factor`): the outer header, its preheader, the inner header and body; the inner
    // counter; the chains of blocks before and after the inner loop (`jblk`, the first `jna` before); per
    // copy the outer counter's value (`jq`) and the values of the chain before (`jcopy`); the inner
    // loop's back edge arguments (`jargs`).
    jb: [u32; 4],
    jiv: Value,
    jblk: Vector<u32>,
    jna: u32,
    jq: Vector<Value>,
    jcopy: Vector<Value>,
    jargs: Vector<Value>,
    // Partial unrolling (`unroll`): per header parameter how the copies keep it (RED_*, `split_plan`); the
    // unrolled loop's parameters as of the copy at hand.
    ured: Vector<u8>,
    ucur: Vector<Value>,
    vinvp: Vector<(Value, Value)>,
}

/// The optimizer's alias classes (`lir::opt::Opt::classes`) for the loop transforms: per instruction its
/// access's class (`acc`, CL_MANY for none) and object (`obj`, NONE for an unknown one), the scope classes
/// it belongs to (`member`, empty when the body has no scope), the scope classes (`scoped`, bits), and
/// per class its roots' block (`root`).
pub(package) struct Classes<'a> {
    pub(package) acc: Slice<'a, u8>,
    pub(package) obj: Slice<'a, u32>,
    pub(package) member: Slice<'a, u64>,
    pub(package) scoped: u64,
    pub(package) root: Slice<'a, u32>,
}

extend Classes as Copy {}

/// `Classes.obj`: a data symbol the package defines (its number), a slot (OBJ_SLOT | its number), a slot
/// no pointer but its accesses' addresses reaches (OBJ_PRIVATE | its number, `lir::opt`'s `privates`), the
/// block an allocation returns (OBJ_FRESH | the call's instruction). Two accesses of different objects
/// touch different bytes when neither object is unknown, or one is a private slot: an address stays in
/// its object (`PTR_INBOUNDS`, the language's pointer rule).
pub(package) const OBJ_SLOT: u32 = 0x40000000;
pub(package) const OBJ_PRIVATE: u32 = 0x80000000;
pub(package) const OBJ_FRESH: u32 = 0x20000000;

/// The instructions a loop transform's copies may take (0: none): full unrolling (all its copies),
/// partial unrolling (the unrolled loop's copies of the body), versioning on bounds checks and unswitching
/// (the loop itself), rotation (the header's copy), final values (the copies of the iterations they
/// take); the vectors a vectorized loop interleaves (0: no vectorization), the copies of a scalar loop's
/// reductions a loop of scalar lanes interleaves.
pub(package) struct Budgets {
    pub(package) peel: u32,
    pub(package) partial: u32,
    pub(package) version: u32,
    // The most bounds checks a loop drops when it versions (u32::MAX: no limit); one against the least of
    // two lengths counts as two (`gchecks`).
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
            lsplit: NONE,
            ledge: NONE,
            cf_h: NONE,
            cf_x: VNONE,
            cf_q: VNONE,
            cf_bound: VNONE,
            cf_bits: CB_NONE,
            jiv: VNONE,
        };
    }

    /// Transform the innermost loops of `b` within budgets `bu` (`inner`: per block its innermost loop's
    /// header, NONE outside loops; `lparent`: per header the header of the loop around it; `preh`: per
    /// header its preheader, NONE without one; `lb_at` and `lbs`: per header its loop's blocks in block
    /// order, `lbs[lb_at[h] >> 32..lb_at[h] as u32]`; `iblk` and `pblk`: per instruction and parameter its
    /// block, every one in one; `dpre` and `dpost`: per block its preorder and postorder numbers in the
    /// dominator tree); pointers are `ptr` bytes, the float rewrites `fmath` allows
    /// (`FM_*`), and `vec` the bytes of the widest vector the target holds in a register (0: none). A loop
    /// goes when its final values have a closed form, else peels when its trip count is known, else
    /// counts mask lanes in lane accumulators (`count_lanes`), else vectorizes, else unrolls and jams the
    /// loop around it, else unrolls partially, else versions on its bounds checks, else unswitches.
    /// Whether any changed.
    pub(package) fn run(
        self: &mut Self,
        b: &mut Body,
        ptr: u32,
        fmath: u8,
        vec: u32,
        bu: Budgets,
        inner: []u32,
        lparent: []u32,
        preh: []u32,
        lb_at: []u64,
        lbs: []u32,
        iblk: []u32,
        pblk: []u32,
        dpre: []u32,
        dpost: []u32,
        cl: Classes,
    ) bool {
        let cand = self.candidates(b, inner, lparent, preh, iblk, pblk, dpre, dpost, false);
        // The transforms so far, and as of the last loop's.
        let mut nt: u32 = 0;
        let mut seen: u32 = 0;
        self.vbytes = vec;
        self.vmax = vec;
        self.vnv = bu.vector;
        self.exposed = false;
        if bu.fin != 0 && self.collapse_outer(b, ptr, inner, lparent, preh, lb_at, lbs) {
            self.exposed = true;
            return true;
        }
        for c in 0..cand.len() {
            if c != 0 {
                self.close_step(cand[c - 1], nt != seen, b.blocks.len() as u32, lb_at, lbs, preh, true);
                seen = nt;
                self.xcur = b.blocks.len() as u32;
            }
            let h = cand[c];
            let p = preh[h as usize];
            let size = self.shape(b, lb_at, lbs, h);
            let r = lb_at[h as usize];
            if bu.fin != 0 && self.lblocks.len() == (r as u32 - (r >> 32) as u32) as usize && self.elide_countdown(
                b,
                ptr,
                h,
                p,
                dpre,
                dpost,
            ) {
                self.exposed = true;
                nt += 1;
                continue;
            }
            if size == 0 {
                continue;
            }
            if bu.fin != 0 && self.dead_loop(b, ptr, h, p, size, dpre, dpost) {
                self.exposed = true;
                nt += 1;
                continue;
            }
            if bu.fin != 0 && self.final_values(b, ptr, h, p, size, bu.fin, dpre, dpost, cl) {
                self.exposed = true;
                nt += 1;
                continue;
            }
            let u = self.latch;
            let pgo_have = b.counts.len() == b.blocks.len() && b.counts.len() != 0 && b.counts[0] != 0;
            let pgo_h = if pgo_have {
                b.counts[h as usize]
            } else {
                0u64
            };
            let pgo_p = if pgo_have {
                b.counts[p as usize]
            } else {
                0u64
            };
            let pgo_trip = if pgo_have && pgo_h != 0 {
                pgo_h / pgo_p.max(1u64)
            } else {
                0u64
            };
            let pgo_cold_loop = pgo_have && pgo_h == 0;
            let pgo_low_trip = pgo_have && (pgo_h == 0 || pgo_p != 0 && pgo_trip <= 2);
            let pgo_hot_loop = pgo_have && pgo_h >= 64 && pgo_trip >= 4;
            let peel_bu = if pgo_hot_loop && bu.peel != 0 {
                bu.peel + bu.peel / 2
            } else {
                bu.peel
            };
            let part_bu = if pgo_hot_loop && bu.partial != 0 {
                bu.partial + bu.partial / 2
            } else {
                bu.partial
            };
            // The two sides of a branch on a value from before the loop that differ in one constant: one
            // side over the select of the constants (`merge_sides`), no branch; within the unswitching
            // budget, the transform it replaces.
            let g = if bu.unswitch != 0 {
                self.invariant_branch(b)
            } else {
                VNONE
            };
            if g != VNONE && self.merge_sides(b, h, p, g) {
                self.exposed = true;
                nt += 1;
                continue;
            }
            // Fields a loop updates alike: one loop over them all, which a later round vectorizes.
            if bu.vector != 0 && !pgo_cold_loop && self.reroll(b, ptr, h, p, u) {
                nt += 1;
                continue;
            }
            if !pgo_cold_loop && size <= peel_bu {
                // The counted exit: a branch of the header or the latch. The last copy of a loop that
                // exits from its header runs the header's test alone, which folds.
                let mut n = self.trip(b, ptr, h, p, u, h);
                let mut last: u32 = 1;
                if n == 0 && u != h {
                    n = self.trip(b, ptr, h, p, u, u);
                    last = 0;
                }
                if n != 0 && (n - last) * self.residual(b) + last <= peel_bu {
                    // Iterations that fill two vectors or more vectorize first, as LLVM's vectorizer runs
                    // before its full unrolling: a later round may peel the vector loop.
                    let vok = bu.vector != 0 && !pgo_low_trip && vec >= VBYTES && (b.blocks[h as usize].flags & (BLOCK_EPI | BLOCK_NOVEC)) == 0;
                    if vok && self.vplan(b, ptr, fmath, h, p, u, cl, false) && !self.vone && n >= 2 * self.vlanes {
                        self.vectorize(
                            b,
                            h,
                            p,
                            u,
                            self.vcopies(b, self.const_cap(b, h, p, bu.vector.min(n / self.vlanes))),
                        );
                        nt += 1;
                        continue;
                    }
                    if self.close(b, h, dpre, dpost) {
                        self.peel(b, h, p, n);
                        self.exposed = true;
                        nt += 1;
                    }
                    continue;
                }
            }
            // A narrow counter against a pointer-wide bound: a copy that tests the counter itself, which the
            // vectorizer reads, where the bound fits the counter.
            if bu.vector != 0 && !pgo_low_trip && vec >= VBYTES && size <= bu.version && self.narrow_head(b, h, u) {
                if self.close(b, h, dpre, dpost) {
                    self.fixes.truncate(0);
                    self.fside.truncate(0);
                    self.gx.truncate(0);
                    self.gclip = false;
                    self.version(b, h, p, VNONE);
                    self.narrowed = true;
                    self.exposed = true;
                    nt += 1;
                }
                self.wq = NONE;
                continue;
            }
            // What an interleaved vector loop left: one vector at a time, then nothing more.
            if (b.blocks[h as usize].flags & BLOCK_EPI) != 0 {
                if bu.vector != 0 && !pgo_low_trip && vec >= VBYTES && self.vplan(b, ptr, fmath, h, p, u, cl, false) {
                    self.vectorize(b, h, p, u, 1);
                    nt += 1;
                } else {
                    b.blocks.index_mut(h as usize).flags ^= BLOCK_EPI | BLOCK_NOVEC;
                }
                continue;
            }
            // Bounds checks versioning takes: first, so that a later round vectorizes the copy without
            // them rather than a vector loop that tests them each step.
            if !pgo_low_trip && size <= bu.version && self.checks(b, ptr, h, p, u) && self.gchecks <= bu.version_checks {
                if self.close(b, h, dpre, dpost) {
                    if self.report {
                        self.bce_versioned.push(b.lines[b.locs[b.blocks[h as usize].start as usize] as usize]);
                    }
                    self.gclip = self.ginv.len() == 0 && self.clip_ok(b, h, u, dpre, dpost);
                    self.gu = u;
                    self.version(b, h, p, VNONE);
                    self.exposed = true;
                    nt += 1;
                }
                continue;
            }
            let hloc = if self.report {
                b.lines[b.locs[b.blocks[h as usize].start as usize] as usize]
            } else {
                Loc {}
            };
            if bu.vector != 0 && !pgo_low_trip && vec >= VBYTES && self.count_lanes(b, ptr, h, p, u) {
                if self.report {
                    self.unreject(hloc);
                    self.vectorized.push(VecEvent { loc: hloc, lanes: self.vlanes, copies: 1, kind: "count_lanes" });
                }
                nt += 1;
                continue;
            }
            if bu.vector != 0 && !pgo_low_trip && vec >= VBYTES && self.aligned_scan(b, h, p, u, ptr, dpre, dpost) {
                if self.report {
                    self.unreject(hloc);
                    self.vectorized.push(VecEvent { loc: hloc, lanes: self.vlanes, copies: 1, kind: "aligned_scan" });
                }
                nt += 1;
                continue;
            }
            if bu.vector != 0 && !pgo_low_trip && vec >= VBYTES && self.compress_loop(b, h, p, u, ptr) {
                if self.report {
                    self.unreject(hloc);
                    self.vectorized.push(VecEvent { loc: hloc, lanes: self.vlanes, copies: 1, kind: "compress" });
                }
                nt += 1;
                continue;
            }
            if bu.vector != 0 && !pgo_low_trip && vec >= VBYTES && self.vplan(b, ptr, fmath, h, p, u, cl, false) {
                self.vectorize(b, h, p, u, self.vcopies(b, self.const_cap(b, h, p, bu.vector)));
                nt += 1;
                continue;
            }
            // Loads of one pointer after stores through another: a copy with the stores after the loads,
            // entered when the bytes the two reach over the loop do not overlap, which SLP then packs.
            if bu.vector != 0 && !pgo_low_trip && vec >= VBYTES && size <= bu.version && (b.blocks[h as usize].flags & BLOCK_NOVEC) == 0 && self.apart_plan(
                b,
                h,
                u,
            ) {
                if self.close(b, h, dpre, dpost) {
                    self.fixes.truncate(0);
                    self.fside.truncate(0);
                    self.gclip = false;
                    self.asink = true;
                    self.version(b, h, p, VNONE);
                    self.asink = false;
                    self.exposed = true;
                    nt += 1;
                }
                continue;
            }
            if bu.vector != 0 && !pgo_low_trip && vec >= VBYTES && (self.lblocks.len() > 2 || self.split_store(
                b,
                h,
                p,
                u,
            )) {
                // A body with a branch: vectorized as one block of selects, else as it was.
                let nb = self.linearize(b, h, p, u);
                if nb != NONE {
                    if self.vplan(b, ptr, fmath, h, p, nb, cl, false) {
                        if self.lcs.len() == 0 && !self.lkeep {
                            self.commit_linear(b, u);
                            self.vectorize(b, h, p, nb, self.vcopies(b, self.const_cap(b, h, p, bu.vector)));
                            self.lsplit = NONE;
                        } else {
                            // The vectors store a side's lanes alone; the loop keeps its branch for the
                            // rest, the new block left unreached.
                            let e = self.lsave[4];
                            let ein = self.ledge;
                            self.lsave = [0, 0, 0, 0, 0, 0];
                            self.vectorize(b, h, p, nb, self.vcopies(b, self.const_cap(b, h, p, bu.vector)));
                            self.lcs.truncate(0);
                            self.lcl.truncate(0);
                            self.lkeep = false;
                            self.lsplit = NONE;
                            b.pool[ein as usize] = e;
                            let nbk = b.blocks[nb as usize];
                            b.insts[(nbk.start + nbk.len - 1) as usize] = Inst {
                                op: O_UNREACHABLE,
                                ty: T_NONE,
                                aux: 0,
                                a: VNONE,
                                b: VNONE,
                                c: VNONE,
                            };
                        }
                        nt += 1;
                        continue;
                    }
                    self.unlinearize(b);
                }
            }
            if self.report && bu.vector != 0 && vec >= VBYTES && (b.blocks[h as usize].flags & BLOCK_NOVEC) == 0 {
                let mut s = String::from_str(self.why);
                if self.why_op != 0 {
                    s.format_into(" (`{}`)", op_info(self.why_op).name);
                }
                // The last round's reason, but for a loop a transform copied (`rkept`).
                let l = b.lines[b.locs[b.blocks[h as usize].start as usize] as usize];
                let k = self.refusal(l);
                if k == NONE {
                    self.rejected.push((l, s));
                    self.rkept.push(false);
                } else if !self.rkept[k as usize] {
                    self.rejected.index_mut(k as usize).1 = s;
                }
            }
            if bu.vector != 0 && !pgo_low_trip && bu.interleave > 1 && u != h && b.blocks[u as usize].len <= ILV_SIZE && self.vplan(
                b,
                ptr,
                fmath,
                h,
                p,
                u,
                cl,
                true,
            ) {
                // Copies whose every reduction is a product by a value from before the loop take one
                // product by its power per iteration (`vpowers`): twice the copies halve the products.
                let nv = if self.all_powers(b, u) {
                    2 * bu.interleave
                } else {
                    bu.interleave
                };
                self.vectorize(b, h, p, u, nv);
                self.keep_refusal(b, h);
                nt += 1;
                continue;
            }
            if bu.vector != 0 && !pgo_low_trip && part_bu != 0 && vec >= VBYTES {
                let k = self.jam_factor(b, inner, lparent, preh, h, u, cl, 2 * part_bu);
                if k != 0 {
                    self.keep_refusal(b, h);
                    self.jam(b, k);
                    self.exposed = true;
                    nt += 1;
                    continue;
                }
                // The inner loop's tables again.
                let _ = self.shape(b, lb_at, lbs, h);
            }
            if part_bu != 0 && !pgo_low_trip && self.counted(b, h, u) {
                let k = self.unroll_factor(b, ptr, fmath, h, u, part_bu);
                if k != 0 {
                    self.keep_refusal(b, h);
                    self.unroll(b, h, p, u, k);
                    self.exposed = true;
                    nt += 1;
                    continue;
                }
            }
            if !pgo_low_trip && size <= bu.unswitch {
                let g = self.invariant_branch(b);
                if g != VNONE && self.close(b, h, dpre, dpost) {
                    self.version(b, h, p, g);
                    self.exposed = true;
                    nt += 1;
                }
            }
        }
        return nt != 0;
    }

    /// Rotate the single-entry loops of `b` (outer-to-inner, with or without preheaders, single or multiple
    /// latches) whose header holds at most `max` instructions before its branch (capped at 8 without calls
    /// for outer or multi-latch loops so code size stays compact). Whether any changed.
    pub(package) fn rotate(
        self: &mut Self,
        b: &mut Body,
        max: u32,
        inner: []u32,
        lparent: []u32,
        preh: []u32,
        lb_at: []u64,
        lbs: []u32,
        iblk: []u32,
        pblk: []u32,
        dpre: []u32,
        dpost: []u32,
    ) bool {
        let nb0 = b.blocks.len();
        let cand = self.candidates(b, inner, lparent, preh, iblk, pblk, dpre, dpost, true);
        fill(&mut self.ot_has_inner, nb0, false);
        for k in 0..nb0 {
            if lparent[k] != NONE {
                self.ot_has_inner[lparent[k] as usize] = true;
            }
        }
        let mut nt: u32 = 0;
        let mut seen: u32 = 0;
        for c in 0..cand.len() {
            if c != 0 {
                self.close_step(cand[c - 1], nt != seen, b.blocks.len() as u32, lb_at, lbs, preh, false);
                seen = nt;
                self.xcur = b.blocks.len() as u32;
            }
            let h = cand[c];
            let backs = self.rotate_shape(b, lb_at, lbs, dpre, dpost, h);
            if backs == 0 {
                continue;
            }
            let p = preh[h as usize];
            let pgo_have = b.counts.len() == b.blocks.len() && b.counts.len() != 0 && b.counts[0] != 0;
            let mut rot_max = max;
            if pgo_have {
                let ph = b.counts[h as usize];
                if ph == 0 {
                    continue;
                }
                if p != NONE {
                    let pp = b.counts[p as usize];
                    let trip = ph / pp.max(1u64);
                    if pp != 0 && trip <= 1 {
                        continue;
                    }
                    if ph >= 64 && trip >= 4 {
                        rot_max = max + max / 2;
                    }
                }
            }
            let outer_or_multi = self.ot_has_inner[h as usize] || backs > 1;
            if outer_or_multi && rot_max > 8 {
                rot_max = 8;
            }
            let (body, single) = self.rotatable(b, h, rot_max, outer_or_multi);
            if body != NONE && self.close(b, h, dpre, dpost) {
                self.rotate_loop(b, h, body, single);
                nt += 1;
            }
        }
        return nt != 0;
    }

    // The tables `run` and `rotate` share set for `b` (`owner`, `powner`: `iblk`'s and `pblk`'s, which the
    // transforms extend); when `all_loops` is false, the headers of its innermost loops with a preheader;
    // when true, all reachable non-entry loop headers in outer-to-inner dominator preorder.
    fn candidates(
        self: &mut Self,
        b: &Body,
        inner: []u32,
        lparent: []u32,
        preh: []u32,
        iblk: []u32,
        pblk: []u32,
        dpre: []u32,
        dpost: []u32,
        all_loops: bool,
    ) Vector<u32> {
        let nb = b.blocks.len();
        self.proxy.truncate(0);
        for k in 0..nb {
            self.proxy.push(k as u32);
        }
        self.owner.truncate(0);
        self.owner.extend_from_slice(iblk);
        self.powner.truncate(0);
        self.powner.extend_from_slice(pblk);
        let mut cand = Vector::<u32>::new();
        if all_loops {
            fill(&mut self.xord, nb, NONE);
            for h in 1..nb {
                if inner[h] == h as u32 && h < dpre.len() && (dpre[h] != 0 || dpost[h] != 0) && dpre[h] as usize < nb {
                    self.xord[dpre[h] as usize] = h as u32;
                }
            }
            for n in 0..nb {
                if self.xord[n] != NONE {
                    cand.push(self.xord[n]);
                }
            }
        } else {
            // A header with a loop inside it is not innermost.
            fill(&mut self.inl, nb, false);
            for k in 0..nb {
                if lparent[k] != NONE {
                    self.inl[lparent[k] as usize] = true;
                }
            }
            for h in 0..nb {
                if inner[h] == h as u32 && !self.inl[h] && preh[h] != NONE {
                    cand.push(h as u32);
                }
            }
        }
        self.close_index(b, inner, lparent, &cand, dpre, dpost, all_loops);
        // No block marked: `shape` clears only what it and the transforms mark.
        fill(&mut self.inl, nb, false);
        self.inl_at.truncate(0);
        self.lblocks.truncate(0);
        return cand;
    }

    // `xs_at` and `xs` for the candidate loops `cand` of `b` (`inner`: per block its innermost loop's
    // header): one walk of the body, so `close_plan` reads only the blocks that read a loop's values.
    fn close_index(
        self: &mut Self,
        b: &Body,
        inner: []u32,
        lparent: []u32,
        cand: []u32,
        dpre: []u32,
        dpost: []u32,
        all_loops: bool,
    ) {
        let nb = b.blocks.len();
        self.xnb = nb as u32;
        self.xdone.truncate(0);
        self.xb.truncate(0);
        fill(&mut self.xof, nb, NONE);
        self.xchain.truncate(0);
        self.xloose.truncate(0);
        self.xseen.truncate(0);
        self.xcur = nb as u32;
        fill(&mut self.xs_at, nb + 1, 0);
        self.xs.truncate(0);
        fill(&mut self.ps_at, nb + 1, 0);
        self.ps.truncate(0);
        if cand.len() == 0 {
            return;
        }
        // `inl` marks the candidates' headers here; `tgt_of` holds per header the block it read last.
        fill(&mut self.inl, nb, false);
        for c in 0..cand.len() {
            self.inl[cand[c] as usize] = true;
        }
        fill(&mut self.tgt_of, nb, NONE);
        fill(&mut self.tused, nb, false);
        self.tblk.truncate(0);
        self.bmask.truncate(0);
        // A loop's values have their uses in the blocks its header dominates (`close_reads`): the uses of
        // those of the candidates, and of the blocks without dominator numbers (none reaches them, or a
        // preheader made since), in one pass over the dominator tree's preorder; `xs` holds the headers
        // whose subtree holds the block at hand.
        fill(&mut self.xdom, nb, false);
        fill(&mut self.xord, nb, NONE);
        for k in 0..nb {
            if k < dpre.len() && (k == 0 || dpre[k] != 0 || dpost[k] != 0) {
                self.xord[dpre[k] as usize] = k as u32;
            } else {
                self.xdom[k] = true;
            }
        }
        // Each block enters `xs` at most once and leaves it once.
        for n in 0..nb {
            let x = self.xord[n];
            if x == NONE {
                continue;
            }
            while self.xs.len() != 0 && dpost[x as usize] > dpost[self.xs[self.xs.len() - 1] as usize] {
                let _ = self.xs.pop();
            }
            if self.inl[x as usize] {
                self.xs.push(x);
            }
            self.xdom[x as usize] = self.xs.len() != 0;
        }
        self.xs.truncate(0);
        self.ci_pairs.truncate(0);
        self.ci_preds.truncate(0);
        for k in 0..nb {
            let bk = b.blocks[k];
            let start = ast::pick(self.xdom[k], bk.start, bk.start + bk.len);
            for i in start..bk.start + bk.len {
                lv::uses_edges(b, b.insts[i as usize], &mut self.uses);
                for q in 0..self.uses.len() {
                    let v = self.uses[q];
                    if v == VNONE {
                        continue;
                    }
                    // A flag is its instruction's (`defined_in`).
                    let o = if (v & VPARAM) != 0 {
                        self.powner[(v & ~VPARAM) as usize]
                    } else {
                        self.owner[(v & ~VFLAG) as usize]
                    };
                    let mut l = inner[o as usize];
                    // Each step climbs to the enclosing natural loop (acyclic tree).
                    while l != NONE {
                        if self.inl[l as usize] {
                            let mut in_l = inner[k] == l;
                            if !in_l && all_loops {
                                let mut m = inner[k];
                                while m != NONE && m != l {
                                    m = lparent[m as usize];
                                }
                                in_l = m == l;
                            }
                            if in_l || self.tgt_of[l as usize] == k as u32 {
                                break;
                            }
                            self.tgt_of[l as usize] = k as u32;
                            self.xs_at[l as usize + 1] += 1;
                            self.ci_pairs.push((l, k as u32));
                        }
                        if !all_loops {
                            break;
                        }
                        l = lparent[l as usize];
                    }
                }
            }
            b.succ_edges(term(b, k as u32), &mut self.edges);
            for e in 0..self.edges.len() {
                let s = b.edge_target(self.edges[e]) as usize;
                if !self.tused[s] {
                    self.tused[s] = true;
                    self.ps_at[s + 1] += 1;
                    self.ci_preds.push((s as u32, k as u32));
                }
            }
            for e in 0..self.edges.len() {
                self.tused[b.edge_target(self.edges[e]) as usize] = false;
            }
        }
        for k in 0..nb {
            self.xs_at[k + 1] += self.xs_at[k];
            self.ps_at[k + 1] += self.ps_at[k];
        }
        self.ps.resize_default(self.ci_preds.len());
        fill(&mut self.tgt_of, nb, 0);
        for q in 0..self.ci_preds.len() {
            let (s, k) = self.ci_preds[q];
            self.ps[(self.ps_at[s as usize] + self.tgt_of[s as usize]) as usize] = k;
            self.tgt_of[s as usize] += 1;
        }
        self.xs.resize_default(self.ci_pairs.len());
        // Each header's blocks in order: `tgt_of` counts the ones placed.
        fill(&mut self.tgt_of, nb, 0);
        for q in 0..self.ci_pairs.len() {
            let (l, k) = self.ci_pairs[q];
            self.xs[(self.xs_at[l as usize] + self.tgt_of[l as usize]) as usize] = k;
            self.tgt_of[l as usize] += 1;
        }
        fill(&mut self.tgt_of, nb, NONE);
        fill(&mut self.tused, nb, false);
    }

    // The candidate with header `h` is done (`changed`: a transform changed it; `nb` blocks now): what it
    // changed joins `xdone`, for `close_plan`.
    fn close_step(
        self: &mut Self,
        h: u32,
        changed: bool,
        nb: u32,
        lb_at: []u64,
        lbs: []u32,
        preh: []u32,
        touch_preh: bool,
    ) {
        if !changed && nb == self.xcur {
            return;
        }
        let x = h as usize;
        let b0 = self.xb.len() as u32;
        let e = self.xdone.len() as u32;
        let mut parent = NONE;
        if changed {
            // Its blocks (and its preheader when the transform may edit it).
            let r = lb_at[x];
            if !touch_preh {
                parent = self.xof[x];
            }
            for q in (r >> 32) as u32..r as u32 {
                self.xb.push(lbs[q as usize]);
            }
            if touch_preh && preh[x] != NONE {
                self.xb.push(preh[x]);
            }
            for j in b0..self.xb.len() as u32 {
                self.xof[self.xb[j as usize] as usize] = e;
            }
        } else {
            self.xloose.push(e);
        }
        self.xdone.push((h, b0, self.xb.len() as u32, self.xcur, nb));
        self.xchain.push(parent);
        self.xseen.push(0);
    }

    // The blocks `close_plan` of loop `h` (`nb` blocks) reads, into `xscan` in order: the blocks before the
    // transforms that read the loop's values (`close_index`); of a loop `h` dominates whose blocks or
    // preheader are among them and a transform changed, those and the blocks it made; the blocks the
    // candidates no transform changed made, and the loop at hand. A value of the loop is read only where `h`
    // dominates, and a transform reads only what its loop and preheader read or it makes: a transform of
    // another loop makes no other read of it. False when `h` came after the index.
    fn close_scan(self: &mut Self, h: u32, nb: usize, dpre: []u32, dpost: []u32) bool {
        if h >= self.xnb || h as usize >= dpre.len() {
            return false;
        }
        self.xscan.truncate(0);
        self.xstamp += 1;
        let (hpre, hpost) = (dpre[h as usize], dpost[h as usize]);
        // An enclosing loop that already rotated may have moved reads of `h`'s values onto exit edges inside
        // itself (blocks absent from `xs[h]`), so scan its blocks and created blocks too.
        let mut enc = self.xof[h as usize];
        // Each step moves to a strictly smaller `xdone` index (`xchain[enc] < enc`).
        while enc != NONE && self.xseen[enc as usize] != self.xstamp {
            self.xseen[enc as usize] = self.xstamp;
            self.close_took(enc);
            enc = self.xchain[enc as usize];
        }
        let r1 = self.xs_at[h as usize + 1];
        for q in self.xs_at[h as usize]..r1 {
            let k = self.xs[q as usize];
            self.xscan.push(k);
            let mut e = self.xof[k as usize];
            // Each step moves to a strictly smaller `xdone` index (`xchain[e] < e`).
            while e != NONE && self.xseen[e as usize] != self.xstamp {
                self.xseen[e as usize] = self.xstamp;
                if self.close_under(e, hpre, hpost, dpre, dpost) {
                    self.close_took(e);
                }
                e = self.xchain[e as usize];
            }
        }
        for q in 0..self.xloose.len() {
            let e = self.xloose[q];
            if self.close_under(e, hpre, hpost, dpre, dpost) {
                self.close_took(e);
            }
        }
        for k in self.xcur..nb as u32 {
            self.xscan.push(k);
        }
        self.xscan.sort();
        return true;
    }

    // Whether `xdone` entry `e`'s loop lies where the header with dominator numbers `hpre`, `hpost`
    // dominates, or might (no numbers).
    const fn close_under(self: &Self, e: u32, hpre: u32, hpost: u32, dpre: []u32, dpost: []u32) bool {
        let x = self.xdone[e as usize].0 as usize;
        return x >= dpre.len() || x != 0 && dpre[x] == 0 && dpost[x] == 0 || hpre <= dpre[x] && dpost[x] <= hpost;
    }

    // `xdone` entry `e`'s blocks and the blocks it made, into `xscan`.
    fn close_took(self: &mut Self, e: u32) {
        let (_, b0, b1, n0, n1) = self.xdone[e as usize];
        for j in b0..b1 {
            self.xscan.push(self.xb[j as usize]);
        }
        for k in n0..n1 {
            self.xscan.push(k);
        }
    }

    // ---- Final values ----

    // A side-effect-free innermost loop with a guaranteed finite counted exit dominating its latch
    // (`cf_test` without wrap guard, or checked-step / pointer-IV / shrinking-IV finite test), every exit
    // targeting one block whose live edge arguments are identical loop-invariant values (dead/unused exit
    // block parameters receive zero constants) and no loop-defined value used outside: jump from its
    // preheader straight to that exit.
    // Collapse single-trip outer strip-mine wrappers (e.g. a bounded `for i in 0..32` whose preemption
    // chunk budget covers all remaining iterations on entry): when constant preheader arguments fold the
    // entry chain into an inner loop and every reachable back-edge to the outer header is proven to exit
    // it, redirect those back-edges to the outer exit and fold the entry chain branches.
    fn collapse_outer(
        self: &mut Self,
        b: &mut Body,
        ptr: u32,
        inner: []u32,
        lparent: []u32,
        preh: []u32,
        lb_at: []u64,
        lbs: []u32,
    ) bool {
        let nb = b.blocks.len();
        let mut any_nested = false;
        for k in 0..nb {
            if lparent[k] != NONE {
                any_nested = true;
                break;
            }
        }
        if !any_nested {
            return false;
        }
        fill(&mut self.ot_has_inner, nb, false);
        for k in 0..nb {
            if lparent[k] != NONE {
                self.ot_has_inner[lparent[k] as usize] = true;
            }
        }
        for h in 0..nb {
            if inner[h] == h as u32 && self.ot_has_inner[h] && preh[h] != NONE {
                if self.single_trip_outer(b, ptr, h as u32, preh[h], inner, lb_at, lbs) {
                    return true;
                }
            }
        }
        fill(&mut self.inl, nb, false);
        self.inl_at.truncate(0);
        self.lblocks.truncate(0);
        return false;
    }

    fn single_trip_outer(
        self: &mut Self,
        b: &mut Body,
        ptr: u32,
        h: u32,
        p: u32,
        inner: []u32,
        lb_at: []u64,
        lbs: []u32,
    ) bool {
        let tp = term(b, p);
        if tp.op != O_JMP || b.edge_target(tp.a) != h {
            return false;
        }
        let nb = b.blocks.len();
        fill(&mut self.inl, nb, false);
        self.inl_at.truncate(0);
        self.lblocks.truncate(0);
        let r = lb_at[h as usize];
        for q in (r >> 32) as u32..r as u32 {
            let k = lbs[q as usize];
            self.inl[k as usize] = true;
            self.inl_at.push(k);
            self.lblocks.push(k);
        }
        let th = term(b, h);
        if th.op != O_BR || (th.a & (VPARAM | VFLAG)) != 0 || th.a == VNONE {
            return false;
        }
        let hb = b.blocks[h as usize];
        if th.a < hb.start || th.a >= hb.start + hb.len - 1 {
            return false;
        }
        let ci = b.insts[th.a as usize];
        if ci.op != O_ICMP {
            return false;
        }
        let in_b = self.inl[b.edge_target(th.b) as usize];
        let in_c = self.inl[b.edge_target(th.c) as usize];
        if in_b == in_c {
            return false;
        }
        let in_edge = ast::pick(in_b, th.b, th.c);
        let out_edge = ast::pick(in_b, th.c, th.b);
        let (hp, h_kv, h_cmp) = if is_const(b, ci.b) {
            (ci.a, ci.b, ci.aux)
        } else if is_const(b, ci.a) {
            (ci.b, ci.a, mirror(ci.aux))
        } else {
            return false;
        };
        if (hp & VPARAM) == 0 || (hp & ~VPARAM) < hb.param_start || (hp & ~VPARAM) >= hb.param_start + hb.param_len as u32 {
            return false;
        }
        let hp_idx = (hp & ~VPARAM) - hb.param_start;
        let h_ty = b.params[(hp & ~VPARAM) as usize];
        if !is_int(h_ty) || h_ty == T_I128 {
            return false;
        }
        let h_k = raw_const(b, h_kv) & mask_of(type_bits(h_ty, ptr));
        let h_exits = ast::pick(in_b, opposite(h_cmp), h_cmp);
        // Symbolically evaluate iteration 1 along the entry chain from `h` using constant preheader args.
        let mut env_k = StaticVector::<Value, 96>::new();
        let mut env_v = StaticVector::<u64, 96>::new();
        let mut any_const = false;
        for q in 0..hb.param_len as u32 {
            let arg = b.edge_arg(tp.a, q);
            if is_const(b, arg) {
                let pty = b.params[(hb.param_start + q) as usize];
                if is_int(pty) && pty != T_I128 && env_k.len() < 96 {
                    env_k.push(VPARAM | hb.param_start + q);
                    env_v.push(raw_const(b, arg) & mask_of(type_bits(pty, ptr)));
                    any_const = true;
                }
            }
        }
        if !any_const {
            return false;
        }
        let mut chain_blks = StaticVector::<u32, 16>::new();
        let mut chain_edges = StaticVector::<u32, 16>::new();
        let mut chain_is_br = StaticVector::<bool, 16>::new();
        let mut cur = h;
        let mut ih = NONE;
        for _ in 0..16 {
            let bk = b.blocks[cur as usize];
            for i in bk.start..bk.start + bk.len - 1 {
                let t = b.insts[i as usize];
                let (ok, val) = eval_inst_env(b, ptr, t, &env_k, &env_v);
                if ok && env_k.len() < 96 {
                    env_k.push(i);
                    env_v.push(val);
                }
            }
            let tk = term(b, cur);
            let mut next_edge = NONE;
            let mut is_br = false;
            if tk.op == O_JMP {
                next_edge = tk.a;
            } else if tk.op == O_BR {
                let (cok, cv) = lookup_env(b, ptr, tk.a, &env_k, &env_v);
                if !cok {
                    return false;
                }
                next_edge = ast::pick(cv != 0, tk.b, tk.c);
                is_br = true;
                if cur == h && next_edge != in_edge {
                    return false;
                }
            } else {
                return false;
            }
            chain_blks.push(cur);
            chain_edges.push(next_edge);
            chain_is_br.push(is_br);
            let nxt = b.edge_target(next_edge);
            if !self.inl[nxt as usize] || nxt == h || chain_blks.contains(&nxt) {
                return false;
            }
            if inner[nxt as usize] == nxt && nxt != h {
                ih = nxt;
                break;
            }
            let nbk = b.blocks[nxt as usize];
            let na = b.edge_nargs(next_edge);
            for q in 0..na {
                let (aok, av) = lookup_env(b, ptr, b.edge_arg(next_edge, q), &env_k, &env_v);
                if aok && env_k.len() < 96 {
                    let pty = b.params[(nbk.param_start + q) as usize];
                    if is_int(pty) && pty != T_I128 {
                        env_k.push(VPARAM | nbk.param_start + q);
                        env_v.push(av & mask_of(type_bits(pty, ptr)));
                    }
                }
            }
            cur = nxt;
        }
        if ih == NONE {
            return false;
        }
        // BFS from `ih` within `h`'s loop (without crossing `h`) to collect all reachable back-edges and
        // single-predecessor links inside the inner region.
        fill(&mut self.ot_reach, nb, false);
        fill(&mut self.ot_pred_cnt, nb, 0);
        fill(&mut self.ot_pred_of, nb, NONE);
        self.ot_q.truncate(0);
        self.ot_reach[ih as usize] = true;
        self.ot_q.push(ih);
        let mut back_src = StaticVector::<u32, 8>::new();
        let mut back_edge = StaticVector::<u32, 8>::new();
        let mut qi: usize = 0;
        while qi < self.ot_q.len() && qi < nb {
            let u = self.ot_q[qi];
            qi += 1;
            let tu = term(b, u);
            b.succ_edges(tu, &mut self.edges);
            for e in 0..self.edges.len() {
                let ed = self.edges[e];
                let s = b.edge_target(ed);
                if s == h {
                    if tu.op != O_JMP && tu.op != O_BR || back_src.len() == 8 {
                        return false;
                    }
                    back_src.push(u);
                    back_edge.push(ed);
                } else if self.inl[s as usize] {
                    if chain_blks.contains(&s) {
                        return false;
                    }
                    self.ot_pred_cnt[s as usize] += 1;
                    self.ot_pred_of[s as usize] = u;
                    if !self.ot_reach[s as usize] {
                        self.ot_reach[s as usize] = true;
                        self.ot_q.push(s);
                    }
                }
            }
        }
        // Also count the entry edge into `ih` so `ot_pred_cnt[ih]` reflects all live predecessors.
        self.ot_pred_cnt[ih as usize] += 1;
        // Prove every reachable back-edge to `h` forces `h` to take `out_edge`.
        for j in 0..back_src.len() {
            let src = back_src[j];
            let ed = back_edge[j];
            let arg_hp = b.edge_arg(ed, hp_idx);
            let (cok, cv) = lookup_env(b, ptr, arg_hp, &env_k, &env_v);
            let mut proven = cok && le::icmp(h_exits, h_ty, ptr, cv, h_k);
            let tsrc = term(b, src);
            if !proven && tsrc.op == O_BR && tsrc.b != tsrc.c {
                let want_true = tsrc.b == ed;
                if branch_implies_exit(b, ptr, tsrc.a, want_true, arg_hp, h_exits, h_k, h_ty, &env_k, &env_v) {
                    proven = true;
                }
            }
            if !proven {
                let mut cur_b = src;
                for _ in 0..4 {
                    if self.ot_pred_cnt[cur_b as usize] != 1 {
                        break;
                    }
                    let pr = self.ot_pred_of[cur_b as usize];
                    if pr == NONE {
                        break;
                    }
                    let tpr = term(b, pr);
                    if tpr.op == O_BR && b.edge_target(tpr.b) != b.edge_target(tpr.c) {
                        let want_true = b.edge_target(tpr.b) == cur_b;
                        if branch_implies_exit(b, ptr, tpr.a, want_true, arg_hp, h_exits, h_k, h_ty, &env_k, &env_v) {
                            proven = true;
                            break;
                        }
                    }
                    if tpr.op != O_JMP {
                        break;
                    }
                    cur_b = pr;
                }
            }
            if !proven {
                return false;
            }
        }
        // Check exit redirection target (`out_edge`, or through a 0-param single-jump trampoline).
        let eb = b.edge_target(out_edge);
        let ebk = b.blocks[eb as usize];
        let mut exit_tgt = eb;
        let mut exit_tmpl = out_edge;
        let mut skip_blk = NONE;
        if ebk.param_len == 0 && ebk.len == 1 && term(b, eb).op == O_JMP && b.edge_nargs(out_edge) == 0 && !self.inl[b.edge_target(
            term(b, eb).a,
        ) as usize] {
            exit_tgt = b.edge_target(term(b, eb).a);
            exit_tmpl = term(b, eb).a;
            skip_blk = eb;
        }
        let ena = b.edge_nargs(exit_tmpl);
        for q_i in 0..ena {
            let a = b.edge_arg(exit_tmpl, q_i);
            let is_hp = (a & VPARAM) != 0 && (a & ~VPARAM) >= hb.param_start && (a & ~VPARAM) < hb.param_start + hb.param_len as u32;
            if !is_hp && self.defined_in(a) {
                return false;
            }
        }
        // Verify no block outside `h`'s loop (other than an exclusively-owned trampoline `skip_blk`) reads
        // any parameter or instruction of `h`, and no other block enters `skip_blk`.
        for k in 0..nb {
            if skip_blk != NONE && k as u32 != h {
                b.succ_edges(term(b, k as u32), &mut self.edges);
                for e in 0..self.edges.len() {
                    if b.edge_target(self.edges[e]) == skip_blk {
                        return false;
                    }
                }
            }
            if self.inl[k] || k as u32 == skip_blk {
                continue;
            }
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                lv::uses(b, b.insts[i as usize], &mut self.uses);
                for u_i in 0..self.uses.len() {
                    let v = self.uses[u_i];
                    if (v & VPARAM) != 0 {
                        let po = v & ~VPARAM;
                        if po >= hb.param_start && po < hb.param_start + hb.param_len as u32 {
                            return false;
                        }
                    } else if (v & VFLAG) == 0 && v != VNONE && v >= hb.start && v < hb.start + hb.len {
                        return false;
                    }
                }
            }
        }
        // Apply the collapse: fold entry chain branches and redirect reachable back-edges to `exit_tgt`.
        for j in 0..chain_blks.len() {
            if chain_is_br[j] {
                let bk = b.blocks[chain_blks[j] as usize];
                b.insts[(bk.start + bk.len - 1) as usize] = Inst {
                    op: O_JMP,
                    ty: T_NONE,
                    aux: 0,
                    a: chain_edges[j],
                    b: VNONE,
                    c: VNONE,
                };
            }
        }
        for j in 0..back_src.len() {
            let src = back_src[j];
            let ed = back_edge[j];
            self.args.truncate(0);
            for q_i in 0..ena {
                let a = b.edge_arg(exit_tmpl, q_i);
                if (a & VPARAM) != 0 && (a & ~VPARAM) >= hb.param_start && (a & ~VPARAM) < hb.param_start + hb.param_len as u32 {
                    self.args.push(b.edge_arg(ed, (a & ~VPARAM) - hb.param_start));
                } else {
                    self.args.push(a);
                }
            }
            let ne = b.edge(exit_tgt, &self.args);
            let sbk = b.blocks[src as usize];
            let ti = (sbk.start + sbk.len - 1) as usize;
            if b.insts[ti].op == O_JMP {
                b.insts[ti].a = ne;
            } else if b.insts[ti].op == O_BR {
                if b.insts[ti].b == ed {
                    b.insts[ti].b = ne;
                }
                if b.insts[ti].c == ed {
                    b.insts[ti].c = ne;
                }
            }
        }
        return true;
    }

    // Eliminate a countdown / preemption-tick check inside bounded innermost loop `h` (which may have
    // early `break` exits): when a dominating header or latch comparison proves at most `M` iterations
    // and header parameter `tk` starts at constant `C`, steps by `-S` on every reachable non-triggered
    // back-edge, and can never satisfy the check within `M` steps, replace the check branch with a jump
    // to its non-triggered edge.
    fn elide_countdown(self: &mut Self, b: &mut Body, ptr: u32, h: u32, p: u32, dpre: []u32, dpost: []u32) bool {
        let tp = term(b, p);
        if tp.op != O_JMP || b.edge_target(tp.a) != h {
            return false;
        }
        let mut back_src = StaticVector::<u32, 8>::new();
        let mut back_edge = StaticVector::<u32, 8>::new();
        for j in 0..self.lblocks.len() {
            let k = self.lblocks[j];
            b.succ_edges(term(b, k), &mut self.edges);
            for e in 0..self.edges.len() {
                if b.edge_target(self.edges[e]) == h {
                    if back_src.len() == 8 {
                        return false;
                    }
                    back_src.push(k);
                    back_edge.push(self.edges[e]);
                }
            }
        }
        if back_src.len() == 0 {
            return false;
        }
        let hb = b.blocks[h as usize];
        // Find the tightest proven iteration upper bound from any dominating exit branch.
        let mut best_m = NONE;
        let mut best_eb = NONE;
        for qi in 0..hb.param_len as u32 {
            let iv = VPARAM | hb.param_start + qi;
            let ty = b.params[(hb.param_start + qi) as usize];
            if !is_int(ty) || ty == T_I128 {
                continue;
            }
            let init = b.edge_arg(tp.a, qi);
            if !is_const(b, init) {
                continue;
            }
            let mut iv_op: u8 = 0;
            let mut iv_step: u64 = 0;
            let mut iv_next_same = VNONE;
            let mut ok_iv = true;
            for bi in 0..back_edge.len() {
                let nv = b.edge_arg(back_edge[bi], qi);
                if (nv & (VPARAM | VFLAG)) != 0 || nv == VNONE {
                    ok_iv = false;
                    break;
                }
                let si = b.insts[nv as usize];
                let (sop, sv) = if step_op(si.op) && si.a == iv && is_const(b, si.b) {
                    (base_op(si.op), si.b)
                } else if (si.op == O_ADD || si.op == O_ADDO) && si.b == iv && is_const(b, si.a) {
                    (O_ADD, si.a)
                } else {
                    ok_iv = false;
                    break;
                };
                let sc = raw_const(b, sv) & mask_of(type_bits(ty, ptr));
                if bi == 0 {
                    iv_op = sop;
                    iv_step = sc;
                    iv_next_same = nv;
                } else if sop != iv_op || sc != iv_step {
                    ok_iv = false;
                    break;
                } else if nv != iv_next_same {
                    iv_next_same = VNONE;
                }
            }
            if !ok_iv {
                continue;
            }
            let v0 = raw_const(b, init) & mask_of(type_bits(ty, ptr));
            for j in 0..self.lblocks.len() {
                let eb = self.lblocks[j];
                let (epre, epost) = (dpre[eb as usize], dpost[eb as usize]);
                let mut doms_all = true;
                for bi in 0..back_src.len() {
                    let s = back_src[bi] as usize;
                    if !(epre <= dpre[s] && dpost[s] <= epost) {
                        doms_all = false;
                        break;
                    }
                }
                if !doms_all {
                    continue;
                }
                let te = term(b, eb);
                if te.op != O_BR || (te.a & (VPARAM | VFLAG)) != 0 || te.a == VNONE {
                    continue;
                }
                let out_taken = !self.inl[b.edge_target(te.b) as usize];
                let out_other = !self.inl[b.edge_target(te.c) as usize];
                if out_taken == out_other {
                    continue;
                }
                let mut cmps = StaticVector::<Value, 2>::new();
                let cond_i = b.insts[te.a as usize];
                if cond_i.op == O_ICMP {
                    cmps.push(te.a);
                } else if !out_taken && cond_i.op == O_AND || out_taken && cond_i.op == O_OR {
                    if (cond_i.a & (VPARAM | VFLAG)) == 0 && cond_i.a != VNONE && b.insts[cond_i.a as usize].op == O_ICMP {
                        cmps.push(cond_i.a);
                    }
                    if (cond_i.b & (VPARAM | VFLAG)) == 0 && cond_i.b != VNONE && b.insts[cond_i.b as usize].op == O_ICMP {
                        cmps.push(cond_i.b);
                    }
                }
                for ci_idx in 0..cmps.len() {
                    let ci = b.insts[cmps[ci_idx] as usize];
                    let (x, kv, swap) = if is_const(b, ci.b) {
                        (ci.a, ci.b, false)
                    } else if is_const(b, ci.a) {
                        (ci.b, ci.a, true)
                    } else {
                        continue;
                    };
                    let mut post_step = false;
                    if x != iv {
                        if x != iv_next_same || iv_next_same == VNONE {
                            continue;
                        }
                        post_step = true;
                    }
                    let cmp_op = ast::pick(swap, mirror(ci.aux), ci.aux);
                    let kv_val = raw_const(b, kv) & mask_of(type_bits(ty, ptr));
                    let mut v = v0;
                    for k in 0..4096u32 {
                        let mut xv = v;
                        if post_step && le::int_fold(iv_op, ty, ptr, v, iv_step, &mut xv) != le::FOLD_OK {
                            break;
                        }
                        if le::icmp(cmp_op, ty, ptr, xv, kv_val) == out_taken {
                            let m_body = ast::pick(eb == h, k, k + 1);
                            if best_m == NONE || m_body < best_m {
                                best_m = m_body;
                                best_eb = eb;
                            }
                            break;
                        }
                        let mut nx: u64 = 0;
                        if le::int_fold(iv_op, ty, ptr, v, iv_step, &mut nx) != le::FOLD_OK {
                            break;
                        }
                        v = nx;
                    }
                }
            }
        }
        if best_m == NONE {
            return false;
        }
        let nb = b.blocks.len();
        // Look for a countdown header parameter `tk` whose check branch can never trigger within `best_m`.
        for qi in 0..hb.param_len as u32 {
            let tk = VPARAM | hb.param_start + qi;
            let ty = b.params[(hb.param_start + qi) as usize];
            if !is_int(ty) || ty == T_I128 {
                continue;
            }
            let init = b.edge_arg(tp.a, qi);
            if !is_const(b, init) {
                continue;
            }
            let bits = type_bits(ty, ptr);
            let mask = mask_of(bits);
            let c_init = raw_const(b, init) & mask;
            for j in 0..self.lblocks.len() {
                let br_blk = self.lblocks[j];
                let br_t = term(b, br_blk);
                if br_t.op != O_BR || br_t.b == br_t.c || (br_t.a & (VPARAM | VFLAG)) != 0 || br_t.a == VNONE {
                    continue;
                }
                let ci = b.insts[br_t.a as usize];
                if ci.op != O_ICMP {
                    continue;
                }
                let (tk_next, rel) = if is_const(b, ci.b) && (raw_const(b, ci.b) & mask) == 0 {
                    (ci.a, ci.aux)
                } else if is_const(b, ci.a) && (raw_const(b, ci.a) & mask) == 0 {
                    (ci.b, mirror(ci.aux))
                } else {
                    continue;
                };
                if (tk_next & (VPARAM | VFLAG)) != 0 || tk_next == VNONE || !self.defined_in(tk_next) || b.type_of(
                    tk_next,
                ) != ty {
                    continue;
                }
                let st = b.insts[tk_next as usize];
                let step = if (st.op == O_SUB || st.op == O_SUBO) && st.a == tk && is_const(b, st.b) {
                    raw_const(b, st.b) & mask
                } else if (st.op == O_ADD || st.op == O_ADDO) && st.a == tk && is_const(b, st.b) {
                    0u64.wrapping_sub(raw_const(b, st.b)) & mask
                } else if (st.op == O_ADD || st.op == O_ADDO) && st.b == tk && is_const(b, st.a) {
                    0u64.wrapping_sub(raw_const(b, st.a)) & mask
                } else {
                    0u64
                };
                if step == 0 {
                    continue;
                }
                let (dead_edge, live_edge, kind) = if rel == C_EQ {
                    (br_t.b, br_t.c, 0u8)
                } else if rel == C_NE {
                    (br_t.c, br_t.b, 0u8)
                } else if rel == C_SLE {
                    (br_t.b, br_t.c, 1u8)
                } else if rel == C_SGT {
                    (br_t.c, br_t.b, 1u8)
                } else if rel == C_SLT {
                    (br_t.b, br_t.c, 2u8)
                } else if rel == C_SGE {
                    (br_t.c, br_t.b, 2u8)
                } else {
                    continue;
                };
                let n_max = ast::pick(best_eb == h && br_blk == h, best_m + 1, best_m);
                if !countdown_safe(c_init, step, bits, n_max, kind) {
                    continue;
                }
                // Verify by induction that ignoring `dead_edge`, every reachable back-edge passes `tk_next`.
                fill(&mut self.ot_reach, nb, false);
                self.ot_q.truncate(0);
                self.ot_reach[h as usize] = true;
                self.ot_q.push(h);
                let mut q_i: usize = 0;
                while q_i < self.ot_q.len() && q_i < nb {
                    let u = self.ot_q[q_i];
                    q_i += 1;
                    b.succ_edges(term(b, u), &mut self.edges);
                    for e in 0..self.edges.len() {
                        let ed = self.edges[e];
                        if u == br_blk && ed == dead_edge {
                            continue;
                        }
                        let s = b.edge_target(ed);
                        if self.inl[s as usize] && s != h && !self.ot_reach[s as usize] {
                            self.ot_reach[s as usize] = true;
                            self.ot_q.push(s);
                        }
                    }
                }
                if !self.ot_reach[br_blk as usize] {
                    continue;
                }
                let mut ind_ok = true;
                for bi in 0..back_src.len() {
                    if !self.ot_reach[back_src[bi] as usize] {
                        continue;
                    }
                    let ba = b.edge_arg(back_edge[bi], qi);
                    if ba == tk_next {
                        continue;
                    }
                    if (ba & VPARAM) == 0 {
                        ind_ok = false;
                        break;
                    }
                    let jb = self.powner[(ba & ~VPARAM) as usize];
                    if jb == h || !self.inl[jb as usize] {
                        ind_ok = false;
                        break;
                    }
                    let jpi = (ba & ~VPARAM) - b.blocks[jb as usize].param_start;
                    for ri in 0..self.ot_q.len() {
                        let u = self.ot_q[ri];
                        b.succ_edges(term(b, u), &mut self.edges);
                        for e in 0..self.edges.len() {
                            let ed = self.edges[e];
                            if u == br_blk && ed == dead_edge {
                                continue;
                            }
                            if b.edge_target(ed) == jb {
                                let ea = b.edge_arg(ed, jpi);
                                if ea != tk_next && ea != ba {
                                    ind_ok = false;
                                    break;
                                }
                            }
                        }
                        if !ind_ok {
                            break;
                        }
                    }
                    if !ind_ok {
                        break;
                    }
                }
                if !ind_ok {
                    continue;
                }
                let bbk = b.blocks[br_blk as usize];
                b.insts[(bbk.start + bbk.len - 1) as usize] = Inst {
                    op: O_JMP,
                    ty: T_NONE,
                    aux: 0,
                    a: live_edge,
                    b: VNONE,
                    c: VNONE,
                };
                return true;
            }
        }
        return false;
    }

    fn dead_loop(self: &mut Self, b: &mut Body, ptr: u32, h: u32, p: u32, size: u32, dpre: []u32, dpost: []u32) bool {
        if size > 4 * CF_SIZE || term(b, p).op != O_JMP || b.edge_target(term(b, p).a) != h {
            return false;
        }
        let mut exit_b = NONE;
        let mut exit_edge = NONE;
        let mut dead_arg = Vector::<bool>::new();
        let mut any_dead_arg = false;
        let mut exit_brs = Vector::<u32>::new();
        for j in 0..self.lblocks.len() {
            let k = self.lblocks[j];
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len - 1 {
                let u = b.insts[i as usize];
                if !dead_pure(b, u) {
                    return false;
                }
            }
            let t = term(b, k);
            if t.op != O_JMP && t.op != O_BR && t.op != O_SWITCH {
                return false;
            }
            let mut has_in = false;
            let mut has_out = false;
            b.succ_edges(t, &mut self.edges);
            for e in 0..self.edges.len() {
                let ed = self.edges[e];
                let x = b.edge_target(ed);
                if self.inl[x as usize] {
                    has_in = true;
                    continue;
                }
                has_out = true;
                if exit_b == NONE {
                    exit_b = x;
                    exit_edge = ed;
                    let na = b.edge_nargs(ed);
                    fill(&mut dead_arg, na as usize, false);
                    for q in 0..na {
                        if self.defined_in(b.edge_arg(ed, q)) {
                            dead_arg[q as usize] = true;
                            any_dead_arg = true;
                        }
                    }
                } else {
                    if x != exit_b || b.edge_nargs(ed) != b.edge_nargs(exit_edge) {
                        return false;
                    }
                    for q in 0..b.edge_nargs(ed) {
                        if !dead_arg[q as usize] && b.edge_arg(ed, q) != b.edge_arg(exit_edge, q) {
                            dead_arg[q as usize] = true;
                            any_dead_arg = true;
                        }
                    }
                }
            }
            if has_in && has_out && t.op == O_BR {
                let dom_latch = k == h || k == self.latch || k as usize < dpre.len() && self.latch as usize < dpre.len() && (k == 0 || dpre[k as usize] != 0) && dpre[k as usize] <= dpre[self.latch as usize] && dpost[self.latch as usize] <= dpost[k as usize];
                if dom_latch {
                    exit_brs.push(k);
                }
            }
        }
        if exit_b == NONE || exit_brs.len() == 0 {
            return false;
        }
        let ex_ps = b.blocks[exit_b as usize].param_start;
        if any_dead_arg {
            for q in 0..dead_arg.len() {
                if !dead_arg[q] {
                    continue;
                }
                let ty = b.params[ex_ps as usize + q];
                if !(is_int(ty) && ty != T_I128 || ty == T_PTR || ty == T_F32 || ty == T_F64) {
                    return false;
                }
            }
        }
        let mut finite = (b.pflags & PF_TOTAL) != 0;
        for q in 0..exit_brs.len() {
            let eb = exit_brs[q];
            if self.cf_test(b, ptr, h, p, eb) && !self.cf_guard || self.dead_finite_extra(b, ptr, h, p, eb) {
                finite = true;
                break;
            }
        }
        if !finite {
            return false;
        }
        // Reject if any block outside the loop reads a value defined inside the loop, or any exit block
        // parameter marked dead (`dead_arg`).
        let scanned = !any_dead_arg && self.close_scan(h, b.blocks.len(), dpre, dpost);
        let nscan = if scanned {
            self.xscan.len()
        } else {
            b.blocks.len()
        };
        let na_u32 = dead_arg.len() as u32;
        for j in 0..nscan {
            let k = if scanned {
                self.xscan[j] as usize
            } else {
                j
            };
            if self.inl[k] {
                continue;
            }
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                self.outside_uses(b, b.insts[i as usize]);
                for u in 0..self.uses.len() {
                    let v = self.uses[u];
                    if self.defined_in(v) {
                        return false;
                    }
                    if any_dead_arg && (v & VPARAM) != 0 && (v & VFLAG) == 0 && v != VNONE {
                        let pid = v & ~VPARAM;
                        if pid >= ex_ps && pid < ex_ps + na_u32 && dead_arg[(pid - ex_ps) as usize] {
                            return false;
                        }
                    }
                }
            }
        }
        let pb = b.blocks[p as usize];
        let at = pb.start + pb.len - 1;
        let new_edge = if !any_dead_arg {
            exit_edge
        } else {
            let xb = b.blocks.len() as u32;
            let start = b.insts.len() as u32;
            self.args.truncate(0);
            for q in 0..dead_arg.len() {
                if !dead_arg[q] {
                    self.args.push(b.edge_arg(exit_edge, q as u32));
                } else {
                    let ty = b.params[ex_ps as usize + q];
                    let ci = if ty == T_F32 || ty == T_F64 {
                        Inst { op: O_FCONST, ty: ty, aux: 0, a: 0, b: 0, c: VNONE }
                    } else {
                        iconst_of(ty, 0)
                    };
                    self.args.push(b.push_at(ci, at));
                }
            }
            let to_exit = b.edge(exit_b, &self.args);
            let _ = b.push_at(Inst { op: O_JMP, ty: T_NONE, aux: 0, a: to_exit, b: VNONE, c: VNONE }, at);
            b.blocks.push(
                Block {
                    start: start,
                    len: b.insts.len() as u32 - start,
                    param_start: b.params.len() as u32,
                    param_len: 0,
                    flags: pb.flags,
                },
            );
            push_count(b, p);
            self.inl.push(false);
            self.proxy.push(p);
            while self.owner.len() < b.insts.len() {
                self.owner.push(xb);
            }
            let noargs: []Value = [];
            b.edge(xb, noargs)
        };
        b.insts[at as usize] = Inst { op: O_JMP, ty: T_NONE, aux: 0, a: new_edge, b: VNONE, c: VNONE };
        return true;
    }

    // Additional guaranteed-finiteness proofs for `dead_loop` beyond `cf_test` without wrap guard:
    // pointer induction variables (`O_PTRADD` with `inbounds` or unit byte step), checked unit steps
    // (`O_ADDO`/`O_SUBO`), and shrinking unsigned shifts/divisions (`O_LSHR` by `1..w`, `O_UDIV` by `>= 2`).
    fn dead_finite_extra(self: &mut Self, b: &Body, ptr: u32, h: u32, p: u32, eb: u32) bool {
        let hb = b.blocks[h as usize];
        let pe = term(b, p).a;
        b.succ_edges(term(b, self.latch), &mut self.edges);
        let mut be = NONE;
        for j in 0..self.edges.len() {
            if b.edge_target(self.edges[j]) == h {
                be = self.edges[j];
            }
        }
        if be == NONE {
            return false;
        }
        self.cf_h = h;
        self.cf_init.truncate(0);
        self.cf_next.truncate(0);
        for j in 0..hb.param_len as u32 {
            self.cf_init.push(b.edge_arg(pe, j));
            self.cf_next.push(b.edge_arg(be, j));
        }
        let t = term(b, eb);
        let stay_true = self.inl[b.edge_target(t.b) as usize];
        return self.dead_finite_cond(b, ptr, h, stay_true, t.a, 0);
    }

    fn dead_finite_cond(self: &Self, b: &Body, ptr: u32, h: u32, stay_true: bool, cond: Value, depth: u32) bool {
        if depth > 4 || (cond & (VPARAM | VFLAG)) != 0 || cond == VNONE || !self.defined_in(cond) {
            return false;
        }
        let ci = b.insts[cond as usize];
        if stay_true {
            if ci.op == O_AND {
                return self.dead_finite_cond(b, ptr, h, true, ci.a, depth + 1) || self.dead_finite_cond(
                    b,
                    ptr,
                    h,
                    true,
                    ci.b,
                    depth + 1,
                );
            }
            if ci.op == O_SELECT && is_const(b, ci.c) && raw_const(b, ci.c) == 0 {
                return self.dead_finite_cond(b, ptr, h, true, ci.a, depth + 1) || self.dead_finite_cond(
                    b,
                    ptr,
                    h,
                    true,
                    ci.b,
                    depth + 1,
                );
            }
        } else {
            if ci.op == O_OR {
                return self.dead_finite_cond(b, ptr, h, false, ci.a, depth + 1) || self.dead_finite_cond(
                    b,
                    ptr,
                    h,
                    false,
                    ci.b,
                    depth + 1,
                );
            }
            if ci.op == O_SELECT && is_const(b, ci.b) && raw_const(b, ci.b) != 0 {
                return self.dead_finite_cond(b, ptr, h, false, ci.a, depth + 1) || self.dead_finite_cond(
                    b,
                    ptr,
                    h,
                    false,
                    ci.c,
                    depth + 1,
                );
            }
        }
        if ci.op != O_ICMP {
            return false;
        }
        let hb = b.blocks[h as usize];
        let (x, bound, pred) = if self.defined_in(ci.a) && !self.defined_in(ci.b) {
            (ci.a, ci.b, ci.aux)
        } else if self.defined_in(ci.b) && !self.defined_in(ci.a) {
            (ci.b, ci.a, mirror(ci.aux))
        } else {
            return false;
        };
        let stay = if stay_true {
            pred
        } else {
            opposite(pred)
        };
        let mut q = VNONE;
        if self.header_param(x) {
            q = x;
        } else {
            for j in 0..hb.param_len as u32 {
                if self.cf_next[j as usize] == x {
                    q = VPARAM | hb.param_start + j;
                    break;
                }
            }
        }
        if !self.header_param(q) {
            return false;
        }
        let qi = (q & ~VPARAM) - hb.param_start;
        let ty = b.params[(q & ~VPARAM) as usize];
        let nv = self.cf_next[qi as usize];
        if (nv & (VPARAM | VFLAG)) != 0 || nv == VNONE || !self.defined_in(nv) {
            return false;
        }
        let si = b.insts[nv as usize];
        if ty == T_PTR && si.op == O_PTRADD && si.a == q {
            if si.b != VNONE && !is_const(b, si.b) {
                return false;
            }
            let ix = if si.b == VNONE {
                0i64
            } else {
                raw_const(b, si.b) as i64 * scale_of(si) as i64
            };
            let disp = ix + (si.c as i32) as i64;
            let inb = (si.aux & PTR_INBOUNDS) != 0;
            return stay == C_ULT && disp > 0 && (disp == 1 || inb) || stay == C_UGT && disp < 0 && (disp == -1 || inb) || stay == C_NE && (disp == 1 || disp == -1);
        }
        if !is_int(ty) || ty == T_I128 {
            return false;
        }
        let w = type_bits(ty, ptr);
        if si.op == O_ADDO || si.op == O_SUBO || si.op == O_ADD || si.op == O_SUB {
            let mut step: u64 = 0;
            if (si.op == O_ADDO || si.op == O_ADD) && si.a == q && is_const(b, si.b) {
                step = raw_const(b, si.b);
            } else if (si.op == O_ADDO || si.op == O_ADD) && si.b == q && is_const(b, si.a) {
                step = raw_const(b, si.a);
            } else if (si.op == O_SUBO || si.op == O_SUB) && si.a == q && is_const(b, si.b) {
                step = 0u64.wrapping_sub(raw_const(b, si.b));
            } else {
                return false;
            }
            let s = sign_extend(step, w);
            return s == 1 && (stay == C_ULT || stay == C_SLT || stay == C_NE) || s == -1 && (stay == C_UGT || stay == C_SGT || stay == C_NE);
        }
        if is_const(b, bound) && raw_const(b, bound) == 0 && (stay == C_NE || stay == C_UGT) {
            if si.op == O_LSHR && si.a == q && is_const(b, si.b) {
                let k = raw_const(b, si.b) & mask_of(w);
                return k >= 1 && k < w as u64;
            }
            if si.op == O_UDIV && si.a == q && is_const(b, si.b) {
                let d = raw_const(b, si.b) & mask_of(w);
                return d >= 2;
            }
        }
        return false;
    }

    // Replace loop `h` (preheader `p`, blocks `lblocks`, `size` instructions) by the values it leaves with
    // (the module comment), when no instruction of it has an effect or traps, it leaves only by a counted
    // exit, each value it leaves with is a polynomial of the iteration, and the copies of the iterations
    // take at most `budget` instructions. A loop with effects stays, its exit edge entering a block that
    // computes the polynomial values it leaves with (the others pass through), when it leaves only by the
    // counted exit (or never comes back: a return, a panic, a trap) and needs no guard. A loop of one block
    // whose one effect fills or copies consecutive elements (`mem_run`) goes too, a `memset` or `memcpy` in
    // its place (LLVM's loop idiom recognition). Whether it did.
    fn final_values(
        self: &mut Self,
        b: &mut Body,
        ptr: u32,
        h: u32,
        p: u32,
        size: u32,
        budget: u32,
        dpre: []u32,
        dpost: []u32,
        cl: Classes,
    ) bool {
        if size > CF_SIZE || term(b, p).op != O_JMP || b.edge_target(term(b, p).a) != h {
            return false;
        }
        let mut eb = NONE;
        let mut pure = true;
        // The stores and loads of a fill or copy (`mem_run`, `mem_pairs`): the first of each, NONE for none.
        let mut sts = StaticVector::<u32, MR_PAIRS>::new();
        let mut lds = StaticVector::<u32, MR_PAIRS>::new();
        for j in 0..self.lblocks.len() {
            let k = self.lblocks[j];
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len - 1 {
                let u = b.insts[i as usize];
                if cf_pure(b, u) {
                    continue;
                }
                if u.op == O_STORE && sts.len() < MR_PAIRS {
                    sts.push(i);
                } else if u.op == O_LOAD && lds.len() < MR_PAIRS {
                    lds.push(i);
                } else {
                    pure = false;
                }
            }
            let t = term(b, k);
            if t.op != O_JMP && t.op != O_BR && t.op != O_SWITCH {
                if t.op != O_PANIC && t.op != O_UNREACHABLE && t.op != O_RET {
                    return false;
                }
                pure = false;
            }
            b.succ_edges(t, &mut self.edges);
            for e in 0..self.edges.len() {
                let x = b.edge_target(self.edges[e]);
                if self.inl[x as usize] {
                    continue;
                }
                // A failure path (a bounds check's panic) never comes back.
                let op = term(b, x).op;
                if op == O_PANIC || op == O_UNREACHABLE {
                    pure = false;
                    continue;
                }
                if eb != NONE {
                    return false;
                }
                eb = k;
            }
        }
        if eb != h && eb != self.latch || !self.cf_test(b, ptr, h, p, eb) {
            return false;
        }
        // A store and its load are no effect when they fill or copy, else the loop stays; so are stores
        // of the loads of the same bytes of an element, which copy it.
        let mut run = Option::<MemRun>::None;
        let st = if sts.len() == 1 {
            sts[0]
        } else {
            NONE
        };
        let ld = if lds.len() == 1 {
            lds[0]
        } else {
            NONE
        };
        // Not a loop the vectorizer left its rest to: those few iterations stay inline.
        let rest = (b.blocks[h as usize].flags & (BLOCK_NOVEC | BLOCK_EPI)) != 0;
        if st != NONE && lds.len() <= 1 && pure && !rest {
            run = self.mem_run(b, ptr, cl, h, eb, st, ld);
        } else if sts.len() > 1 && lds.len() == sts.len() && pure && !rest {
            run = self.mem_pairs(b, ptr, cl, h, eb, &sts, &lds);
        }
        if (sts.len() != 0 || lds.len() != 0) && run.is_none() {
            pure = false;
        }
        // Every test before `close` changes the body: a failed one leaves it as it was.
        if !pure && self.cf_guard || !self.close_plan(b, h, dpre, dpost) {
            return false;
        }
        let t0 = term(b, eb);
        let out0 = ast::pick(self.inl[b.edge_target(t0.b) as usize], t0.c, t0.b);
        // The exit edge's arguments once `close` lands it: its own, then the `lout` values its target lands.
        self.cf_leave.truncate(0);
        for q in 0..b.edge_nargs(out0) {
            self.cf_leave.push(b.edge_arg(out0, q));
        }
        let otg = b.edge_target(out0);
        if self.lout.len() != 0 && self.tused[otg as usize] {
            let mut mask: u32 = 0;
            for ti in 0..self.tgts.len() {
                if self.tgts[ti] == otg {
                    mask = self.tmask[ti];
                    break;
                }
            }
            for q in 0..self.lout.len() {
                if (mask & 1u32 << q as u32) != 0 {
                    self.cf_leave.push(self.lout[q]);
                }
            }
        }
        self.cf_resolve(b, ptr);
        // The values that leave as polynomials in their types' bits, of degrees up to CF_DEG (`cf_poly`):
        // all of them when the loop goes, at least one when it stays.
        let na = self.cf_leave.len() as u32;
        fill(&mut self.cf_poly, na as usize, false);
        let mut d: u32 = 0;
        let mut any = false;
        // A loop that stays computes its counter for its test: the counter's values leave as they are,
        // unless the start and the bound are constants (the values are).
        let qi = ((self.cf_q & ~VPARAM) - b.blocks[h as usize].param_start) as usize;
        let qn = self.cf_next[qi];
        let known = is_const(b, self.cf_init[qi]) && (self.cf_bound == VNONE || is_const(b, self.cf_bound));
        for q in 0..na {
            let v = self.cf_leave[q as usize];
            if !pure && !known && (v == self.cf_q || v == self.cf_x || v == qn) {
                continue;
            }
            if self.defined_in(v) {
                let f = self.fact(b, ptr, v);
                let w = type_bits(b.type_of(v), ptr);
                if f.st != PS_YES || !f.rng && f.m < w || f.deg >= 2 && w.max(self.cf_w) + factorial_twos(f.deg) > 128 {
                    if pure {
                        return false;
                    }
                    continue;
                }
                self.cf_poly[q as usize] = true;
                any = true;
                d = d.max(f.deg);
            }
        }
        if !pure && !any {
            return false;
        }
        // The instructions the values and the counter's test read, in an order each one's operands of
        // the same iteration come first; the header parameters they read, and those parameters' back
        // edge values.
        fill(&mut self.cf_idx, b.insts.len(), NONE);
        fill(&mut self.cf_need, self.cf_init.len(), false);
        self.cf_order.truncate(0);
        if !self.cf_visit(b, self.cf_x) {
            return false;
        }
        for q in 0..na {
            if self.cf_poly[q as usize] && !self.cf_visit(b, self.cf_leave[q as usize]) {
                return false;
            }
        }
        if self.cf_order.len() as u32 * (d + 1) > budget {
            return false;
        }
        self.close_apply(b);
        let t = term(b, eb);
        let out = ast::pick(self.inl[b.edge_target(t.b) as usize], t.c, t.b);
        // The block that computes the values (the iterations 0 to `d`, the trip count, the values), with a
        // parameter per value that passes through.
        let xb = b.blocks.len() as u32;
        let start = b.insts.len() as u32;
        let ps = b.params.len() as u32;
        let mut np2: u16 = 0;
        for q in 0..na {
            let v = b.edge_arg(out, q);
            if self.defined_in(v) && !self.cf_poly[q as usize] {
                b.params.push(b.type_of(v));
                np2 += 1;
            }
        }
        let at = b.blocks[eb as usize].start + b.blocks[eb as usize].len - 1;
        self.cf_at = at;
        let n = self.cf_order.len();
        let np = self.cf_init.len();
        fill(&mut self.cf_val, n * (d as usize + 1), VNONE);
        fill(&mut self.cf_pv, np * (d as usize + 1), VNONE);
        for k in 0..d + 1 {
            for j in 0..np {
                if self.cf_need[j] {
                    self.cf_pv[k as usize * np + j] = if k == 0 {
                        self.cf_init[j]
                    } else {
                        self.cf_of(b, self.cf_next[j], k - 1)
                    };
                }
            }
            for o in 0..n {
                let i = self.cf_order[o];
                let mut c = b.insts[i as usize];
                let f = op_form(c.op);
                if lv::operand_a(f) {
                    c.a = self.cf_of(b, c.a, k);
                }
                if lv::operand_b(f) && c.b != VNONE {
                    c.b = self.cf_of(b, c.b, k);
                }
                if lv::operand_c(f) {
                    c.c = self.cf_of(b, c.c, k);
                }
                self.cf_val[k as usize * n + o] = b.push_at(c, i);
            }
        }
        let x0 = self.cf_of(b, self.cf_x, 0);
        let count = self.cf_count(b, x0);
        self.args.truncate(0);
        let mut kept: u32 = 0;
        for q in 0..na {
            let v = b.edge_arg(out, q);
            let r = if self.cf_poly[q as usize] {
                self.cf_value(b, ptr, v, count)
            } else if self.defined_in(v) {
                kept += 1;
                VPARAM | ps + kept - 1
            } else {
                v
            };
            self.args.push(r);
        }
        let mut did_mb = false;
        let mut mstart: u32 = 0;
        let mut mb: u32 = NONE;
        if let Some(m) = run {
            if m.dst_load != NONE && m.extra == 0 {
                let z = b.push_at(iconst_of(b.type_of(count), 0), at);
                let nz = b.push_at(Inst { op: O_ICMP, ty: T_I8, aux: C_NE, a: count, b: z, c: VNONE }, at);
                mb = xb + 1;
                let e_run = b.edge(mb, []);
                let e_skip = b.edge(b.edge_target(out), &self.args);
                let _ = b.push_at(Inst { op: O_BR, ty: T_NONE, aux: 0, a: nz, b: e_run, c: e_skip }, at);
                did_mb = true;
            } else if m.dst_load != NONE {
                let mut mm = m;
                mm.dst = b.push_at(b.insts[m.dst_load as usize], at);
                self.mem_put(b, ptr, mm, count);
            } else {
                self.mem_put(b, ptr, m, count);
            }
        }
        let target = b.edge_target(out);
        if !did_mb {
            let e = b.edge(target, &self.args);
            let _ = b.push_at(Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e, b: 0, c: 0 }, at);
        }
        let pb = b.blocks[p as usize];
        b.blocks.push(
            Block { start: start, len: b.insts.len() as u32 - start, param_start: ps, param_len: np2, flags: pb.flags },
        );
        if b.counts.len() + 1 == b.blocks.len() {
            let xc = if pure {
                b.counts[p as usize]
            } else {
                b.counts[eb as usize].min(b.counts[target as usize])
            };
            b.counts.push(xc);
        }
        self.inl.push(false);
        while self.powner.len() < b.params.len() {
            self.powner.push(xb);
        }
        if did_mb {
            while self.owner.len() < b.insts.len() {
                self.owner.push(xb);
            }
            mstart = b.insts.len() as u32;
            let mut mm = run.unwrap();
            mm.dst = b.push_at(b.insts[mm.dst_load as usize], at);
            self.mem_put(b, ptr, mm, count);
            let e_done = b.edge(target, &self.args);
            let _ = b.push_at(Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e_done, b: 0, c: 0 }, at);
            b.blocks.push(
                Block {
                    start: mstart,
                    len: b.insts.len() as u32 - mstart,
                    param_start: b.params.len() as u32,
                    param_len: 0,
                    flags: pb.flags,
                },
            );
            push_count(b, p);
            self.inl.push(false);
            while self.owner.len() < b.insts.len() {
                self.owner.push(mb);
            }
        }
        if !pure {
            // The exit edge enters the block with the values that pass through.
            self.proxy.push(target);
            self.args.truncate(0);
            for q in 0..na {
                let v = b.edge_arg(out, q);
                if self.defined_in(v) && !self.cf_poly[q as usize] {
                    self.args.push(v);
                }
            }
            let ex = b.edge(xb, &self.args);
            let ti = (b.blocks[eb as usize].start + b.blocks[eb as usize].len - 1) as usize;
            let mut tt = b.insts[ti];
            if tt.b == out {
                tt.b = ex;
            } else {
                tt.c = ex;
            }
            b.insts[ti] = tt;
            while self.owner.len() < b.insts.len() {
                self.owner.push(xb);
            }
            return true;
        }
        self.proxy.push(p);
        if did_mb {
            self.proxy.push(p);
        }
        // The preheader enters the block, or a guard that enters it when the bound lets the counter step
        // without wrapping and the loop otherwise.
        let mut to = xb;
        if self.cf_guard {
            to = b.blocks.len() as u32;
            let gs = b.insts.len() as u32;
            let ty = b.type_of(self.cf_bound);
            let lim = b.push_at(iconst_of(ty, self.cf_limit), at);
            let cond = if self.cf_up {
                ast::pick(self.cf_signed, C_SLE, C_ULE)
            } else {
                ast::pick(self.cf_signed, C_SGE, C_UGE)
            };
            let g = b.push_at(Inst { op: O_ICMP, ty: T_I8, aux: cond, a: self.cf_bound, b: lim, c: VNONE }, at);
            let ex = b.edge(xb, []);
            let _ = b.push_at(Inst { op: O_BR, ty: T_NONE, aux: 0, a: g, b: ex, c: term(b, p).a }, at);
            b.blocks.push(
                Block {
                    start: gs,
                    len: b.insts.len() as u32 - gs,
                    param_start: b.params.len() as u32,
                    param_len: 0,
                    flags: pb.flags,
                },
            );
            push_count(b, p);
            self.inl.push(false);
            self.proxy.push(p);
        }
        let pe = b.edge(to, []);
        b.insts[(pb.start + pb.len - 1) as usize] = Inst { op: O_JMP, ty: T_NONE, aux: 0, a: pe, b: 0, c: 0 };
        while self.owner.len() < b.insts.len() {
            self.owner.push(xb);
        }
        return true;
    }

    // The fill or copy that store `st` (and load `ld` for a copy, else NONE) of loop `h` makes, when each
    // iteration writes the element after the last one (`MemRun`): the store's address `base + r * n + off`
    // (`r` a header parameter stepping by 1, `base` from before the loop, `n` the stored bytes), its value
    // from before the loop of one byte (a fill), or the load of `src + r * n + off` that the store alone
    // reads, its bytes apart from the store's (a copy). The loop is one block, or a header that exits (`eb`)
    // and a latch: a store in the header runs once more than the back edge, one in the latch as often.
    // None else.
    fn mem_run(self: &mut Self, b: &Body, ptr: u32, cl: Classes, h: u32, eb: u32, st: u32, ld: u32) Option<MemRun> {
        let none = Option::<MemRun>::None;
        if self.lblocks.len() > 2 {
            return none;
        }
        let sb = self.owner[st as usize];
        let extra: u32 = if sb == h {
            1
        } else if eb == h && sb == self.latch {
            0
        } else {
            return none;
        };
        let t = b.insts[st as usize];
        let ty = b.type_of(t.b);
        if !is_int(ty) || ty == T_I128 || (t.aux & MEM_VOLATILE) != 0 {
            return none;
        }
        let n = type_bytes(ty, ptr);
        let mut dst_load = NONE;
        let mut copy_ld = ld;
        if ld != NONE && t.b != ld {
            let l = b.insts[ld as usize];
            let ltag = tbaa(l);
            let stag = tbaa(t);
            let apart_ld = self.apart(cl, st, ld) || ltag != 0 && stag != 0 && ltag != stag;
            if l.op == O_LOAD && l.ty == T_PTR && (l.aux & MEM_VOLATILE) == 0 && !self.defined_in(l.a) && self.owner[ld as usize] == sb && apart_ld && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && self.read_only_by(
                b,
                ld,
                t.a,
            ) {
                dst_load = ld;
                copy_ld = NONE;
            } else {
                return none;
            }
        }
        let (dst, idx, doff) = self.run_addr(b, h, t.a, t.c, n, dst_load);
        if dst == VNONE {
            return none;
        }
        let mut m = MemRun {
            copy: copy_ld != NONE,
            dst: ast::pick(dst_load == NONE, dst, VNONE),
            dst_load: dst_load,
            src: VNONE,
            idx: idx,
            scale: n,
            doff: doff,
            soff: 0,
            byte: VNONE,
            k: 0,
            extra: extra,
        };
        if copy_ld == NONE {
            if self.defined_in(t.b) {
                return none;
            }
            if n == 1 {
                m.byte = t.b;
                return Some(m);
            }
            // A constant of one byte repeated.
            if !is_const(b, t.b) {
                return none;
            }
            let k = raw_const(b, t.b) & mask_of(8 * n);
            let c = k & 0xFF;
            for q in 1..n {
                if (k >> (8 * q) as u64 & 0xFF) != c {
                    return none;
                }
            }
            m.k = c;
            return Some(m);
        }
        let l = b.insts[copy_ld as usize];
        if t.b != copy_ld || l.ty != ty || (l.aux & MEM_VOLATILE) != 0 || !self.apart(cl, st, copy_ld) {
            return none;
        }
        if !self.read_only_by(b, copy_ld, st) {
            return none;
        }
        let (src, sidx, soff) = self.run_addr(b, h, l.a, l.c, n, VNONE);
        if src == VNONE || sidx != idx {
            return none;
        }
        m.src = src;
        m.soff = soff;
        return Some(m);
    }

    // Whether instruction `by` of the loop alone reads value `v`: no other instruction's operand, no edge's
    // argument.
    fn read_only_by(self: &mut Self, b: &Body, v: Value, by: u32) bool {
        for j in 0..self.lblocks.len() {
            let bk = b.blocks[self.lblocks[j] as usize];
            for i in bk.start..bk.start + bk.len {
                if i == by {
                    continue;
                }
                let u = b.insts[i as usize];
                lv::uses(b, u, &mut self.uses);
                for q in 0..self.uses.len() {
                    if self.uses[q] == v {
                        return false;
                    }
                }
                b.succ_edges(u, &mut self.edges);
                for e in 0..self.edges.len() {
                    for q in 0..b.edge_nargs(self.edges[e]) {
                        if b.edge_arg(self.edges[e], q) == v {
                            return false;
                        }
                    }
                }
            }
        }
        return true;
    }

    // The copy that stores `sts` of the loads `lds` make (`mem_run`'s with more than one pair): each store's
    // value the load of its own type of one of `lds`, which it alone reads, its bytes apart from every
    // store's; the stores through `dst + r * e + off` and the loads through `src + r * e + off'`, `e` the
    // scale of both addresses, at the same offsets from the lowest, the pairs covering `e` bytes once (each
    // iteration copies element `r` whole), in one block. None else.
    fn mem_pairs(self: &mut Self, b: &Body, ptr: u32, cl: Classes, h: u32, eb: u32, sts: []u32, lds: []u32) Option<
        MemRun
    > {
        let none = Option::<MemRun>::None;
        if self.lblocks.len() > 2 {
            return none;
        }
        let sb = self.owner[sts[0] as usize];
        let extra: u32 = if sb == h {
            1
        } else if eb == h && sb == self.latch {
            0
        } else {
            return none;
        };
        let a0 = b.insts[sts[0] as usize].a;
        if (a0 & (VPARAM | VFLAG)) != 0 || a0 == VNONE || b.insts[a0 as usize].op != O_PTRADD {
            return none;
        }
        let e = scale_of(b.insts[a0 as usize]);
        let mut m = MemRun {
            copy: true,
            dst: VNONE,
            dst_load: NONE,
            src: VNONE,
            idx: NONE,
            scale: e,
            byte: VNONE,
            extra: extra,
        };
        // Per pair, the stored bytes' offset from the destination's element and the loaded one's.
        let mut offs = StaticVector::<(i64, i64, u32), MR_PAIRS>::new();
        for x in 0..sts.len() {
            let t = b.insts[sts[x] as usize];
            let ty = b.type_of(t.b);
            if self.owner[sts[x] as usize] != sb || (t.aux & MEM_VOLATILE) != 0 || !(is_int(ty) && ty != T_I128 || is_float(
                ty,
            )) || !lds.contains(&t.b) {
                return none;
            }
            let l = b.insts[t.b as usize];
            if l.ty != ty || (l.aux & MEM_VOLATILE) != 0 || !self.read_only_by(b, t.b, sts[x]) {
                return none;
            }
            let (dst, idx, doff) = self.run_addr(b, h, t.a, t.c, e, VNONE);
            let (src, sidx, soff) = self.run_addr(b, h, l.a, l.c, e, VNONE);
            if dst == VNONE || src == VNONE || sidx != idx || m.dst != VNONE && (dst != m.dst || src != m.src || idx != m.idx) {
                return none;
            }
            m.dst = dst;
            m.src = src;
            m.idx = idx;
            offs.push(((doff as i32) as i64, (soff as i32) as i64, type_bytes(ty, ptr)));
        }
        for y in 0..lds.len() {
            for z in 0..sts.len() {
                if !self.apart(cl, sts[z], lds[y]) {
                    return none;
                }
            }
        }
        // The pairs by offset: one after another from the lowest, the source's alike, `e` bytes in all.
        let mut lo: i64 = 0x7FFFFFFF;
        for x in 0..offs.len() {
            lo = lo.min(offs[x].0);
        }
        let mut at = lo;
        let mut slo: i64 = 0;
        // Each round takes the pair at `at`: at most one per pair.
        for _ in 0..offs.len() {
            let mut f = NONE;
            for x in 0..offs.len() {
                f = ast::pick(offs[x].0 == at, x as u32, f);
            }
            if f == NONE {
                return none;
            }
            let o = offs[f as usize];
            if at == lo {
                slo = o.1;
            } else if o.1 - slo != at - lo {
                return none;
            }
            at += o.2;
        }
        if at - lo != e as i64 {
            return none;
        }
        m.doff = (lo as i32) as u32;
        m.soff = (slo as i32) as u32;
        return Some(m);
    }

    // Address `a` plus offset `c` of an access of `n` bytes in loop `h` as `base + r * n + off`: `base` from
    // before the loop, `r` header parameter `idx` (its index among the header's) stepping by 1 (`cf_next`).
    // (VNONE, 0, 0) when not.
    const fn run_addr(self: &Self, b: &Body, h: u32, a: Value, c: u32, n: u32, allow_base: Value) (Value, u32, u32) {
        let no = (VNONE, 0u32, 0u32);
        if (a & (VPARAM | VFLAG)) != 0 || a == VNONE || !self.defined_in(a) {
            return no;
        }
        let x = b.insts[a as usize];
        if x.op != O_PTRADD || scale_of(x) != n || self.defined_in(x.a) && x.a != allow_base || !self.header_param(x.b) {
            return no;
        }
        let j = (x.b & ~VPARAM) - b.blocks[h as usize].param_start;
        let nx = self.cf_next[j as usize];
        if (nx & (VPARAM | VFLAG)) != 0 || nx == VNONE {
            return no;
        }
        let s = b.insts[nx as usize];
        let one = s.op == O_ADD && (s.a == x.b && is_const(b, s.b) && raw_const(b, s.b) == 1 || s.b == x.b && is_const(
            b,
            s.a,
        ) && raw_const(b, s.a) == 1);
        if !one {
            return no;
        }
        return (x.a, j, x.c.wrapping_add(c));
    }

    // The `memset` or `memcpy` of fill or copy `m` of a loop whose back edge runs `count` times (the store
    // `count` + `extra` times), from its first index `cf_init`, in the block `final_values` builds.
    fn mem_put(self: &Self, b: &mut Body, ptr: u32, m: MemRun, count: Value) {
        let at = self.cf_at;
        let it = ast::pick(ptr == 8, T_I64, T_I32);
        let ct = b.type_of(count);
        let mut c = count;
        if type_bits(ct, ptr) < type_bits(it, ptr) {
            c = b.push_at(Inst { op: O_ZEXT, ty: it, aux: 0, a: count, b: VNONE, c: VNONE }, at);
        } else if type_bits(ct, ptr) > type_bits(it, ptr) {
            c = b.push_at(Inst { op: O_TRUNC, ty: it, aux: 0, a: count, b: VNONE, c: VNONE }, at);
        }
        let mut len = c;
        if m.extra != 0 {
            let one = b.push_at(iconst_of(it, m.extra), at);
            len = b.push_at(bin(O_ADD, it, c, one), at);
        }
        if m.scale != 1 {
            let s = b.push_at(iconst_of(it, m.scale), at);
            len = b.push_at(bin(O_MUL, it, len, s), at);
        }
        let r0 = self.cf_init[m.idx as usize];
        let d = b.push_at(Inst { op: O_PTRADD, ty: T_PTR, aux: m.scale as u16, a: m.dst, b: r0, c: m.doff }, at);
        if m.copy {
            let s = b.push_at(Inst { op: O_PTRADD, ty: T_PTR, aux: m.scale as u16, a: m.src, b: r0, c: m.soff }, at);
            let _ = b.push_at(Inst { op: O_MEMCPY, ty: T_NONE, aux: 0, a: d, b: s, c: len }, at);
            return;
        }
        let v = if m.byte != VNONE {
            m.byte
        } else {
            b.push_at(iconst_of(T_I8, m.k), at)
        };
        let _ = b.push_at(Inst { op: O_MEMSET, ty: T_NONE, aux: 0, a: d, b: v, c: len }, at);
    }

    // Whether block `eb`'s branch leaves loop `h` (preheader `p`) by a counted test: a comparison of a
    // value the loop does not define (`cf_bound`) with header parameter `q` plus an invariant, `q` stepping
    // by a constant, the loop running while the counter moves towards the bound (or differs from it, by
    // steps of 1). Sets the `cf_*` fields of the test, `cf_init` and `cf_next`.
    fn cf_test(self: &mut Self, b: &Body, ptr: u32, h: u32, p: u32, eb: u32) bool {
        let hb = b.blocks[h as usize];
        let pe = term(b, p).a;
        b.succ_edges(term(b, self.latch), &mut self.edges);
        let mut be = NONE;
        for j in 0..self.edges.len() {
            if b.edge_target(self.edges[j]) == h {
                be = self.edges[j];
            }
        }
        self.cf_h = h;
        self.cf_init.truncate(0);
        self.cf_next.truncate(0);
        for j in 0..hb.param_len as u32 {
            self.cf_init.push(b.edge_arg(pe, j));
            self.cf_next.push(b.edge_arg(be, j));
        }
        let t = term(b, eb);
        if (t.a & (VPARAM | VFLAG)) != 0 || !self.defined_in(t.a) || b.insts[t.a as usize].op != O_ICMP {
            return false;
        }
        let ci = b.insts[t.a as usize];
        let (x, bound, pred) = if self.defined_in(ci.a) && !self.defined_in(ci.b) {
            (ci.a, ci.b, ci.aux)
        } else if self.defined_in(ci.b) && !self.defined_in(ci.a) {
            (ci.b, ci.a, mirror(ci.aux))
        } else {
            return false;
        };
        let stay = if self.inl[b.edge_target(t.b) as usize] {
            pred
        } else {
            opposite(pred)
        };
        self.cf_bits = CB_NONE;
        if stay == C_NE && is_const(b, bound) && raw_const(b, bound) == 0 && self.bit_count(b, ptr, x) {
            return true;
        }
        // The counter: `x` itself or `x` less an invariant.
        let mut q = x;
        if (x & VPARAM) == 0 {
            let xi = b.insts[x as usize];
            q = if xi.op == O_ADD && self.header_param(xi.a) && !self.defined_in(xi.b) || xi.op == O_SUB && self.header_param(
                xi.a,
            ) && !self.defined_in(xi.b) {
                xi.a
            } else if xi.op == O_ADD && self.header_param(xi.b) && !self.defined_in(xi.a) {
                xi.b
            } else {
                VNONE
            };
        }
        if !self.header_param(q) {
            return false;
        }
        let qi = (q & ~VPARAM) - hb.param_start;
        let ty = b.params[(q & ~VPARAM) as usize];
        if !is_int(ty) || ty == T_I128 {
            return false;
        }
        let nv = self.cf_next[qi as usize];
        if (nv & (VPARAM | VFLAG)) != 0 || nv == VNONE {
            return false;
        }
        let si = b.insts[nv as usize];
        let w = type_bits(ty, ptr);
        let mut step: u64 = 0;
        if si.op == O_ADD && si.a == q && is_const(b, si.b) {
            step = raw_const(b, si.b);
        } else if si.op == O_ADD && si.b == q && is_const(b, si.a) {
            step = raw_const(b, si.a);
        } else if si.op == O_SUB && si.a == q && is_const(b, si.b) {
            step = 0u64.wrapping_sub(raw_const(b, si.b));
        } else {
            return false;
        }
        let s = sign_extend(step, w);
        if s == 0 || s == smin(w) {
            return false;
        }
        let up = s > 0;
        let c = if up {
            s
        } else {
            -s
        };
        let signed = stay == C_SLT || stay == C_SLE || stay == C_SGT || stay == C_SGE;
        let ns = stay == C_SLE || stay == C_ULE || stay == C_SGE || stay == C_UGE;
        let ne = stay == C_NE;
        if ne && c != 1 || !ne && up != (stay == C_SLT || stay == C_SLE || stay == C_ULT || stay == C_ULE) || stay == C_EQ {
            return false;
        }
        self.cf_x = x;
        self.cf_q = q;
        self.cf_bound = bound;
        self.cf_c = c as u64;
        self.cf_up = up;
        self.cf_ns = ns;
        self.cf_ne = ne;
        self.cf_signed = signed;
        self.cf_w = w;
        self.cf_guard = false;
        if ne {
            return true;
        }
        // The counter steps past the last value the test lets through without wrapping when the bound is at
        // most `limit` (counting up) or at least it (counting down).
        let ns1: u64 = ast::pick(ns, 1, 0);
        let lim = if up {
            type_max(w, signed).wrapping_sub(c as u64).wrapping_add(1).wrapping_sub(ns1)
        } else {
            type_min(w, signed).wrapping_add(c as u64).wrapping_sub(1).wrapping_add(ns1)
        };
        self.cf_limit = lim & mask_of(w);
        let cond = if up {
            ast::pick(signed, C_SLE, C_ULE)
        } else {
            ast::pick(signed, C_SGE, C_UGE)
        };
        if is_const(b, bound) {
            return le::icmp(cond, ty, ptr, raw_const(b, bound), self.cf_limit);
        }
        // Proved non-wrapping counter step (`ARITH_NSW`/`ARITH_NUW`) never wraps past the bound.
        if signed && (si.aux & ARITH_NSW) != 0 || !signed && (si.aux & ARITH_NUW) != 0 {
            return true;
        }
        // A bound whose bits keep it at most the limit (`n & -4` for a step of 4, say).
        if up && top_of(b, bound, w, 4) <= self.cf_limit && (!signed || self.cf_limit <= type_max(w, true)) {
            return true;
        }
        self.cf_guard = self.cf_limit != (if up {
            type_max(w, signed)
        } else {
            type_min(w, signed)
        } & mask_of(w));
        return true;
    }

    // Whether the loop runs while `x` is not 0, `x` a header parameter `q` (or its next value) that steps by
    // `q & (q - 1)` (it runs popcount(x) more times: CB_POP) or `q >> 1` (bit length: CB_LEN), LLVM's loop
    // idiom recognition of bit counts. Sets the test's `cf_*` fields.
    const fn bit_count(self: &mut Self, b: &Body, ptr: u32, x: Value) bool {
        let hb = b.blocks[self.cf_h as usize];
        let mut q = VNONE;
        for j in 0..hb.param_len as u32 {
            let pj = VPARAM | hb.param_start + j;
            if pj == x || self.cf_next[j as usize] == x {
                q = pj;
            }
        }
        if q == VNONE {
            return false;
        }
        let ty = b.params[(q & ~VPARAM) as usize];
        let nv = self.cf_next[((q & ~VPARAM) - hb.param_start) as usize];
        if !is_int(ty) || ty == T_I128 || (nv & (VPARAM | VFLAG)) != 0 || nv == VNONE || !self.defined_in(nv) {
            return false;
        }
        let s = b.insts[nv as usize];
        let mut kind = CB_NONE;
        if s.op == O_LSHR && s.a == q && is_const(b, s.b) && raw_const(b, s.b) == 1 {
            kind = CB_LEN;
        } else if s.op == O_AND && (s.a == q || s.b == q) {
            let d = ast::pick(s.a == q, s.b, s.a);
            if (d & (VPARAM | VFLAG)) == 0 && d != VNONE && self.defined_in(d) {
                let m = b.insts[d as usize];
                let one = m.op == O_SUB && m.a == q && is_const(b, m.b) && raw_const(b, m.b) == 1;
                let all = mask_of(type_bits(ty, ptr));
                let minus = m.op == O_ADD && (m.a == q && is_const(b, m.b) && (raw_const(b, m.b) & all) == all || m.b == q && is_const(
                    b,
                    m.a,
                ) && (raw_const(b, m.a) & all) == all);
                if one || minus {
                    kind = CB_POP;
                }
            }
        }
        if kind == CB_NONE {
            return false;
        }
        self.cf_bits = kind;
        self.cf_x = x;
        self.cf_q = q;
        self.cf_bound = VNONE;
        self.cf_c = 1;
        self.cf_up = false;
        self.cf_ns = false;
        self.cf_ne = true;
        self.cf_signed = false;
        self.cf_w = type_bits(ty, ptr);
        self.cf_guard = false;
        return true;
    }

    // Whether `v` is a parameter of the loop's header.
    const fn header_param(self: &Self, v: Value) bool {
        return v != VNONE && (v & VPARAM) != 0 && self.powner[(v & ~VPARAM) as usize] == self.cf_h;
    }

    // The facts of the header parameters (`cf_hp`): each one that steps by itself plus a polynomial that
    // does not read it is one degree above that polynomial; rounds until none resolves. The counter's
    // values lie between its start and the bound.
    fn cf_resolve(self: &mut Self, b: &Body, ptr: u32) {
        let np = self.cf_init.len();
        self.cf_hp.truncate(0);
        for _ in 0..np {
            self.cf_hp.push(p_of(PS_UNKNOWN));
        }
        let mut lo = b.insts.len() as u32;
        let mut hi: u32 = 0;
        for j in 0..self.lblocks.len() {
            let bk = b.blocks[self.lblocks[j] as usize];
            lo = lo.min(bk.start);
            hi = hi.max(bk.start + bk.len);
        }
        self.cf_base = lo;
        let n = (hi - lo) as usize;
        // The facts and linear forms are read only where `cf_st` and `cf_lst` are set: they only grow, and
        // `fact` and `lin` read the marks only at the loop's instructions, which `cf_clear` unsets.
        while self.cf_st.len() < n {
            self.cf_st.push(0);
        }
        grow_poly(&mut self.cf_fv, n);
        while self.cf_lst.len() < n {
            self.cf_lst.push(0);
        }
        if self.cf_lco.len() < n {
            self.cf_lco.resize_default(n);
        }
        grow_poly(&mut self.cf_lre, n);
        self.cf_clear(b, true);
        let hs = b.blocks[self.cf_h as usize].param_start;
        // Each round resolves at least one parameter.
        for _ in 0..np + 1 {
            let mut any = false;
            for j in 0..np {
                if self.cf_hp[j].st != PS_UNKNOWN {
                    continue;
                }
                self.cf_clear(b, true);
                let q = VPARAM | hs + j as u32;
                let w = type_bits(b.params[(hs + j as u32) as usize], ptr);
                // `q ^ k`, `k` the same on every iteration: it alternates.
                let k = self.toggle_by(b, q, self.cf_next[j]);
                if k != VNONE {
                    let fk = self.fact(b, ptr, k);
                    if fk.st == PS_UNKNOWN {
                        continue;
                    }
                    any = true;
                    self.cf_hp[j] = if fk.st == PS_YES && fk.deg == 0 {
                        p_tog(w)
                    } else {
                        p_of(PS_NO)
                    };
                    self.cf_clear(b, false);
                    continue;
                }
                let l = self.lin(b, ptr, self.cf_next[j], q);
                if l.rest.st == PS_UNKNOWN {
                    continue;
                }
                any = true;
                let mut f = p_of(PS_NO);
                if l.rest.st == PS_YES && l.coef == 1 && !l.rest.tog {
                    let zero = l.rest.rng && l.rest.lo == 0 && l.rest.hi == 0;
                    let deg = if zero {
                        0
                    } else {
                        l.rest.deg as u32 + 1
                    };
                    if deg <= CF_DEG {
                        f = Poly { st: PS_YES, deg: deg as u8, m: (l.rest.m as u32).min(w) as u8 };
                        if deg == 0 {
                            f.m = w as u8;
                        }
                        if q == self.cf_q && q == self.cf_x {
                            self.counter_range(b, &mut f, w);
                        }
                    }
                }
                self.cf_hp[j] = f;
                self.cf_clear(b, false);
            }
            if !any {
                break;
            }
        }
        self.cf_clear(b, false);
    }

    // The other operand `k` when `v` is `q ^ k` (an instruction of the loop), else VNONE.
    const fn toggle_by(self: &Self, b: &Body, q: Value, v: Value) Value {
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 || !self.defined_in(v) || b.insts[v as usize].op != O_XOR {
            return VNONE;
        }
        let t = b.insts[v as usize];
        return if t.a == q && t.b != q {
            t.b
        } else if t.b == q && t.a != q {
            t.a
        } else {
            VNONE
        };
    }

    // Forget the facts of the loop's instructions (`lin`'s too when `lin` holds).
    const fn cf_clear(self: &mut Self, b: &Body, lin: bool) {
        for j in 0..self.lblocks.len() {
            let bk = b.blocks[self.lblocks[j] as usize];
            for i in bk.start..bk.start + bk.len {
                self.cf_st[(i - self.cf_base) as usize] = 0;
                if lin {
                    self.cf_lst[(i - self.cf_base) as usize] = 0;
                }
            }
        }
    }

    // The interval of the counter's values (`f`, `w` bits) while the loop runs: from its start to the
    // last value the test lets through plus a step, the bounds its type's where they are not constants.
    const fn counter_range(self: &Self, b: &Body, f: &mut Poly, w: u32) {
        let x0 = self.cf_init[((self.cf_q & ~VPARAM) - b.blocks[self.cf_h as usize].param_start) as usize];
        if self.cf_ne || !self.cf_signed && w >= 64 {
            return;
        }
        let c = self.cf_c as i64;
        let ns: i64 = ast::pick(self.cf_ns, 1, 0);
        let (tmin, tmax) = if self.cf_signed {
            (smin(w), smax(w))
        } else {
            (0i64, umax(w))
        };
        let start = if is_const(b, x0) {
            int_value(raw_const(b, x0), w, self.cf_signed)
        } else if self.cf_up {
            tmin
        } else {
            tmax
        };
        let mut far = ast::pick(self.cf_up, tmax, tmin);
        if is_const(b, self.cf_bound) {
            // The counted test keeps the step past the last value from wrapping (`cf_limit`), so the exit
            // value fits; adding the bound last keeps the sum in range at the type's extremes.
            let bv = int_value(raw_const(b, self.cf_bound), w, self.cf_signed);
            let d = c - 1 + ns;
            far = if self.cf_up {
                bv + d
            } else {
                bv - d
            };
        }
        f.rng = true;
        f.lo = if self.cf_up {
            start
        } else {
            far.min(start)
        };
        f.hi = if self.cf_up {
            far.max(start)
        } else {
            start
        };
        f.m = w as u8;
    }

    // What value `v` is as a function of the iteration (`Poly`), for the header parameters' facts at hand.
    fn fact(self: &mut Self, b: &Body, ptr: u32, v: Value) Poly {
        if v == VNONE || !self.defined_in(v) {
            return const_fact(b, ptr, v);
        }
        if (v & VPARAM) != 0 {
            if !self.header_param(v) {
                return p_of(PS_NO);
            }
            return self.cf_hp[((v & ~VPARAM) - b.blocks[self.cf_h as usize].param_start) as usize];
        }
        if (v & VFLAG) != 0 {
            return p_of(PS_NO);
        }
        let ix = (v - self.cf_base) as usize;
        if self.cf_st[ix] != 0 {
            return self.cf_fv[ix];
        }
        let t = b.insts[v as usize];
        if !cf_pure(b, t) {
            return p_of(PS_NO);
        }
        let w = type_bits(t.ty, ptr);
        let f = op_form(t.op);
        let fa = if lv::operand_a(f) {
            self.fact(b, ptr, t.a)
        } else {
            p_inv(w)
        };
        let fb = if lv::operand_b(f) && t.b != VNONE {
            self.fact(b, ptr, t.b)
        } else {
            p_inv(w)
        };
        let fc = if lv::operand_c(f) {
            self.fact(b, ptr, t.c)
        } else {
            p_inv(w)
        };
        let mut r = p_of(PS_NO);
        if fa.tog || fb.tog || fc.tog {
            let st = p_st(p_st(fa.st, fb.st), fc.st);
            r = if st != PS_YES {
                p_of(st)
            } else {
                tog_of(tog_of(fa, fb, w), fc, w)
            };
        } else if t.op == O_SELECT && (fa.st != PS_YES || fa.deg != 0) {
            // A condition the intervals decide picks its side.
            let d = self.decide(b, ptr, t.a);
            r = if d == 1 {
                fb
            } else if d == 0 {
                fc
            } else if fa.st == PS_UNKNOWN {
                p_of(PS_UNKNOWN)
            } else {
                p_of(PS_NO)
            };
        } else {
            let st = p_st(p_st(fa.st, fb.st), fc.st);
            if st != PS_YES {
                r = p_of(st);
            } else if fa.deg == 0 && fb.deg == 0 && fc.deg == 0 {
                r = p_inv(w);
            } else if t.op == O_SELECT {
                // A condition the same on every iteration picks one side for the whole loop.
                r = either(fb, fc, w);
            } else {
                r = op_fact(b, ptr, t, fa, fb, w);
            }
        }
        self.cf_st[ix] = 1;
        self.cf_fv[ix] = r;
        return r;
    }

    // Whether condition `v` (an integer comparison) holds on every iteration (1), on none (0), or neither
    // is known (2), by its operands' intervals.
    fn decide(self: &mut Self, b: &Body, ptr: u32, v: Value) u8 {
        if (v & (VPARAM | VFLAG)) != 0 || b.insts[v as usize].op != O_ICMP {
            return 2;
        }
        let t = b.insts[v as usize];
        let x = self.fact(b, ptr, t.a);
        let y = self.fact(b, ptr, t.b);
        if x.st != PS_YES || y.st != PS_YES || !x.rng || !y.rng {
            return 2;
        }
        let w = type_bits(b.type_of(t.a), ptr);
        let sg = t.aux == C_SLT || t.aux == C_SLE || t.aux == C_SGT || t.aux == C_SGE;
        let in_s = x.lo >= smin(w) && x.hi <= smax(w) && y.lo >= smin(w) && y.hi <= smax(w);
        let in_u = x.lo >= 0 && x.hi <= umax(w) && y.lo >= 0 && y.hi <= umax(w);
        if sg && !in_s || !sg && t.aux != C_EQ && t.aux != C_NE && !in_u || !in_s && !in_u {
            return 2;
        }
        let c = t.aux;
        let lt_all = x.hi < y.lo;
        let ge_all = x.lo >= y.hi;
        let le_all = x.hi <= y.lo;
        let gt_all = x.lo > y.hi;
        let yes = c == C_SLT && lt_all || c == C_ULT && lt_all || c == C_SLE && le_all || c == C_ULE && le_all || c == C_SGT && gt_all || c == C_UGT && gt_all || c == C_SGE && ge_all || c == C_UGE && ge_all || c == C_NE && (lt_all || gt_all) || c == C_EQ && x.lo == x.hi && y.lo == y.hi && x.lo == y.lo;
        let no = (c == C_SLT || c == C_ULT) && ge_all || (c == C_SLE || c == C_ULE) && gt_all || (c == C_SGT || c == C_UGT) && le_all || (c == C_SGE || c == C_UGE) && lt_all || c == C_EQ && (lt_all || gt_all) || c == C_NE && x.lo == x.hi && y.lo == y.hi && x.lo == y.lo;
        return if yes {
            1
        } else if no {
            0
        } else {
            2
        };
    }

    // Value `v` as `coef` times header parameter `q` plus a polynomial `rest` that does not read `q`
    // (`rest.st` PS_NO when it is not one, PS_UNKNOWN when it reads a parameter not resolved yet).
    fn lin(self: &mut Self, b: &Body, ptr: u32, v: Value, q: Value) Lin {
        if v == q {
            return Lin { coef: 1, rest: p_zero(type_bits(b.type_of(v), ptr)) };
        }
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 || !self.defined_in(v) {
            return Lin { coef: 0, rest: self.fact(b, ptr, v) };
        }
        let ix = (v - self.cf_base) as usize;
        if self.cf_lst[ix] != 0 {
            return Lin { coef: self.cf_lco[ix], rest: self.cf_lre[ix] };
        }
        let t = b.insts[v as usize];
        let w = type_bits(t.ty, ptr);
        let mut r = Lin { coef: 0, rest: p_of(PS_NO) };
        if t.op == O_ADD || t.op == O_SUB || t.op == O_MUL {
            let x = self.lin(b, ptr, t.a, q);
            let y = self.lin(b, ptr, t.b, q);
            let mut ok = true;
            let coef = if t.op == O_ADD {
                ck(x.coef.checked_add(y.coef), &mut ok)
            } else if t.op == O_SUB {
                ck(x.coef.checked_sub(y.coef), &mut ok)
            } else if x.coef == 0 && y.coef == 0 {
                0i64
            } else if x.coef == 0 && is_const(b, t.a) {
                ck(sign_extend(raw_const(b, t.a), w).checked_mul(y.coef), &mut ok)
            } else if y.coef == 0 && is_const(b, t.b) {
                ck(sign_extend(raw_const(b, t.b), w).checked_mul(x.coef), &mut ok)
            } else {
                ck(Option::<i64>::None, &mut ok)
            };
            if ok {
                r = Lin { coef: coef, rest: arith_fact(t.op, x.rest, y.rest, w) };
            }
        } else if t.op == O_NEG {
            let x = self.lin(b, ptr, t.a, q);
            if let Some(c) = 0i64.checked_sub(x.coef) {
                r = Lin { coef: c, rest: arith_fact(O_SUB, p_zero(w), x.rest, w) };
            }
        } else if t.op == O_SHL && shift_amount(b, t.b) < 62 && shift_amount(b, t.b) < w as u64 {
            let x = self.lin(b, ptr, t.a, q);
            let m = 1i64 << shift_amount(b, t.b) as i64;
            if let Some(c) = x.coef.checked_mul(m) {
                r = Lin { coef: c, rest: arith_fact(O_MUL, x.rest, p_const(w, m), w) };
            }
        } else if t.op == O_SEXT || t.op == O_ZEXT || t.op == O_TRUNC {
            // An extension keeps the parameter's term modulo the bits it extends, a truncation modulo its
            // own: the rest's bits bound both.
            let x = self.lin(b, ptr, t.a, q);
            if x.coef == 0 {
                r = Lin { coef: 0, rest: self.fact(b, ptr, v) };
            } else if x.rest.st != PS_YES {
                r = x;
            } else {
                let fw = type_bits(b.type_of(t.a), ptr);
                r = Lin {
                    coef: x.coef,
                    rest: Poly {
                        st: PS_YES,
                        deg: x.rest.deg,
                        m: (x.rest.m as u32).min(fw).min(w) as u8,
                        tog: x.rest.tog,
                    },
                };
            }
        } else if t.op == O_SELECT && self.fact(b, ptr, t.a).st == PS_YES && self.fact(b, ptr, t.a).deg == 0 {
            // Sides of one term on a condition the same on every iteration.
            let x = self.lin(b, ptr, t.b, q);
            let y = self.lin(b, ptr, t.c, q);
            if x.coef == y.coef {
                r = Lin { coef: x.coef, rest: either(x.rest, y.rest, w) };
            }
        } else if t.op == O_PTRADD {
            let x = self.lin(b, ptr, t.a, q);
            let y = if t.b == VNONE {
                Lin { coef: 0, rest: p_zero(w) }
            } else {
                self.lin(b, ptr, t.b, q)
            };
            if y.coef == 0 {
                r = Lin { coef: x.coef, rest: arith_fact(O_ADD, x.rest, scaled(y.rest, w), w) };
            }
        } else {
            r = Lin { coef: 0, rest: self.fact(b, ptr, v) };
        }
        self.cf_lst[ix] = 1;
        self.cf_lco[ix] = r.coef;
        self.cf_lre[ix] = r.rest;
        return r;
    }

    // Add value `v`'s instructions to the order (`cf_order`, `cf_idx`) after those it reads, and the
    // header parameters it reads to `cf_need` with their back edge values; false when it reads another
    // block's parameter of the loop or an instruction with an effect.
    fn cf_visit(self: &mut Self, b: &Body, v: Value) bool {
        if v == VNONE || !self.defined_in(v) {
            return true;
        }
        if (v & VPARAM) != 0 {
            if !self.header_param(v) {
                return false;
            }
            let j = ((v & ~VPARAM) - b.blocks[self.cf_h as usize].param_start) as usize;
            if self.cf_need[j] {
                return true;
            }
            self.cf_need[j] = true;
            return self.cf_visit(b, self.cf_next[j]);
        }
        if self.cf_idx[v as usize] != NONE {
            return true;
        }
        self.cf_idx[v as usize] = NONE - 1;
        let t = b.insts[v as usize];
        if !cf_pure(b, t) {
            return false;
        }
        let f = op_form(t.op);
        if lv::operand_a(f) && !self.cf_visit(b, t.a) || lv::operand_b(f) && !self.cf_visit(b, t.b) || lv::operand_c(f) && !self.cf_visit(
            b,
            t.c,
        ) {
            return false;
        }
        self.cf_idx[v as usize] = self.cf_order.len() as u32;
        self.cf_order.push(v);
        return true;
    }

    // Value `v` at iteration `k` in the block that computes the values.
    const fn cf_of(self: &Self, b: &Body, v: Value, k: u32) Value {
        if v == VNONE || !self.defined_in(v) {
            return v;
        }
        if (v & VPARAM) != 0 {
            let j = (v & ~VPARAM) - b.blocks[self.cf_h as usize].param_start;
            return self.cf_pv[(k * self.cf_init.len() as u32 + j) as usize];
        }
        return self.cf_val[(k * self.cf_order.len() as u32 + self.cf_idx[v as usize]) as usize];
    }

    // The trip count, in the counter's type: the iterations whose test keeps the loop running, the
    // tested value starting at `x0` and stepping by `cf_c` towards the bound.
    fn cf_count(self: &Self, b: &mut Body, x0: Value) Value {
        let at = self.cf_at;
        let ty = b.type_of(x0);
        if self.cf_bits == CB_POP {
            return b.push_at(Inst { op: O_POPCNT, ty: ty, aux: 0, a: x0, b: VNONE, c: VNONE }, at);
        }
        if self.cf_bits == CB_LEN {
            let z = b.push_at(Inst { op: O_CLZ, ty: ty, aux: 0, a: x0, b: VNONE, c: VNONE }, at);
            return b.push_at(bin(O_SUB, ty, b.push_at(iconst_of(ty, self.cf_w), at), z), at);
        }
        let bound = self.cf_bound;
        if self.cf_ne {
            return if self.cf_up {
                b.push_at(bin(O_SUB, ty, bound, x0), at)
            } else {
                b.push_at(bin(O_SUB, ty, x0, bound), at)
            };
        }
        let mut far = bound;
        if self.cf_ns {
            let one = b.push_at(iconst_of(ty, 1), at);
            far = b.push_at(bin(ast::pick(self.cf_up, O_ADD, O_SUB), ty, bound, one), at);
        }
        // A start past the bound runs no iteration; at the bound the difference is 0.
        let past = if self.cf_up {
            ast::pick(self.cf_signed, ast::pick(self.cf_c == 1, C_SGT, C_SGE), ast::pick(self.cf_c == 1, C_UGT, C_UGE))
        } else {
            ast::pick(self.cf_signed, ast::pick(self.cf_c == 1, C_SLT, C_SLE), ast::pick(self.cf_c == 1, C_ULT, C_ULE))
        };
        let cond = b.push_at(Inst { op: O_ICMP, ty: T_I8, aux: past, a: x0, b: far, c: VNONE }, at);
        let mut diff = if self.cf_up {
            b.push_at(bin(O_SUB, ty, far, x0), at)
        } else {
            b.push_at(bin(O_SUB, ty, x0, far), at)
        };
        if self.cf_c != 1 {
            let one = b.push_at(iconst_of(ty, 1), at);
            let c = b.push_at(iconst_of(ty, self.cf_c), at);
            let less = b.push_at(bin(O_SUB, ty, diff, one), at);
            let q = b.push_at(bin(O_UDIV, ty, less, c), at);
            diff = b.push_at(bin(O_ADD, ty, q, one), at);
        }
        if !self.cf_ns && self.cf_up && assumed_trip_bounds(b, 0, x0, bound, self.cf_signed, self.cf_w).0 >= 1 {
            return diff;
        }
        let zero = b.push_at(iconst_of(ty, 0), at);
        return b.push_at(Inst { op: O_SELECT, ty: ty, aux: 0, a: cond, b: zero, c: diff }, at);
    }

    // Value `v` after `count` iterations: its values at iterations 0 to its degree give the coefficients of
    // its polynomial in the binomial basis (their differences), and the value is the sum of each
    // coefficient times the binomial of `count` (a pointer: its first value plus that sum of byte
    // differences).
    fn cf_value(self: &mut Self, b: &mut Body, ptr: u32, v: Value, count: Value) Value {
        let at = self.cf_at;
        let f = self.fact(b, ptr, v);
        let d = f.deg as u32;
        let s0 = self.cf_of(b, v, 0);
        if d == 0 {
            return s0;
        }
        if f.tog {
            let s1 = self.cf_of(b, v, 1);
            let ct = b.type_of(count);
            let odd = b.push_at(bin(O_AND, ct, count, b.push_at(iconst_of(ct, 1), at)), at);
            let c = b.push_at(
                Inst { op: O_ICMP, ty: T_I8, aux: C_NE, a: odd, b: b.push_at(iconst_of(ct, 0), at), c: VNONE },
                at,
            );
            return b.push_at(Inst { op: O_SELECT, ty: b.type_of(v), aux: 0, a: c, b: s1, c: s0 }, at);
        }
        let vt = b.type_of(v);
        let ty = if vt == T_PTR {
            ast::pick(ptr == 8, T_I64, T_I32)
        } else {
            vt
        };
        let w = type_bits(ty, ptr);
        let mut s = Vector::<Value>::new();
        for k in 0..d + 1 {
            let x = self.cf_of(b, v, k);
            s.push(
                if vt == T_PTR {
                    b.push_at(Inst { op: O_PTRTOINT, ty: ty, aux: 0, a: x, b: VNONE, c: VNONE }, at)
                } else {
                    x
                },
            );
        }
        // The differences: after round r, s[r] is the coefficient of binomial (count, r).
        for r in 1..d + 1 {
            let mut k = d;
            while k >= r {
                s[k as usize] = b.push_at(bin(O_SUB, ty, s[k as usize], s[k as usize - 1]), at);
                k -= 1;
            }
        }
        let cw = type_bits(b.type_of(count), ptr);
        let mut total = if vt == T_PTR {
            b.push_at(iconst_of(ty, 0), at)
        } else {
            s[0]
        };
        // The binomials in a type of the value's or the count's bits and the shifts their factorials
        // take out, at most 128.
        let shift = factorial_twos(d);
        let wide = ast::pick(w.max(cw) + shift <= 64, T_I64, T_I128);
        let kw = if d >= 2 {
            cf_conv(b, count, cw, wide, ptr, at)
        } else {
            VNONE
        };
        let mut prod = kw;
        for j in 1..d + 1 {
            let mut bj = cf_conv(b, count, cw, ty, ptr, at);
            if j >= 2 {
                let less = b.push_at(bin(O_SUB, wide, kw, cf_wide_const(b, wide, j - 1, at)), at);
                prod = b.push_at(bin(O_MUL, wide, prod, less), at);
                let sh = b.push_at(
                    Inst {
                        op: O_LSHR,
                        ty: wide,
                        aux: SH_EXACT,
                        a: prod,
                        b: cf_wide_const(b, wide, factorial_twos(j), at),
                        c: VNONE,
                    },
                    at,
                );
                bj = cf_conv(b, sh, type_bits(wide, ptr), ty, ptr, at);
                let odd = factorial_odd(j);
                if odd != 1 {
                    let inv = b.push_at(iconst_of(ty, inverse_of(odd)), at);
                    bj = b.push_at(bin(O_MUL, ty, bj, inv), at);
                }
            }
            let term = b.push_at(bin(O_MUL, ty, s[j as usize], bj), at);
            total = b.push_at(bin(O_ADD, ty, total, term), at);
        }
        if vt == T_PTR {
            return b.push_at(Inst { op: O_PTRADD, ty: T_PTR, aux: 1, a: s0, b: total, c: 0 }, at);
        }
        return total;
    }

    // ---- Vectorization ----

    // Whether header parameter `pv` (of type `ty`) of loop body `u`, whose back edge passes it body value `a`,
    // is a first-order recurrence the vectors carry (`vfop`): lanes of its type, `a` of that type and made
    // before every read of `pv`, which no instruction reads but through its operands (no call, no `vop`)
    // and no edge passes on.
    const fn first_order(self: &mut Self, b: &Body, ptr: u32, u: u32, pv: Value, a: u32, ty: u8) bool {
        if !(is_int(ty) && ty != T_I128 && ty != T_PTR || is_float(ty)) || !self.lane_size(ty, ptr) || b.insts[a as usize].ty != ty {
            return false;
        }
        let ub = b.blocks[u as usize];
        for i in ub.start..ub.start + ub.len - 1 {
            let t = b.insts[i as usize];
            let f = op_form(t.op);
            let reads = lv::operand_a(f) && t.a == pv || lv::operand_b(f) && t.b == pv || lv::operand_c(f) && t.c == pv;
            if reads && (i <= a || t.op == O_CALL || t.op == O_CALLIND || t.op == O_VOP) {
                return false;
            }
        }
        let tu = term(b, u);
        for q in 0..b.edge_nargs(tu.a) {
            if b.edge_arg(tu.a, q) == pv {
                return false;
            }
        }
        return true;
    }

    // Before copy `c` (of `nv`) of an instruction of body `ub`: each recurrence's lanes for the copy
    // (`vfov`) once the copy's vector of its value and the one before are made, the first copy's from the
    // vector loop's parameter (from `fp`, one per recurrence): the vectors in a row from the before one's
    // last lane (a `shuffle` of indexes `lanes - 1`, `lanes`, ..).
    fn vslides(self: &mut Self, b: &mut Body, ub: Block, nv: u32, c: u32, fp: Value, l: u32) {
        for r in 0..self.vfop.len() as u32 {
            let at = (r * nv + c) as usize;
            let x = self.vfox[r as usize] - ub.start;
            let cur = self.vmap[(c * ub.len + x) as usize];
            if self.vfov[at] != VNONE || cur == VNONE {
                continue;
            }
            let prev = if c == 0 {
                fp + r
            } else {
                self.vmap[((c - 1) * ub.len + x) as usize]
            };
            if prev == VNONE {
                continue;
            }
            let ty = b.type_of(cur);
            let n = lanes(ty);
            let ix = b.pool.len() as u32;
            b.pool.push(n);
            for k in 0..n {
                b.pool.push(n - 1 + k);
            }
            let vs = [prev, cur];
            let ops = b.pool_list(vs[0..2]);
            let code = (core::OP_SIMD + core::SIMD_SHUFFLE as u32) as u16;
            self.vfov[at] = self.vi(b, Inst { op: O_VOP, ty: ty, aux: code, a: ops, b: 2, c: ix }, l);
        }
    }

    // Drop the refusal of the loop whose header is at `l` (`report`), which a later round vectorized.
    const fn unreject(self: &mut Self, l: Loc) {
        let k = self.refusal(l);
        if k != NONE {
            let _ = self.rejected.remove(k as usize);
            let _ = self.rkept.remove(k as usize);
        }
    }

    // Keep the refusal of loop `h` (`rkept`), which a transform copies.
    const fn keep_refusal(self: &mut Self, b: &Body, h: u32) {
        let k = self.refusal(b.lines[b.locs[b.blocks[h as usize].start as usize] as usize]);
        if k != NONE {
            self.rkept[k as usize] = true;
        }
    }

    /// Forget the refusals (`report`): a body's loop rounds start.
    pub(package) fn reset_refusals(self: &mut Self) {
        self.rejected.truncate(0);
        self.rkept.truncate(0);
        self.vectorized.truncate(0);
        self.bce_versioned.truncate(0);
    }

    // The index of the refusal of the loop whose header is at `l` in `rejected`, NONE when none.
    const fn refusal(self: &Self, l: Loc) u32 {
        for k in 0..self.rejected.len() {
            let r = self.rejected[k].0;
            if r.file == l.file && r.line == l.line && r.col == l.col {
                return k as u32;
            }
        }
        return NONE;
    }

    // The plan fails for reason `why` (`report`), about an instruction of opcode `op` (0: none).
    const fn no(self: &mut Self, why: str<'static>, op: u8) bool {
        self.why = why;
        self.why_op = op;
        return false;
    }

    // Whether loop `h` (preheader `p`, latch `u`, its blocks `lblocks`) vectorizes (the module comment), with
    // `one` as scalar copies: sets the plan (`vk` ..`vone`). A plan with idioms or widening sums that does
    // not hold is tried again without them.
    fn vplan(self: &mut Self, b: &Body, ptr: u32, fmath: u8, h: u32, p: u32, u: u32, cl: Classes, one: bool) bool {
        self.vnoid = false;
        self.vtried = false;
        let ok = self.vplan_with(b, ptr, fmath, h, p, u, cl, one);
        if ok || !self.vtried {
            return ok;
        }
        self.vnoid = true;
        return self.vplan_with(b, ptr, fmath, h, p, u, cl, one);
    }

    fn vplan_with(self: &mut Self, b: &Body, ptr: u32, fmath: u8, h: u32, p: u32, u: u32, cl: Classes, one: bool) bool {
        self.vone = one;
        self.vbytes = self.vmax;
        self.vgroups = false;
        self.vind.truncate(0);
        self.vctr = false;
        self.vstep = VNONE;
        self.vptr = ptr;
        self.vpre = p;
        if !self.counted(b, h, u) {
            if self.lblocks.len() != 2 || u == h {
                return self.no("its body is not one block", 0);
            }
            return false;
        }
        let hb = b.blocks[h as usize];
        let ub = b.blocks[u as usize];
        let q = self.viv;
        let qt = b.params[(q & ~VPARAM) as usize];
        // A narrower counter indexes through its extensions alone (`VK_XIV`).
        let narrow = type_bytes(qt, ptr) != ptr && !one;
        if self.vsigned && !self.vrev {
            let init = b.edge_arg(term(b, p).a, (q & ~VPARAM) - hb.param_start);
            let bits = type_bits(qt, ptr);
            if top_of(b, init, bits, 4) > type_max(bits, true) && !assumed_ge_zero(b, p, init) {
                return self.no("its signed counter may start below 0", 0);
            }
        }
        let tu = term(b, u);
        // The body's instructions: the step, the reductions, then the rest in order.
        fill(&mut self.vk, ub.len as usize, 0);
        self.vred.truncate(0);
        self.vrup.truncate(0);
        self.vrel.truncate(0);
        self.vord.truncate(0);
        self.vzr.truncate(0);
        self.vfr.truncate(0);
        self.vcw.truncate(0);
        self.vbo.truncate(0);
        self.vivp.truncate(0);
        self.vfop.truncate(0);
        self.vfox.truncate(0);
        self.vivk.truncate(0);
        self.vivs.truncate(0);
        self.vivn.truncate(0);
        self.vwa.truncate(0);
        self.vrn.truncate(0);
        self.vwn.truncate(0);
        self.vdr.truncate(0);
        self.vam.truncate(0);
        self.vak.truncate(0);
        self.vapr.truncate(0);
        self.vapl.truncate(0);
        self.vares.truncate(0);
        self.vlmp.truncate(0);
        self.vlma.truncate(0);
        self.vlminv.truncate(0);
        self.vlm_cur.truncate(0);
        self.vqk = 1;
        self.vsz = 0;
        self.vmin = 0;
        fill(&mut self.vid, ub.len as usize, 0);
        fill(&mut self.vida, ub.len as usize, VNONE);
        fill(&mut self.vidb, ub.len as usize, VNONE);
        fill(&mut self.vidk, ub.len as usize, 0);
        self.mark_loop_assumes(b, u);
        if !one && !self.vnoid {
            self.idioms(b, h, u);
        }
        for k in 0..hb.param_len as u32 {
            let pv = VPARAM | hb.param_start + k;
            let a = b.edge_arg(ast::pick(self.vexit, self.vback, tu.a), k);
            if !self.in_body(b, u, a) {
                return self.no("a value it carries does not come from its body", 0);
            }
            let at = b.insts[a as usize];
            if pv == q {
                // By 1, or forward by a small constant 1..=16 (including dead-flag `O_ADDO`).
                let add_ok = at.op == O_ADD || at.op == O_ADDO && !self.flag_used(b, u, a);
                let kq = if add_ok && at.a == q && is_const(b, at.b) {
                    raw_const(b, at.b)
                } else if add_ok && at.b == q && is_const(b, at.a) {
                    raw_const(b, at.a)
                } else {
                    0u64
                };
                if !self.vrev && (kq == 0 || kq > 16 || kq > 1 && (one || self.vexit)) {
                    return self.no("its counter does not step by 1", at.op);
                }
                self.vqk = ast::pick(self.vrev, 1u32, kq as u32);
                self.vk[(a - ub.start) as usize] = VK_STEP;
                continue;
            }
            let ty = b.params[(hb.param_start + k) as usize];
            // A value stepping by a constant or a value from before the loop: its lanes from the counter's
            // iterations (`ind_at`).
            let kv = if at.op == O_ADD && at.a == pv {
                at.b
            } else if at.op == O_ADD && at.b == pv || at.op == O_SUB && at.a == pv {
                ast::pick(at.op == O_ADD, at.a, at.b)
            } else {
                VNONE
            };
            if !one && !self.vrev && kv != VNONE && (is_const(b, kv) || !self.defined_in(kv) && b.type_of(kv) == ty) && is_int(
                ty,
            ) && ty != T_I128 && ty != T_PTR && at.ty == ty && self.lane_size(ty, ptr) {
                let c = is_const(b, kv);
                let kc = if c {
                    raw_const(b, kv)
                } else {
                    0u64
                };
                self.vivp.push(pv);
                self.vivk.push(ast::pick(at.op == O_SUB, 0u64.wrapping_sub(kc), kc));
                self.vivs.push(ast::pick(c, VNONE, kv));
                self.vivn.push(at.op == O_SUB);
                continue;
            }
            if at.op == O_SELECT && !one && (self.vam.contains(&pv) || self.vak.contains(&pv) || self.arg_pair(
                b,
                ptr,
                p,
                u,
                hb,
                tu.a,
                pv,
                a,
            )) {
                // An extreme or its first index: lanes the condition picks, the pair's lanes combined at the
                // exit (`arg_exit`); the value's like a min or max (`vbeat`).
                let mut rel: u16 = 0;
                for x in 0..self.vam.len() {
                    rel = ast::pick(self.vam[x] == pv, self.vapr[x], rel);
                }
                self.vctr = self.vctr || rel == 0;
                self.vk[(a - ub.start) as usize] = VK_RED;
                self.vk[(at.a - ub.start) as usize] = VK_RCMP;
                self.vred.push(pv);
                self.vrup.push(a);
                self.vrel.push(rel);
                self.vord.push(false);
                self.vzr.push(false);
                self.vfr.push(0);
                self.vcw.push(VNONE);
                self.vbo.push(0);
                self.vwa.push(0);
                self.vrn.push(VNONE);
                self.vwn.push(0);
                self.vdr.push(0);
                continue;
            }
            // A sum that a select steps by 1 on a flag: a count in the lanes of the flag's mask (`cond_count`).
            let cn = if at.op == O_SELECT && !one {
                self.cond_count(b, u, pv, a)
            } else {
                0u32
            };
            if cn != 0 {
                self.vk[(a - ub.start) as usize] = VK_RED;
                self.vk[(ast::pick(at.b == pv, at.c, at.b) - ub.start) as usize] = VK_RCMP;
                self.vred.push(pv);
                self.vrup.push(a);
                self.vrel.push(0);
                self.vord.push(false);
                self.vzr.push(false);
                self.vfr.push(0);
                self.vcw.push(ast::pick(at.b == pv, at.c, at.b));
                self.vbo.push(0);
                self.vwa.push(cn);
                self.vrn.push(at.a);
                self.vwn.push(cn);
                self.vdr.push(0);
                continue;
            }
            // std's `f32::maximum` or `minimum` (`ieee_red`), a minimumNumber or maximumNumber of its own
            // (`num_red`).
            let fi = if at.op == O_SELECT && !one {
                let f = self.ieee_red(b, ptr, u, pv, a);
                if f != 0 {
                    f
                } else {
                    self.num_red(b, ptr, u, pv, a)
                }
            } else {
                0u8
            };
            if at.op == O_SELECT && !one && fi == 0 {
                let rel = self.minmax(b, ptr, fmath, u, pv, a);
                // A float one with signed zeros: its lanes' extremes, run again in order on a zero (`vzr`;
                // ordered when the loop stores).
                let rz = if rel == NONE16 && is_float(ty) {
                    self.minmax(b, ptr, fmath | FM_NSZ, u, pv, a)
                } else {
                    NONE16
                };
                // An update the select takes or skips: the update of the lanes the condition picks.
                let w = if rel == NONE16 && rz == NONE16 {
                    self.cond_red(b, ptr, fmath, u, pv, a)
                } else {
                    VNONE
                };
                // A flag that a comparison's flag sets or clears for good: the lanes' masks or'ed or and'ed.
                let bo = if rel == NONE16 && rz == NONE16 && w == VNONE {
                    self.bool_red(b, ptr, p, u, k, pv, a)
                } else {
                    0u8
                };
                if bo != 0 {
                    self.vk[(a - ub.start) as usize] = VK_RED;
                    self.vred.push(pv);
                    self.vrup.push(a);
                    self.vrel.push(0);
                    self.vord.push(false);
                    self.vzr.push(false);
                    self.vfr.push(0);
                    self.vcw.push(VNONE);
                    self.vbo.push(bo);
                    self.vwa.push(0);
                    self.vrn.push(VNONE);
                    self.vwn.push(0);
                    self.vdr.push(0);
                    continue;
                }
                if rel == NONE16 && rz == NONE16 && w == VNONE {
                    if self.last_match(b, ptr, u, pv, a) {
                        self.vk[(a - ub.start) as usize] = VK_LM;
                        self.vctr = true;
                        continue;
                    }
                    return self.no("a value it carries is no reduction it widens", at.op);
                }
                self.vk[(a - ub.start) as usize] = VK_RED;
                self.vk[(ast::pick(w == VNONE, at.a, w) - ub.start) as usize] = VK_RCMP;
                self.vred.push(pv);
                self.vrup.push(a);
                self.vrel.push(ast::pick(w != VNONE, 0u16, ast::pick(rel == NONE16, rz, rel)));
                self.vord.push(false);
                let r0 = b.edge_arg(term(b, p).a, k);
                let roth = ast::pick(at.b == pv, at.c, at.b);
                let no_neg0 = rel == NONE16 && w == VNONE && (assumed_float_flags(b, p, u, r0) & AF_NO_NEG0) != 0 && (assumed_float_flags(
                    b,
                    p,
                    u,
                    roth,
                ) & AF_NO_NEG0) != 0;
                self.vzr.push(rel == NONE16 && w == VNONE && !no_neg0);
                self.vfr.push(0);
                self.vcw.push(w);
                self.vbo.push(0);
                self.vwa.push(0);
                self.vrn.push(VNONE);
                self.vwn.push(0);
                self.vdr.push(0);
                continue;
            }
            let fr = if fi != 0 {
                fi
            } else {
                self.call_red(b, ptr, u, pv, a)
            };
            if fr != 0 && !one {
                self.vk[(a - ub.start) as usize] = VK_RED;
                self.vred.push(pv);
                self.vrup.push(a);
                self.vrel.push(0);
                self.vord.push(false);
                self.vzr.push(false);
                self.vfr.push(fr);
                self.vcw.push(VNONE);
                self.vbo.push(0);
                self.vwa.push(0);
                self.vrn.push(VNONE);
                self.vwn.push(0);
                self.vdr.push(0);
                continue;
            }
            // An integer product of lanes below 8 bytes (a vector multiply), an integer difference from the
            // accumulator (its lanes' sums of what it takes away, added, `red_op`), a float sum or product, an
            // ordered float difference from the accumulator.
            let int_op = at.op == O_ADD || at.op == O_SUB && at.a == pv || at.op == O_AND || at.op == O_OR || at.op == O_XOR || at.op == O_MUL && (one || type_bytes(
                ty,
                ptr,
            ) < 8);
            let assoc = (fmath & FM_ASSOC) != 0;
            let f_op = at.op == O_FADD || at.op == O_FMUL || at.op == O_FSUB && at.a == pv && !assoc;
            let ok_op = is_int(ty) && ty != T_I128 && int_op || is_float(ty) && f_op;
            // A sum of a narrower value zero-extended: its lanes summed into wider accumulators; a sum or
            // difference of a flag: a count in its mask's lanes (`widening`).
            let (wa, wn, wb) = if ok_op && (at.op == O_ADD || at.op == O_SUB) && is_int(ty) && !one {
                self.widening(b, u, at, pv, ty)
            } else {
                (0u32, VNONE, 0u32)
            };
            // An early exit's arguments: the vector loop hands an iteration a lane leaves in to the loop
            // (`vexit_test`), which takes that exit itself.
            if !ok_op || at.ty != ty || !(at.a == pv) == !(at.b == pv) || self.reads(b, u, pv) - self.exit_reads(
                b,
                u,
                pv,
            ) != 1 || self.reads(b, u, a) - self.exit_reads(b, u, a) != 1 || wa == 0 && !self.lane_size(ty, ptr) {
                // The value of the iteration before: its lanes from the vectors of `a` (`vfov`).
                if !one && !self.vrev && !self.vexit && self.first_order(b, ptr, u, pv, a, ty) {
                    self.vfop.push(pv);
                    self.vfox.push(a);
                    continue;
                }
                return self.no("a value it carries is no reduction it widens", at.op);
            }
            self.vk[(a - ub.start) as usize] = VK_RED;
            self.vred.push(pv);
            self.vrup.push(a);
            self.vrel.push(0);
            self.vord.push(is_float(ty) && !assoc);
            self.vzr.push(false);
            self.vfr.push(0);
            self.vcw.push(VNONE);
            self.vbo.push(0);
            self.vwa.push(wa);
            self.vrn.push(wn);
            self.vwn.push(wb);
            self.vdr.push(ast::pick(wa != 0, self.vdot_at, 0u32));
        }
        // The rest: addresses, loads, arithmetic, stores.
        self.vacc.truncate(0);
        self.vgat.truncate(0);
        self.vblk.truncate(0);
        self.vblkt = int_type(ptr);
        self.vstrided = false;
        for i in ub.start..ub.start + ub.len - 1 {
            let x = (i - ub.start) as usize;
            let t = b.insts[i as usize];
            if self.vk[x] == VK_STEP {
                // Read as a value too (`i -= 1; c[i] = i`): its lanes the counter's stepped (`vstepv`).
                if self.reads(b, u, i) != 1 {
                    if one || t.op != O_ADD && t.op != O_SUB || !is_const(b, t.b) || self.vqk != 1 {
                        return self.no("its counter's next value has another use", 0);
                    }
                    self.vstep = i;
                }
                continue;
            }
            if self.vk[x] == VK_RCMP || self.vk[x] == VK_IDI || self.vk[x] == VK_TLANE || self.vk[x] == VK_ASSUME {
                continue;
            }
            if self.vk[x] == VK_LM {
                let mut m: usize = 0;
                while self.vlma[m] != i {
                    m += 1;
                }
                let xv = ast::pick(self.vlminv[m], t.c, t.b);
                let kx = self.kind(b, u, xv);
                if self.kind(b, u, t.a) != VK_MASK || !(xv == q || kx == VK_LANE || kx == VK_INV || !self.defined_in(xv)) {
                    return self.no("a reduction takes no lane value", t.op);
                }
                continue;
            }
            if self.vk[x] == VK_RED && self.vak.contains(&self.vred[self.red_of(i) as usize]) {
                // An index: the counter's lanes (`vctr`).
                continue;
            }
            if self.vk[x] == VK_RED {
                let wn = self.vrn[self.red_of(i) as usize];
                let cw = self.vcw[self.red_of(i) as usize];
                if cw != VNONE && self.kind(b, u, t.a) != VK_MASK {
                    return self.no("a reduction takes no lane value", t.op);
                }
                if self.vbo[self.red_of(i) as usize] != 0 {
                    if self.kind(b, u, self.bool_other(b, i)) != VK_MASK {
                        return self.no("a reduction takes no lane value", t.op);
                    }
                    continue;
                }
                let o = if wn != VNONE {
                    wn
                } else if cw != VNONE {
                    self.cond_other(b, i)
                } else if self.vfr[self.red_of(i) as usize] != 0 {
                    self.call_other(b, i)
                } else if t.op == O_SELECT && self.vred.contains(&t.b) {
                    t.c
                } else if t.op == O_SELECT {
                    t.b
                } else if self.vred.contains(&t.a) {
                    t.b
                } else {
                    t.a
                };
                // A dot product's second narrow operand: a lane value, invariant, or a constant (`vidk`).
                let dx = self.vdr[self.red_of(i) as usize];
                if dx != 0 {
                    let o2 = self.vidb[dx as usize - 1];
                    if o2 != VNONE && self.kind(b, u, o2) != VK_LANE && self.kind(b, u, o2) != VK_INV && self.defined_in(
                        o2,
                    ) {
                        return self.no("a reduction takes no lane value", t.op);
                    }
                }
                // A count takes its flags' masks (no comparison of another reduction, `VK_RCMP`): each step
                // takes a link of its chain.
                let cnt = self.count_red(self.red_of(i));
                let ko = self.kind(b, u, o);
                let mut lane = cnt || ko == VK_LANE || ko == VK_INV || (one || cw != VNONE) && !self.defined_in(o);
                let mut v = ast::pick(cnt, o, VNONE);
                for _ in 0..FLAG_DEPTH {
                    if v != VNONE {
                        let (f, next, _, _, _) = count_link(b, v);
                        lane = lane && self.kind(b, u, f) == VK_MASK;
                        v = next;
                    }
                }
                if !lane {
                    return self.no("a reduction takes no lane value", t.op);
                }
                continue;
            }
            let k = if self.vid[x] != 0 {
                self.idiom_class(b, ptr, u, x as u32)
            } else if !one && t.op == O_TRUNC && (t.a == q || t.a == self.vstep && t.a != VNONE) && is_int(t.ty) && self.lane_size(
                t.ty,
                ptr,
            ) {
                // The counter or its next value truncated: the lanes count on from it (`vector_ind`).
                self.vind.push(i);
                VK_LANE
            } else if self.mod_index(b, ptr, u, i, t) {
                VK_MIDX
            } else {
                self.vclass(b, ptr, u, i, t)
            };
            if k == 0 {
                return self.no("an instruction it does not widen", t.op);
            }
            self.vk[x] = k;
            if (t.op == O_LOAD || t.op == O_STORE) && k != VK_INV && k != VK_INVP {
                if self.kind(b, u, t.a) == VK_GADDR {
                    self.vgat.push(i);
                } else {
                    self.vacc.push(i);
                }
            }
        }
        // The counter only steps and indexes, but in scalar copies.
        for i in ub.start..ub.start + ub.len {
            let x = (i - ub.start) as usize;
            if i < ub.start + ub.len - 1 && (self.vk[x] == VK_ADDR || self.vk[x] == VK_RADDR || self.vk[x] == VK_RIDX || self.vk[x] == VK_STEP || self.vk[x] == VK_XIV || self.vk[x] == VK_MIDX || self.vk[x] == VK_MADDR || self.vk[x] == VK_ASSUME || self.vind.contains(
                &i,
            )) {
                if narrow && self.vind.contains(&i) {
                    return self.no("its counter is narrower than a pointer", O_TRUNC);
                }
                continue;
            }
            if self.vexit && i == ub.start + ub.len - 1 {
                // The exit edge enters the code after the loop, which the loop runs.
                if tu.a == q {
                    return self.no("its counter is a value besides an index", O_BR);
                }
                continue;
            }
            // A lane operation reads the counter's lanes (`ctr_kind`).
            let ti = b.insts[i as usize];
            if self.vctr && (self.vk[x] == VK_LANE || self.vk[x] == VK_MASK) && (ti.a == q || ti.b == q) {
                continue;
            }
            // An index takes the counter's lanes (`arg_pair`, `last_match`).
            if self.vk[x] == VK_RED && (ti.b == q || ti.c == q) && self.vak.contains(
                &self.vred[self.red_of(i) as usize],
            ) {
                continue;
            }
            if self.vk[x] == VK_LM && (ti.b == q || ti.c == q) {
                continue;
            }
            self.outside_uses(b, b.insts[i as usize]);
            // Scalar copies read their own counter (`vqc`), but not in an address they gather through.
            if self.uses.contains(&q) && (!one || self.vgat.len() != 0) {
                return self.no("its counter is a value besides an index", b.insts[i as usize].op);
            }
        }
        if self.vsz == 0 {
            return self.no("it computes no lane value", 0);
        }
        // A store of a branch's side: contiguous through `base + i * size`, its condition one comparison of
        // lane values (`store_masked_ptr`).
        for x in 0..self.lcs.len() {
            let s = self.lcs[x];
            if s < ub.start || s >= ub.start + ub.len {
                continue;
            }
            let t = b.insts[s as usize];
            let c = self.lcc[x];
            let c2 = self.lcc2[x];
            if one || !self.in_body(b, u, c) || self.kind(b, u, c) != VK_MASK || c2 != VNONE && (!self.in_body(b, u, c2) || self.kind(
                b,
                u,
                c2,
            ) != VK_MASK) || self.kind(b, u, t.a) != VK_ADDR || self.stride(b, t.a) != type_bytes(b.type_of(t.b), ptr) {
                return self.no("a store of a branch's side has no lane condition", O_STORE);
            }
        }
        // A load of a side through no counted slice (`lcl`): contiguous, counting up, its condition a
        // mask of lane values.
        for x in 0..self.lcl.len() {
            let s = self.lcl[x];
            if s < ub.start || s >= ub.start + ub.len {
                continue;
            }
            let t = b.insts[s as usize];
            let c = self.lclc[x];
            if one || self.vexit || self.vrev || !self.in_body(b, u, c) || self.kind(b, u, c) != VK_MASK || self.kind(
                b,
                u,
                t.a,
            ) != VK_ADDR || self.stride(b, t.a) != type_bytes(t.ty, ptr) || (t.aux & MEM_VOLATILE) != 0 {
                return self.no("a load of a branch's side may read where the loop does not", O_LOAD);
            }
        }
        // An early exit: a lane condition; no store, as a vector iteration runs the lanes past the exit;
        // each load of the slice whose length the loop counts to, element by element, so every byte up
        // to it may be read; counting down, of the slice whose length it starts from, the element below the
        // counter (`counted_down`).
        if self.vexit {
            let k = self.kind(b, u, self.vxc);
            if one || k != VK_LANE && k != VK_MASK || b.insts[self.vxc as usize].op != O_ICMP && b.insts[self.vxc as usize].op != O_FCMP && k != VK_MASK {
                return self.no("its early exit is no lane condition", 0);
            }
            // Before the test (`lsplit`): the lanes past the exit run it too. The rest runs when no lane
            // leaves.
            let at = ub.start + ast::pick(self.lsplit == NONE, ub.len - 1, self.lsplit);
            if self.vstrided || self.vgroups {
                return self.no("an early exit reads past its iteration", 0);
            }
            let tp = term(b, p);
            let start = if self.vrev && tp.op == O_JMP && b.edge_target(tp.a) == h {
                b.edge_arg(tp.a, (self.viv & ~VPARAM) - b.blocks[h as usize].param_start)
            } else if self.vrev && tp.op == O_BR && b.edge_target(tp.b) == h != (b.edge_target(tp.c) == h) {
                let pe = ast::pick(b.edge_target(tp.b) == h, tp.b, tp.c);
                b.edge_arg(pe, (self.viv & ~VPARAM) - b.blocks[h as usize].param_start)
            } else {
                VNONE
            };
            for x in 0..self.vgat.len() {
                if self.vgat[x] < at {
                    return self.no("an early exit reads past its iteration", O_LOAD);
                }
            }
            for x in 0..self.vacc.len() {
                let t = b.insts[self.vacc[x] as usize];
                // A modulo address's element of a slot that holds all `K` of them is no fault either.
                let counted = if t.op == O_LOAD && self.kind(b, u, t.a) == VK_MADDR {
                    slot_holds(b, t)
                } else if self.vrev {
                    self.counted_down(b, t, start, ptr)
                } else {
                    self.counted_slice(b, t, ptr)
                };
                if self.vacc[x] < at && (t.op == O_STORE || !counted) {
                    // A contiguous load counting up: its lanes past the exit read the aligned block of the
                    // iteration's element (`vblk`). Not with gathered loads: lane by lane, with the exit's
                    // test, they run slower than the scalar loop (arm64: `gather_sum_f32` 0.18 to 0.20 s).
                    if t.op == O_LOAD && self.vgat.len() == 0 && !self.vrev && self.kind(b, u, t.a) == VK_ADDR && scale_of(
                        b.insts[t.a as usize],
                    ) == type_bytes(t.ty, ptr) && (t.aux & MEM_VOLATILE) == 0 && self.plan_lanes() * type_bytes(
                        t.ty,
                        ptr,
                    ) <= self.vmax && slot_root(b, t.a) == VNONE {
                        self.vblk.push(self.vacc[x]);
                        continue;
                    }
                    return self.no("an early exit reads past its iteration", t.op);
                }
            }
            if at <= self.vxc {
                return self.no("its early exit is no lane condition", 0);
            }
        }
        // A loop that stores keeps the order of a float min or max with signed zeros.
        let mut stores = false;
        for x in 0..self.vacc.len() {
            stores = stores || b.insts[self.vacc[x] as usize].op == O_STORE;
        }
        for r in 0..self.vzr.len() {
            if self.vzr[r] && stores {
                self.vzr[r] = false;
                self.vrel[r] = 0;
                self.vord[r] = true;
            }
        }
        // An ordered reduction runs its lanes one by one: worth it when the lanes compute more than a load.
        if !one && self.vord.contains(&true) {
            let mut work = false;
            for x in 0..ub.len as usize - 1 {
                let o = b.insts[ub.start as usize + x].op;
                work = work || self.vk[x] == VK_LANE && o != O_LOAD && o != O_PTRADD;
            }
            if !work {
                return self.no("an ordered reduction of loads alone gains nothing", 0);
            }
        }
        // The next value read besides its truncations (`vector_ind`) and the latch: its lanes the counter's
        // stepped (`vstepv`).
        if self.vstep != VNONE {
            let mut n = 1u32;
            for x in 0..self.vind.len() {
                n += (b.insts[self.vind[x] as usize].a == self.vstep) as u32;
            }
            for x in 0..ub.len - 1 {
                let i = ub.start + x;
                if self.vk[x as usize] == VK_ADDR && b.insts[i as usize].b == self.vstep {
                    n += 1;
                }
            }
            self.vctr = self.vctr || self.reads(b, u, self.vstep) > n;
        }
        if self.vgroups && !self.store_groups(b) {
            return self.no("a strided store's group does not write every element", 0);
        }
        // Counting down, each vector holds its elements in order: no lane may stand for its iteration. A
        // strided load reads whole groups from the lowest of the loads through its address on, which only
        // a group's first element keeps within the elements the vectors run (the loop's first iteration
        // runs the highest group).
        if self.vrev {
            if self.vgat.len() != 0 {
                return self.no("a loop counting down reads a stride per lane", 0);
            }
            for x in 0..self.vacc.len() {
                let t = b.insts[self.vacc[x] as usize];
                let ty = if t.op == O_STORE {
                    b.type_of(t.b)
                } else {
                    t.ty
                };
                let step = self.stride(b, t.a);
                if step != type_bytes(ty, ptr) && t.op == O_LOAD && !self.group_start(b, t, step) {
                    return self.no("a loop counting down reads its counter or a stride per lane", 0);
                }
            }
        }
        // The interleaving of a group's vectors, past 32 bytes, would move each lane.
        if self.vgroups && self.vbytes > 32 {
            self.vbytes = 32;
        }
        // An overlapping last vector iteration runs each element's work again: a map's alone.
        self.vtail = !one && self.vred.len() == 0 && self.vlmp.len() == 0 && self.vfop.len() == 0 && !self.vexit && !self.vrev && self.vqk == 1 && !self.vstrided && !self.vgroups && self.vgat.len() == 0;
        for x in 0..self.vacc.len() {
            let s = b.insts[self.vacc[x] as usize];
            if s.op != O_STORE {
                continue;
            }
            for y in 0..self.vacc.len() {
                let o = b.insts[self.vacc[y] as usize];
                if o.op == O_LOAD && b.insts[o.a as usize].a == b.insts[s.a as usize].a {
                    self.vtail = false;
                }
            }
        }
        if !one && !self.cheaper(b, ub, ptr) {
            return self.no("its vector iterations cost more than its scalar ones", 0);
        }
        self.vlanes = if one {
            1
        } else {
            self.plan_lanes()
        };
        // A modulo address's vector wraps in no iteration: its lanes divide each `K` and the counter's start.
        self.vmodk = 0;
        for x in 0..ub.len - 1 {
            if self.vk[x as usize] == VK_MIDX {
                self.vmodk = gcd(self.vmodk, mod_k(b, b.insts[(ub.start + x) as usize]));
            }
        }
        if self.vmodk != 0 {
            let st = self.ctr_start(b);
            if st.is_none() {
                return self.no("a modulo address from a counter of no constant start", O_UREM);
            }
            self.vmodk = gcd(self.vmodk, st.unwrap());
            if self.vmodk % self.vlanes != 0 {
                return self.no("a modulo address wraps inside a vector", O_UREM);
            }
        }
        // A widening sum's narrow lanes fill a vector of the plan's bytes, a whole number of accumulator lanes
        // (a count's accumulator is its mask's vector).
        for r in 0..self.vwa.len() {
            let wa = self.vwa[r];
            if wa != self.vwn[r] && (self.vlanes * self.vwn[r] != self.vbytes || self.vbytes % wa != 0) {
                return self.no("a widening sum's lanes do not fill a vector", O_ADD);
            }
        }
        // A direct stack slot smaller than one vector iteration can never enter the vector loop in bounds.
        for x in 0..self.vacc.len() {
            let t = b.insts[self.vacc[x] as usize];
            if (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE {
                let a = b.insts[t.a as usize];
                if a.op == O_PTRADD && (a.a & (VPARAM | VFLAG)) == 0 && a.a != VNONE && b.insts[a.a as usize].op == O_SLOTADDR {
                    let ssz = b.slots[b.insts[a.a as usize].a as usize].size as i64;
                    let off = (a.c as i32) as i64 + (t.c as i32) as i64;
                    let step = self.stride(b, t.a) as i64;
                    let eb = type_bytes(t.ty, 8) as i64;
                    if off < 0 || off + (self.vlanes as i64 - 1) * step + eb > ssz {
                        return self.no("a slot is smaller than one vector iteration", t.op);
                    }
                }
            }
        }
        return self.vchecks(b, cl);
    }

    // Clamp interleaved copies to `floor(trips / vlanes)` when the loop has a known constant trip count,
    // preventing dead `copies * vlanes > trips` vector loops that would fall straight through to scalar.
    const fn const_cap(self: &Self, b: &Body, h: u32, p: u32, n: u32) u32 {
        if self.vrev || self.vlanes == 0 {
            return n;
        }
        let hb = b.blocks[h as usize];
        let pt = term(b, p);
        if pt.op != O_JMP {
            return n;
        }
        let init = b.edge_arg(pt.a, (self.viv & ~VPARAM) - hb.param_start);
        let qt = b.type_of(self.viv);
        let qk = self.vqk as u64;
        if !self.vsigned && is_const(b, self.vn) && is_const(b, init) {
            let m = mask_of(type_bits(qt, 8));
            let i0 = raw_const(b, init) & m;
            let lim = raw_const(b, self.vn) & m;
            if lim <= i0 {
                return 1;
            }
            let span = lim - i0;
            let trips = span / qk + ast::pick(span % qk != 0, 1u64, 0u64);
            let max_c = (trips / self.vlanes as u64).max(1);
            return if max_c < n as u64 {
                max_c as u32
            } else {
                n
            };
        }
        let (_, max_t) = assumed_trip_bounds(b, p, init, self.vn, self.vsigned, type_bits(qt, 8));
        if max_t < u64::MAX {
            let trips = max_t / qk + ast::pick(max_t % qk != 0, 1u64, 0u64);
            let max_c = (trips / self.vlanes as u64).max(1);
            return if max_c < n as u64 {
                max_c as u32
            } else {
                n
            };
        }
        return n;
    }

    // The vector copies of the plan to interleave, at most `n`: as many as hold the reductions' lanes in
    // `vaccs` registers of `vmax` bytes (an ordered one keeps a scalar), at least one, a power of 2 (the
    // vector iterations' count masks the trip count by the copies' lanes, `vectorize`), whose lanes divide
    // `vmodk`; all `K` lanes of a modulo address when they take at most MOD_COPIES copies.
    const fn vcopies(self: &Self, b: &Body, n: u32) u32 {
        let mut regs: u32 = 0;
        for r in 0..self.vred.len() {
            if !self.vord[r] {
                regs += (type_bytes(self.acc_ty(b, r as u32), 8) + self.vmax - 1) / self.vmax;
            }
        }
        regs += 2 * self.vlmp.len() as u32;
        let mut c = n;
        if self.vaccs != 0 && regs != 0 {
            c = n.min(self.vaccs / regs).max(1);
        }
        c = 1u32 << 31 - c.leading_zeros() as u32;
        // A modulo address's copies wrap in no vector (`vmodk`); copies that cover all `K` lanes (at most
        // MOD_COPIES) leave each one's address the same every iteration, its elements in a register.
        // Aligned-block loads (`vblk`): the copies' elements of each in one block of at most BLOCK_BYTES.
        for x in 0..self.vblk.len() {
            let eb = type_bytes(b.insts[self.vblk[x] as usize].ty, 8);
            while c > 1 && self.vlanes * c * eb > BLOCK_BYTES {
                c /= 2;
            }
        }
        // Keep interleaved vector accesses inside any direct stack slot's bounds so the vectorizer
        // does not emit dead out-of-bounds loads/stores against a small fixed stack slot.
        for x in 0..self.vacc.len() {
            let t = b.insts[self.vacc[x] as usize];
            if (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE {
                let a = b.insts[t.a as usize];
                if a.op == O_PTRADD && (a.a & (VPARAM | VFLAG)) == 0 && a.a != VNONE && b.insts[a.a as usize].op == O_SLOTADDR {
                    let ssz = b.slots[b.insts[a.a as usize].a as usize].size as i64;
                    let off = (a.c as i32) as i64 + (t.c as i32) as i64;
                    let step = self.stride(b, t.a) as i64;
                    let eb = type_bytes(t.ty, 8) as i64;
                    while c > 1 && off + (self.vlanes as i64 * c as i64 - 1) * step + eb > ssz {
                        c /= 2;
                    }
                }
            }
        }
        // Those copies need not be a power of 2 (`vectorize` then takes the trip count's remainder), but
        // with an aligned-block load, whose blocks are.
        if self.vmodk != 0 && self.vmodk % self.vlanes == 0 && self.vmodk / self.vlanes <= MOD_COPIES {
            let mc = self.vmodk / self.vlanes;
            if self.vblk.len() == 0 || mc.is_power_of_two() && mc <= c {
                return mc;
            }
        }
        while self.vmodk != 0 && c > 1 && self.vmodk % (self.vlanes * c) != 0 {
            c /= 2;
        }
        return c;
    }

    // The lanes of the plan's vectors: a register of the widest lane, or past a width ratio of 2 those of
    // 8 bytes of the narrowest (the widest then two registers wide).
    const fn plan_lanes(self: &Self) u32 {
        return (self.vbytes / self.vsz).max(ast::pick(self.vsz > 2 * self.vmin, 8 / self.vmin, 1u32));
    }

    // The cost model: whether a vector iteration of body `ub` runs fewer instructions than its lanes'
    // scalar iterations. An address or a hoisted load costs neither; a vector operation 1; a gathered
    // load 2 per lane (a load and an insert); a load through every s-th element s - 1 (the unzips), and s
    // for the first load through its address (the group's vectors, which the others share); a store
    // through every s-th element 2s - 1 (the stores and the zips); a masked store 1 + 1 per lane; a conversion or shift the target does
    // lane by lane (`Package.vops`) 3 per lane; an ordered reduction's update 2 per lane (an extract and
    // the operation); an idiom's part (`idioms`) nothing; each loop 2 for its latch.
    const fn cheaper(self: &Self, b: &Body, ub: Block, ptr: u32) bool {
        let lanes = self.plan_lanes();
        let mut s: u32 = 2;
        let mut v: u32 = 2;
        for x in 0..ub.len - 1 {
            let i = ub.start + x;
            let t = b.insts[i as usize];
            let k = self.vk[x as usize];
            if k == VK_ADDR || k == VK_RADDR || k == VK_RIDX || k == VK_GADDR || k == VK_INV || k == VK_INVP || k == VK_STEP || k == VK_XIV || k == VK_MIDX || k == VK_MADDR || k == VK_ASSUME || k == 0 {
                continue;
            }
            s += 1;
            if k == VK_IDI || k == VK_TLANE {
                continue;
            }
            let ty = if t.op == O_STORE {
                b.type_of(t.b)
            } else {
                t.ty
            };
            if t.op == O_LOAD && self.vgat.contains(&i) {
                v += 2 * lanes;
            } else if (t.op == O_LOAD || t.op == O_STORE) && self.kind(b, self.latch, t.a) == VK_RADDR {
                v += 2;
            } else if t.op == O_STORE && self.vgat.contains(&i) {
                v += 3 * lanes;
            } else if t.op == O_LOAD && self.stride(b, t.a) != type_bytes(ty, ptr) {
                // The group's vectors once for the loads through its address, then each load's unzips.
                let n = self.stride(b, t.a) / type_bytes(ty, ptr);
                let mut first = true;
                for y in ub.start..i {
                    let o = b.insts[y as usize];
                    first = first && !(o.op == O_LOAD && o.a == t.a && o.ty == t.ty);
                }
                // Of a group of 3, one permutation of the three (`vperm3`), or a load of the group per field
                // (`vld3`), the group's loads folded.
                v += if n == 3 && self.vld3 != 0 {
                    self.vld3
                } else {
                    ast::pick(first, n, 0) + ast::pick(n == 3, self.vperm3, n - 1)
                };
            } else if t.op == O_STORE && self.stride(b, t.a) != type_bytes(ty, ptr) {
                // A group of 3: per store one of the three permutations that interleave the parts.
                let n = self.stride(b, t.a) / type_bytes(ty, ptr);
                v += ast::pick(n == 3, 1 + self.vperm3, 2 * n - 1);
            } else if t.op == O_STORE && self.cond_store(i) != NONE {
                v += 1 + lanes;
            } else if self.by_lane(b, t, ptr) {
                v += 3 * lanes;
            } else if t.op == O_CLZ && (self.vbits & type_bytes(ty, ptr)) == 0 {
                // A count of leading zeros by smearing (`smear_clz`): a shift and an `or` per halving of the
                // width, the count of bits (of its widening steps past bytes), the difference.
                let eb = type_bytes(ty, ptr);
                v += 2 * (8 * eb).trailing_zeros() as u32 + 2 + eb.trailing_zeros() as u32;
            } else if t.op == O_POPCNT && (self.vbits >> 8 & type_bytes(ty, ptr)) == 0 {
                // A count of lanes without the target's instruction: a table's lookups of the nibbles, or the
                // bit-parallel sums, then the bytes of a lane added (`nibble_count`, `swar_count`).
                v += self.count_cost(type_bytes(ty, ptr), lanes * type_bytes(ty, ptr));
                // A scalar count without the instruction: its bit-parallel sums and a product, 12.
                if !self.vpopcnt {
                    s += 11;
                }
            } else if t.op == O_MUL && type_bytes(ty, ptr) == 8 && is_int(ty) && self.vid[x as usize] == 0 {
                // By a constant (`vclass`): its shifts and sum (`mul_split`), or its partial products
                // (`mul_by_halves`), the high product 3 (arm64's `umull`, `umull2` and `uzp2`).
                let k = raw_const(b, t.b);
                let (_, sq, how) = mul_split(k);
                v += if how == 1 {
                    1
                } else if how != 0 {
                    2 + (sq != 0) as u32
                } else {
                    6 + 2 * (k >> 32 != 0) as u32
                };
            } else if k == VK_LM {
                // Tracks `(val, pos)` vectors: counter ramp, `pos + 1`, two vector selects, and mask widening
                // when the counter is wider than the lane value.
                let iw = type_bytes(b.type_of(self.viv), ptr);
                let vw = type_bytes(ty, ptr);
                v += 6 + ast::pick(iw > vw, 2u32, 0u32);
            } else {
                v += 1;
            }
        }
        for r in 0..self.vord.len() {
            if self.vord[r] {
                v += 2 * lanes;
            }
        }
        return v < s * lanes;
    }

    // Whether strided load `t` (elements `step` bytes apart) reads from the first byte of a group: the
    // lowest offset of the loads of its type through its address, less than a step below its own (where
    // `vectorize` loads the group from), is a multiple of the step from the address's base.
    const fn group_start(self: &Self, b: &Body, t: Inst, step: u32) bool {
        let eb = type_bytes(t.ty, 8);
        let mut lo = (t.c as i32) as i64;
        for y in 0..self.vacc.len() {
            let o = b.insts[self.vacc[y] as usize];
            let d = (t.c as i32) as i64 - (o.c as i32) as i64;
            if o.op == O_LOAD && o.a == t.a && o.ty == t.ty && d > 0 && d < step as i64 && d % eb as i64 == 0 {
                lo = lo.min(o.c as i32);
            }
        }
        let a = b.insts[t.a as usize];
        return (lo + (a.c as i32) as i64) % step as i64 == 0;
    }

    // Whether each store through `base + i * step` with `step` 2 or 4 times its element's size (a strided
    // store, `vgroups`) is one of a group: the stores through that address of its element's type, one at
    // each element of the step (offsets `c`, `c + size`, ...). The group's vectors store at its last store
    // (`store_group`): a load through the address reads no bytes a store before it writes, or comes after
    // the last store.
    const fn store_groups(self: &Self, b: &Body) bool {
        for x in 0..self.vacc.len() {
            let s = b.insts[self.vacc[x] as usize];
            if !self.strided_store(b, s) {
                continue;
            }
            let ty = b.type_of(s.b);
            let eb = type_bytes(ty, 8);
            let n = self.stride(b, s.a) / eb;
            // The group's offsets from the lowest: each element once.
            let mut lo = (s.c as i32) as i64;
            for y in 0..self.vacc.len() {
                let o = b.insts[self.vacc[y] as usize];
                if o.op == O_STORE && o.a == s.a {
                    lo = lo.min(o.c as i32);
                }
            }
            let mut seen: u32 = 0;
            let mut last: u32 = 0;
            for y in 0..self.vacc.len() {
                let o = b.insts[self.vacc[y] as usize];
                if o.a == s.a && o.op == O_STORE {
                    last = last.max(self.vacc[y]);
                }
            }
            for y in 0..self.vacc.len() {
                let o = b.insts[self.vacc[y] as usize];
                if o.a != s.a {
                    continue;
                }
                if o.op == O_LOAD {
                    let lo_o = (o.c as i32) as i64;
                    for z in 0..self.vacc.len() {
                        let w = b.insts[self.vacc[z] as usize];
                        let lo_w = (w.c as i32) as i64;
                        if self.vacc[y] < last && w.a == s.a && w.op == O_STORE && self.vacc[z] < self.vacc[y] && lo_o < lo_w + eb as i64 && lo_w < lo_o + type_bytes(
                            o.ty,
                            8,
                        ) as i64 {
                            return false;
                        }
                    }
                    continue;
                }
                let d = (o.c as i32) as i64 - lo;
                if o.op != O_STORE || b.type_of(o.b) != ty || d % eb as i64 != 0 || d / eb as i64 >= n as i64 || (seen >> (d / eb as i64) as u32 & 1) != 0 {
                    return false;
                }
                seen |= 1u32 << (d / eb as i64) as u32;
            }
            if seen != (1u32 << n) - 1 {
                return false;
            }
        }
        return true;
    }

    // Whether `s` is a store of the plan through `base + i * step` with `step` past its element's size.
    const fn strided_store(self: &Self, b: &Body, s: Inst) bool {
        return s.op == O_STORE && !self.vone && b.insts[s.a as usize].op == O_PTRADD && self.stride(b, s.a) != type_bytes(
            b.type_of(s.b),
            8,
        );
    }

    // Whether loop `h` (latch `u`, its blocks `lblocks`) is counted: a header of a test
    // `q < n` alone (`q` its parameter, `n` defined outside the loop, the test's sides either way) that
    // enters body `u`, which jumps back to it; sets the counter, the bound and the test's signedness
    // (`viv`, `vn`, `vsigned`). The vectorizer and partial unrolling read this shape.
    fn counted(self: &mut Self, b: &Body, h: u32, u: u32) bool {
        return self.lblocks.len() == 2 && u != h && self.counted_by(b, h, u, u);
    }

    // The tests of `counted_by` that read header `h` alone: not `novec`, a comparison and a branch on it
    // (plus any proved `O_ASSUME` and its pure assume-only feeders inside `h`).
    fn header_counts(self: &mut Self, b: &Body, h: u32) bool {
        let hb = b.blocks[h as usize];
        let t = term(b, h);
        if (hb.flags & BLOCK_NOVEC) != 0 {
            return self.no("its header is marked `novec`", 0);
        }
        if hb.len == 2 {
            if t.op != O_BR || (t.a & (VPARAM | VFLAG)) != 0 || t.a != hb.start {
                return self.no("its header does more than test the counter", 0);
            }
            return b.insts[t.a as usize].op == O_ICMP;
        }
        if hb.len < 2 || hb.len > 64 || t.op != O_BR || (t.a & (VPARAM | VFLAG)) != 0 || t.a < hb.start || t.a >= hb.start + hb.len - 1 || b.insts[t.a as usize].op != O_ICMP {
            return self.no("its header does more than test the counter", 0);
        }
        let mut mask: u64 = 0;
        for i in hb.start..hb.start + hb.len - 1 {
            if b.insts[i as usize].op == O_ASSUME {
                mask |= 1u64 << (i - hb.start) as u64;
            }
        }
        if mask == 0 {
            return self.no("its header does more than test the counter", 0);
        }
        let mut x = hb.len - 1;
        while x > 0 {
            x -= 1;
            let i = hb.start + x;
            if i == t.a || (mask & 1u64 << x as u64) != 0 {
                continue;
            }
            if !cf_pure(b, b.insts[i as usize]) {
                return self.no("its header does more than test the counter", 0);
            }
            for j in i + 1..hb.start + hb.len {
                self.outside_uses(b, b.insts[j as usize]);
                if self.uses.contains(&i) || self.uses.contains(&(i | VFLAG)) {
                    if j == hb.start + hb.len - 1 || (mask & 1u64 << (j - hb.start) as u64) == 0 {
                        return self.no("its header does more than test the counter", 0);
                    }
                }
            }
            for k in 0..b.blocks.len() {
                if k as u32 == h {
                    continue;
                }
                let bk = b.blocks[k];
                for j in bk.start..bk.start + bk.len {
                    self.outside_uses(b, b.insts[j as usize]);
                    if self.uses.contains(&i) || self.uses.contains(&(i | VFLAG)) {
                        return self.no("its header does more than test the counter", 0);
                    }
                }
            }
            mask |= 1u64 << x as u64;
        }
        return true;
    }

    // `counted` for loop `h` (its blocks `lblocks`) whose header enters block `e`, and whose block `u`
    // jumps back.
    fn counted_by(self: &mut Self, b: &Body, h: u32, e: u32, u: u32) bool {
        let hb = b.blocks[h as usize];
        let t = term(b, h);
        if !self.header_counts(b, h) {
            return false;
        }
        if b.edge_target(t.b) != e && b.edge_target(t.c) != e {
            return self.no("its header does more than test the counter", 0);
        }
        let ci = b.insts[t.a as usize];
        let in_taken = b.edge_target(t.b) == e;
        if b.edge_nargs(ast::pick(in_taken, t.b, t.c)) != 0 {
            return false;
        }
        // A counter down by 1 while `q != 0`, `q >u 0`, or `q >s 0`.
        let pa = (ci.a & VPARAM) != 0 && (ci.a & ~VPARAM) >= hb.param_start && (ci.a & ~VPARAM) < hb.param_start + hb.param_len as u32;
        let pb = (ci.b & VPARAM) != 0 && (ci.b & ~VPARAM) >= hb.param_start && (ci.b & ~VPARAM) < hb.param_start + hb.param_len as u32;
        let za = is_const(b, ci.a) && raw_const(b, ci.a) == 0;
        let zb = is_const(b, ci.b) && raw_const(b, ci.b) == 0;
        let nz_a = pa && zb && (in_taken && (ci.aux == C_NE || ci.aux == C_UGT) || !in_taken && (ci.aux == C_EQ || ci.aux == C_ULE));
        let nz_b = pb && za && (in_taken && (ci.aux == C_NE || ci.aux == C_ULT) || !in_taken && (ci.aux == C_EQ || ci.aux == C_UGE));
        let sg_a = pa && zb && (in_taken && ci.aux == C_SGT || !in_taken && ci.aux == C_SLE);
        let sg_b = pb && za && (in_taken && ci.aux == C_SLT || !in_taken && ci.aux == C_SGE);
        self.vrev = false;
        self.vne = false;
        self.vexit = false;
        if nz_a || nz_b || sg_a || sg_b {
            let q = ast::pick(nz_a || sg_a, ci.a, ci.b);
            let qt = b.params[(q & ~VPARAM) as usize];
            let tu = term(b, u);
            // Back to the header, or (an early exit) a branch back or out of the loop.
            let mut back = NONE;
            if tu.op == O_JMP && b.edge_target(tu.a) == h {
                back = tu.a;
            } else if tu.op == O_BR && (tu.a & (VPARAM | VFLAG)) == 0 && tu.a != VNONE && e == u {
                let tb = b.edge_target(tu.b);
                let tc = b.edge_target(tu.c);
                if tb == h && !self.inl[tc as usize] || tc == h && !self.inl[tb as usize] {
                    back = ast::pick(tb == h, tu.b, tu.c);
                }
            }
            if is_int(qt) && qt != T_I128 && back != NONE {
                let nx = b.edge_arg(back, (q & ~VPARAM) - hb.param_start);
                if (nx & (VPARAM | VFLAG)) == 0 && down_by_one(b, b.insts[nx as usize], q) {
                    self.viv = q;
                    self.vn = ast::pick(nz_a || sg_a, ci.b, ci.a);
                    self.vsigned = sg_a || sg_b;
                    self.vrev = true;
                    if tu.op == O_BR {
                        self.vexit = true;
                        self.vback = back;
                        self.vxc = tu.a;
                        self.vxs = back == tu.b;
                    }
                    return true;
                }
            }
        }
        // The test read as `q < n` on the in-loop side. `q != n` stepping by 1 reads as `q <u n`: a copy that
        // runs while `q + k <= n` (unsigned) runs only iterations the loop runs, and leaves the rest to it.
        let ne = in_taken && ci.aux == C_NE || !in_taken && ci.aux == C_EQ;
        self.vne = ne;
        let (q, n, cond) = loop_lt_cmp(ci, in_taken, ne, pa);
        if q == VNONE {
            return self.no("its test is no `i < n`", ci.op);
        }
        if (q & VPARAM) == 0 || (q & ~VPARAM) < hb.param_start || (q & ~VPARAM) >= hb.param_start + hb.param_len as u32 || n == VNONE || self.defined_in(
            n,
        ) {
            return self.no("its test is no `i < n` of a counter and a bound from outside it", 0);
        }
        let qt = b.params[(q & ~VPARAM) as usize];
        let tu = term(b, u);
        if !is_int(qt) || qt == T_I128 {
            return false;
        }
        // A body that ends in a branch back or out of the loop: an early exit.
        self.vexit = false;
        if tu.op == O_BR && (tu.a & (VPARAM | VFLAG)) == 0 && tu.a != VNONE && e == u {
            let tb = b.edge_target(tu.b);
            let tc = b.edge_target(tu.c);
            if tb == h && !self.inl[tc as usize] || tc == h && !self.inl[tb as usize] {
                self.vexit = true;
                self.vback = ast::pick(tb == h, tu.b, tu.c);
                self.vxc = tu.a;
                self.vxs = tb == h;
            }
        }
        if !self.vexit && (tu.op != O_JMP || b.edge_target(tu.a) != h) {
            return false;
        }
        self.viv = q;
        self.vn = n;
        self.vsigned = cond == C_SLT;
        return true;
    }

    // The kind (VK_*) instruction `t` of body `u` takes, 0 when it does not vectorize; sets the lane size
    // from a lane value's type.
    const fn vclass(self: &mut Self, b: &Body, ptr: u32, u: u32, idx: u32, t: Inst) u8 {
        let op = t.op;
        // The counter extended to a pointer's width: lanes `ext(i) + k` while it does not wrap, which a test
        // `i <u n` excludes for a zero extension, and `i <s n` from a start at 0 or above (`vplan`) for both.
        if (op == O_ZEXT || op == O_SEXT) && t.a == self.viv && !self.vone && !self.vrev && type_bytes(t.ty, ptr) == ptr && (op == O_ZEXT || self.vsigned) {
            return VK_XIV;
        }
        if op == O_SUB && t.b == self.viv && !self.defined_in(t.a) && !self.vone && !self.vrev && type_bytes(t.ty, ptr) == ptr && type_bytes(
            b.type_of(t.a),
            ptr,
        ) == ptr {
            return VK_RIDX;
        }
        if op == O_PTRADD {
            let invp = self.defined_in(t.a) && self.kind(b, u, t.a) == VK_INVP;
            if t.a == VNONE || self.defined_in(t.a) && !invp {
                return 0;
            }
            if !invp && self.kind(b, u, t.b) == VK_MIDX && scale_of(t) != 0 {
                return VK_MADDR;
            }
            if !invp && self.kind(b, u, t.b) == VK_RIDX && scale_of(t) != 0 && self.vqk == 1 {
                return VK_RADDR;
            }
            // A narrower counter itself (the index sign-extended) only below its signed maximum: `i <s n`.
            // Counting down (`while i > 0 { i -= 1; a[i] }`), `t.b == self.vstep` is `i - 1`.
            let iv = t.b == self.viv && (type_bytes(b.type_of(t.b), ptr) == ptr || self.vsigned);
            let step_down = self.vrev && t.b == self.vstep && self.vstep != VNONE && type_bytes(b.type_of(t.b), ptr) == ptr;
            return if (iv || step_down || self.kind(b, u, t.b) == VK_XIV) && scale_of(t) != 0 {
                VK_ADDR
            } else if !invp && self.kind(b, u, t.b) == VK_LANE && is_int(b.type_of(t.b)) {
                VK_GADDR
            } else {
                0
            };
        }
        if self.vone && (op == O_SEXT || op == O_ZEXT || op == O_TRUNC) && is_int(t.ty) && t.ty != T_I128 && self.lane_size(
            t.ty,
            ptr,
        ) {
            return self.lane_operands(b, u, t, true);
        }
        // A comparison's flag, 0 or 1, extended: the mask at the lane width, negated (`n += (x > c) as T`),
        // at any width (before the lane conversions, which take no mask).
        if !self.vone && (op == O_ZEXT || op == O_SEXT) && self.kind(b, u, t.a) == VK_MASK && is_int(t.ty) && t.ty != T_I128 && self.lane_size(
            t.ty,
            ptr,
        ) {
            return VK_LANE;
        }
        if !self.vone && self.vops != 0 && op >= O_SEXT && op <= O_UITOFP && t.ty != T_I128 && b.type_of(t.a) != T_I128 && vconv_ok(
            op,
            b.type_of(t.a),
            t.ty,
            ptr,
        ) && self.lane_size(b.type_of(t.a), ptr) && self.lane_size(t.ty, ptr) {
            return self.lane_operands(b, u, t, true);
        }
        // An integer's or a float's bits as the other of one size: the vector register's bits as they are.
        if op == O_BITCAST && (is_int(t.ty) && t.ty != T_I128 || is_float(t.ty)) && (is_int(b.type_of(t.a)) && b.type_of(
            t.a,
        ) != T_I128 || is_float(b.type_of(t.a))) && type_bytes(t.ty, ptr) == type_bytes(b.type_of(t.a), ptr) && self.lane_size(
            t.ty,
            ptr,
        ) {
            return self.lane_operands(b, u, t, true);
        }
        // An integer constant in the body (`cond_step`'s 0, `linearize_dag`'s boolean-NOT 1): a `1i8` read
        // only by `xor.i8` (boolean mask inversion -> unary `O_NOT`) needs no vector lane width (`VK_IDI`).
        if op == O_ICONST && is_int(t.ty) && t.ty != T_I128 {
            if !self.vone && t.ty == T_I8 && (raw_const(b, idx) & 0xFF) == 1 && self.mask_not_const(b, u, idx) {
                return VK_IDI;
            }
            return ast::pick(self.lane_size(t.ty, ptr), VK_INV, 0);
        }
        if op == O_LOAD && t.ty == T_PTR && !self.vone && !self.vexit && !self.defined_in(t.a) && (t.aux & MEM_VOLATILE) == 0 {
            return VK_INVP;
        }
        if op == O_LOAD && !self.defined_in(t.a) && (t.aux & MEM_VOLATILE) == 0 && is_int(t.ty) && t.ty != T_I128 || op == O_LOAD && !self.defined_in(
            t.a,
        ) && (t.aux & MEM_VOLATILE) == 0 && is_float(t.ty) {
            return ast::pick(self.lane_size(t.ty, ptr), VK_INV, 0);
        }
        if op == O_LOAD || op == O_STORE {
            let ty = if op == O_LOAD {
                t.ty
            } else {
                b.type_of(t.b)
            };
            // Through `base + i * size`, or scalar copies through any step and a gathered address; a vector
            // load through every 2nd or 4th element (`vunzip`).
            let ka = self.kind(b, u, t.a);
            let eb = type_bytes(ty, ptr);
            if (t.aux & MEM_VOLATILE) != 0 || is_vec(ty) || ty == T_PTR || !self.lane_size(ty, ptr) || ka != VK_ADDR && ka != VK_GADDR && ka != VK_RADDR && ka != VK_MADDR {
                return 0;
            }
            // Through a modulo address: of whole elements one after another.
            if ka == VK_MADDR && scale_of(b.insts[t.a as usize]) != eb {
                return 0;
            }
            // Reversed: of whole elements one after another.
            if ka == VK_RADDR && scale_of(b.insts[t.a as usize]) != eb {
                return 0;
            }
            if ka == VK_ADDR {
                let step = self.stride(b, t.a);
                let s = step / eb;
                // Strided: a store's group of 2 or 4 elements; a load's of up to 16 (`vunzip` levels); a group
                // of 3 through permutations of three vectors where the target makes them (`vperm3`).
                let three = s == 3 && self.vperm3 != 0 && !self.vrev && self.vmax <= 16;
                if step != eb && !self.vone && !(step % eb == 0 && (s == 2 || s == 4 || three || op == O_LOAD && (s == 8 || s == 16))) {
                    return 0;
                }
                if op == O_LOAD {
                    self.vstrided = self.vstrided || step != eb && !self.vone;
                } else {
                    self.vgroups = self.vgroups || step != eb && !self.vone;
                }
            }
            if op == O_LOAD {
                return VK_LANE;
            }
            // A comparison's flag stored: its mask's lanes as bytes of 0 or 1.
            return ast::pick(
                self.kind(b, u, t.b) == VK_LANE || self.kind(b, u, t.b) == VK_INV || !self.defined_in(t.b) || self.kind(
                    b,
                    u,
                    t.b,
                ) == VK_MASK && b.type_of(t.b) == T_I8,
                VK_STORE,
                0,
            );
        }
        if op == O_ICMP || op == O_FCMP {
            // A mask of the operands' lane width: a vector comparison, integers or floats of the plan's
            // lane size.
            let ot = b.type_of(t.a);
            if !(is_int(ot) && ot != T_I128 || is_float(ot)) || op == O_FCMP && !vcmp_ok(t.aux, ot) || !self.lane_size(
                ot,
                ptr,
            ) {
                return 0;
            }
            // The counter's lanes compared (`vector_ctr`).
            let k = self.lane_operands(b, u, t, false);
            if k != 0 && !self.vone && (t.a == self.viv || t.b == self.viv) {
                self.vctr = true;
            }
            return k;
        }
        if (op == O_AND || op == O_OR || op == O_XOR) && self.kind(b, u, t.a) == VK_MASK && self.kind(b, u, t.b) == VK_MASK {
            return VK_MASK;
        }
        if op == O_XOR && t.ty == T_I8 && (self.kind(b, u, t.a) == VK_MASK && is_const(b, t.b) && (raw_const(b, t.b) & 0xFF) == 1 || self.kind(
            b,
            u,
            t.b,
        ) == VK_MASK && is_const(b, t.a) && (raw_const(b, t.a) & 0xFF) == 1) {
            return VK_MASK;
        }
        if op == O_SELECT {
            // The condition a mask, or a value from outside the loop (one side for every lane).
            let kc = self.kind(b, u, t.a);
            if kc != VK_MASK && self.defined_in(t.a) || !(is_int(t.ty) && t.ty != T_I128 || is_float(t.ty)) || !self.lane_size(
                t.ty,
                ptr,
            ) {
                return 0;
            }
            let ks = self.kind(b, u, t.b);
            let kt = self.kind(b, u, t.c);
            let os = ks == VK_LANE || ks == VK_INV || !self.defined_in(t.b);
            let ot = kt == VK_LANE || kt == VK_INV || !self.defined_in(t.c);
            return ast::pick((kc == VK_MASK || ks == VK_LANE || kt == VK_LANE) && os && ot, VK_LANE, 0);
        }
        // A quotient or remainder by a constant: high products of lanes (`opt::divide`) where the target
        // computes them for the lane size (`vmulh`).
        if op >= O_SDIV && op <= O_UREM {
            if !is_int(t.ty) || !by_constant(b, t) || !self.lane_size(t.ty, ptr) || !self.vone && (self.vmulh & type_bytes(
                t.ty,
                ptr,
            ) as u8) == 0 {
                return 0;
            }
            return self.lane_operands(b, u, t, false);
        }
        // A shift's amounts are lanes too (each below the width, as the scalar shift's).
        let shift = (op == O_SHL || op == O_LSHR || op == O_ASHR) && self.vops != 0 && !self.vone;
        // A constant-time mark (`lir::ct`) is a lane identity: the vector value is as secret as each lane.
        let mark = op == O_SECRET || op == O_PUBLIC;
        let dead_ovf = (op == O_ADDO || op == O_SUBO) && !self.vone && !self.flag_used(b, u, idx);
        let int_op = op == O_ADD || op == O_SUB || dead_ovf || op == O_AND || op == O_OR || op == O_XOR || op == O_NEG || op == O_NOT || op == O_MUL || shift || mark;
        // A call of a C float function a vector operation computes per lane (`lane_fn`).
        if op == O_CALL && !self.vone && t.a as usize < self.vfn.len() && self.vfn[t.a as usize] != 0 && is_float(t.ty) && self.lane_size(
            t.ty,
            ptr,
        ) {
            let mut lane = false;
            for q in 0..t.aux as u32 {
                let a = b.pool[(t.c + q) as usize];
                let k = self.kind(b, u, a);
                if b.type_of(a) != t.ty || k != VK_LANE && k != VK_INV && self.defined_in(a) {
                    return 0;
                }
                lane = lane || k == VK_LANE;
            }
            return ast::pick(lane, VK_LANE, 0);
        }
        // A fused multiply-add: its three operands lanes or invariants.
        if op == O_FMA && self.vfma && !self.vone && self.lane_size(t.ty, ptr) {
            let ops = [t.a, t.b, t.c];
            let mut lane = false;
            for q in 0..3usize {
                let k = self.kind(b, u, ops[q]);
                if k != VK_LANE && k != VK_INV && self.defined_in(ops[q]) {
                    return 0;
                }
                lane = lane || k == VK_LANE;
            }
            return ast::pick(lane, VK_LANE, 0);
        }
        // A bit count or byte swap the target computes in registers for the lane size (`vbits`); a count of
        // bytes, or of any lanes where a scalar count is no one instruction, by shifts, masks and adds
        // (`swar_count`).
        if (op == O_CLZ || op == O_POPCNT || op == O_BSWAP) && !self.vone {
            if !is_int(t.ty) || t.ty == T_I128 || !self.lane_size(t.ty, ptr) {
                return 0;
            }
            let eb = type_bytes(t.ty, ptr);
            let native = (self.vbits >> bit_shift(op) & eb) != 0;
            // A count of leading zeros of 1- or 2-byte lanes by the bits below the top one set, then their count
            // (`smear_clz`), where the registers count bits (wasm32: 5 and 2 times faster than the scalar
            // loop; 4-byte lanes 1.3 times slower).
            let smear = op == O_CLZ && eb <= 2 && self.vops != 0 && (self.vbits >> 8 & eb) != 0;
            if !native && !smear && (op != O_POPCNT || eb > 1 && self.vpopcnt && !self.vtbl) {
                return 0;
            }
            return self.lane_operands(b, u, t, true);
        }
        let float_op = op >= O_FADD && op <= O_FNEG || op == O_FSQRT;
        if !(is_int(t.ty) && t.ty != T_I128 && int_op || is_float(t.ty) && float_op) || !self.lane_size(t.ty, ptr) {
            return 0;
        }
        // No 64-bit lane multiply in the vector units of the targets: but by a constant, as shifts and an add
        // or a subtraction (`mul_split`) or of 32-bit lanes' partial products (`mul_by_halves`).
        if op == O_MUL && type_bytes(t.ty, ptr) == 8 && !self.vone && !(is_const(b, t.b) && (mul_split(
            raw_const(b, t.b),
        ).2 != 0 || (self.vmulh & 4) != 0)) {
            return 0;
        }
        let k = self.lane_operands(b, u, t, op == O_NEG || op == O_NOT || op == O_FNEG || op == O_FSQRT || mark);
        if k != 0 && !self.vone && (t.a == self.viv || t.b == self.viv) {
            self.vctr = true;
        }
        return k;
    }

    // The kind of lane operation `t` of body `u` (`unary`: one operand): a mask for a comparison, else a lane
    // value, when an operand is a lane value or an invariant load and each is one of those or from outside
    // the loop (an operation of invariant loads computes on their splats); else 0.
    const fn lane_operands(self: &Self, b: &Body, u: u32, t: Inst, unary: bool) u8 {
        let ka = self.ctr_kind(b, u, t, t.a);
        let kb = if unary {
            0u8
        } else {
            self.ctr_kind(b, u, t, t.b)
        };
        let la = ka == VK_LANE;
        let lb = kb == VK_LANE;
        let oa = la || ka == VK_INV || !self.defined_in(t.a);
        let ob = unary || lb || kb == VK_INV || !self.defined_in(t.b);
        return if !((la || lb || ka == VK_INV || kb == VK_INV) && oa && ob) {
            0
        } else if t.op == O_ICMP || t.op == O_FCMP {
            VK_MASK
        } else {
            VK_LANE
        };
    }

    // The kind of operand `v` of lane operation `t` of body `u` (`kind`): a lane value for the counter, of
    // `t`'s type or compared (`vector_ctr` makes its lanes), in vectors; a pointer-wide one not in a sum or
    // difference, which computes an index (it addresses and bounds elements as consecutive ones).
    const fn ctr_kind(self: &Self, b: &Body, u: u32, t: Inst, v: Value) u8 {
        let ty = ast::pick(t.op == O_ICMP, b.type_of(v), t.ty);
        if !self.vone && v == self.viv && v != VNONE && b.type_of(v) == ty && (type_bytes(ty, 8) < self.vptr || t.op != O_ADD && t.op != O_SUB) {
            return VK_LANE;
        }
        return self.kind(b, u, v);
    }

    // Whether scalar type `ty` has the plan's lane size, setting it when unset. Scalar copies mix lane
    // sizes; vectors do when the target converts them in registers (`vops`), the widest lane at most twice
    // the narrowest, or 8 times with registers of at most 32 bytes (`plan_lanes`).
    const fn lane_size(self: &mut Self, ty: u8, ptr: u32) bool {
        let n = type_bytes(ty, ptr);
        if n == 0 || n > 8 {
            return false;
        }
        if self.vsz == 0 {
            self.vsz = n;
            self.vmin = n;
        }
        if self.vsz == n && self.vmin == n || self.vone {
            return true;
        }
        let lo = self.vmin.min(n);
        let hi = self.vsz.max(n);
        if self.vops == 0 || hi > 8 * lo || hi > 2 * lo && self.vmax > 32 {
            return false;
        }
        self.vmin = lo;
        self.vsz = hi;
        return true;
    }

    // The idioms of body `u` of loop `h` the plan computes at the narrow lanes, when the target computes
    // them in registers (`vsat`, `vabsd`): per root its idiom and narrow operands (`vid`, `vida`, `vidb`,
    // `vidk`), and the instructions only the idiom reads VK_IDI.
    fn idioms(self: &mut Self, b: &Body, h: u32, u: u32) {
        let ub = b.blocks[u as usize];
        for i in ub.start..ub.start + ub.len - 1 {
            let t = b.insts[i as usize];
            if t.op == O_MUL && is_int(t.ty) && type_bytes(t.ty, 8) <= 8 {
                let _ = self.mul_wide(b, u, i, t);
                continue;
            }
            if t.op != O_SELECT || !is_int(t.ty) || type_bytes(t.ty, 8) > 8 {
                continue;
            }
            // The condition an overflow flag of a checked operation of the body, or a value of the body.
            if (t.a & VFLAG) != 0 {
                let _ = self.sat_ovf(b, u, i, t);
            } else if self.in_body(b, u, t.a) && !self.sat_sum(b, u, i, t) {
                let _ = self.abs_diff(b, h, u, i, t);
            }
        }
    }

    // Whether select `t` (instruction `i` of body `u`) is a checked sum or difference saturated on its flag:
    // `select(ovf, k, r)` of `r, ovf = addo/subo a, b`, `k` the unsigned bound (all ones for a sum, 0 for a
    // difference) or, signed, `select(b >s 0, MAX, MIN)` for a sum and `select(b >s 0, MIN, MAX)` for a
    // difference (the comparison's sides or the select's swapped alike; `>=` the same, as `b` is not 0 on an
    // overflow); the parts read by the idiom alone: `SIMD_SAT_ADD`, `SIMD_SAT_SUB` of the lanes. Sets the
    // root's entries.
    fn sat_ovf(self: &mut Self, b: &Body, u: u32, i: u32, t: Inst) bool {
        let n = type_bytes(t.ty, 8);
        if (self.vsat & n as u8) == 0 || (t.a & VFLAG) == 0 || t.c != (t.a & ~VFLAG) || !self.in_body(b, u, t.c) {
            return false;
        }
        let o = b.insts[t.c as usize];
        let sg = (o.aux & OV_SIGNED) != 0;
        if o.op != O_ADDO && o.op != O_SUBO || o.ty != t.ty {
            return false;
        }
        let add = o.op == O_ADDO;
        let top = mask_of(8 * n);
        let min = 1u64 << (8 * n - 1) as u64;
        let mut parts = Vector::<Value>::with_capacity(4);
        parts.push(t.a);
        parts.push(t.c);
        if !sg {
            if !is_const(b, t.b) || (raw_const(b, t.b) & top) != ast::pick(add, top, 0) {
                return false;
            }
        } else {
            // The bound by the sign of `b`: MAX where `b >s 0` for a sum, MIN for a difference.
            if (t.b & (VPARAM | VFLAG)) != 0 || !self.in_body(b, u, t.b) {
                return false;
            }
            let m = b.insts[t.b as usize];
            let want = ast::pick(add, min - 1, min);
            // Or `(b >>s w - 1) ^ MAX` for a sum, `^ MIN` for a difference: MAX or MIN by `b`'s sign.
            if m.op == O_XOR {
                let (sh, k) = ast::pick(is_const(b, m.b), (m.a, m.b), (m.b, m.a));
                if !is_const(b, k) || (raw_const(b, k) & top) != want || (sh & (VPARAM | VFLAG)) != 0 || !self.in_body(
                    b,
                    u,
                    sh,
                ) {
                    return false;
                }
                let st = b.insts[sh as usize];
                if st.op != O_ASHR || st.a != o.b || !is_const(b, st.b) || raw_const(b, st.b) != (8 * n - 1) as u64 || self.reads(
                    b,
                    u,
                    t.b,
                ) != 1 || self.reads(b, u, sh) != 1 {
                    return false;
                }
                parts.push(t.b);
                parts.push(sh);
            } else if m.op != O_SELECT || (m.a & (VPARAM | VFLAG)) != 0 || !self.in_body(b, u, m.a) || !is_const(b, m.b) || !is_const(
                b,
                m.c,
            ) {
                return false;
            }
        }
        if sg && b.insts[t.b as usize].op == O_SELECT {
            let m = b.insts[t.b as usize];
            let c = b.insts[m.a as usize];
            let (rel, other) = if c.a == o.b && is_const(b, c.b) && (raw_const(b, c.b) & top) == 0 {
                (c.aux, c.a)
            } else if c.b == o.b && is_const(b, c.a) && (raw_const(b, c.a) & top) == 0 {
                (mirror(c.aux), c.b)
            } else {
                (NONE16, VNONE)
            };
            let pos = rel == C_SGT || rel == C_SGE;
            let neg = rel == C_SLT || rel == C_SLE;
            let (kp, kn) = if pos {
                (raw_const(b, m.b) & top, raw_const(b, m.c) & top)
            } else {
                (raw_const(b, m.c) & top, raw_const(b, m.b) & top)
            };
            let want = ast::pick(add, min - 1, min);
            if c.op != O_ICMP || other == VNONE || !pos && !neg || kp != want || kn != ast::pick(add, min, min - 1) || self.reads(
                b,
                u,
                t.b,
            ) != 1 || self.reads(b, u, m.a) != 1 {
                return false;
            }
            parts.push(t.b);
            parts.push(m.a);
        }
        if self.reads(b, u, t.c) != 1 || self.reads(b, u, t.a) != 1 || !self.lane_operand(b, u, o.a) || !self.lane_operand(
            b,
            u,
            o.b,
        ) {
            return false;
        }
        let x = (i - b.blocks[u as usize].start) as usize;
        self.vid[x] = if !sg && add {
            ID_SAT
        } else if !sg {
            ID_SATU_SUB
        } else if add {
            ID_SATS_ADD
        } else {
            ID_SATS_SUB
        };
        self.vida[x] = o.a;
        self.vidb[x] = o.b;
        self.vidk[x] = 0;
        self.idiom_parts(b, u, parts[0..parts.len()]);
        return true;
    }

    // Whether `v` may be an idiom's lane operand: a value of the body or one from before the loop (a
    // splat), not a constant (`vidiom` splats only a missing operand's `vidk`).
    const fn lane_operand(self: &Self, b: &Body, u: u32, v: Value) bool {
        return v != VNONE && (v & VFLAG) == 0 && (self.in_body(b, u, v) || !self.defined_in(v)) && !is_const(b, v);
    }

    // Whether select `t` (instruction `i` of body `u`) is the saturating sum of `w`-bit `a` and `b`:
    // `select(s >u 2^w - 1, -1, trunc(s))` (or `s >=u 2^w`; the sides swapped for the opposite test), `s` the
    // sum of `a` and `b` zero-extended (`b` also a constant below `2^w`), the truncation also the `w`-bit sum
    // of `a` and `b` (`lir::opt` narrows it); the sum, the test, the truncation and the extensions read by the
    // idiom alone: `SIMD_SAT_ADD` of the lanes. Sets the root's entries.
    fn sat_sum(self: &mut Self, b: &Body, u: u32, i: u32, t: Inst) bool {
        let n = type_bytes(t.ty, 8);
        let top = mask_of(8 * n);
        let c = b.insts[t.a as usize];
        if (self.vsat & n as u8) == 0 || c.op != O_ICMP {
            return false;
        }
        let (sv, kc, rel) = if is_const(b, c.b) {
            (c.a, raw_const(b, c.b), c.aux)
        } else if is_const(b, c.a) {
            (c.b, raw_const(b, c.a), mirror(c.aux))
        } else {
            return false;
        };
        let over = rel == C_UGT && kc == top || rel == C_UGE && kc == top + 1;
        let under = rel == C_ULE && kc == top || rel == C_ULT && kc == top + 1;
        let (sat, tr) = if over {
            (t.b, t.c)
        } else if under {
            (t.c, t.b)
        } else {
            return false;
        };
        if !is_const(b, sat) || (raw_const(b, sat) & top) != top || !self.in_body(b, u, tr) || !self.in_body(b, u, sv) {
            return false;
        }
        let trt = b.insts[tr as usize];
        let st = b.insts[sv as usize];
        if st.op != O_ADD || !is_int(st.ty) || type_bytes(st.ty, 8) <= n || type_bytes(st.ty, 8) > 8 {
            return false;
        }
        let (oka, xa, ka) = self.narrow_of(b, u, st.a, t.ty, top);
        let (okb, xb, kb) = self.narrow_of(b, u, st.b, t.ty, top);
        let trunc = trt.op == O_TRUNC && trt.a == sv;
        let narrow = trt.op == O_ADD && trt.ty == t.ty && (same_lane(b, trt.a, xa, ka, top) && same_lane(
            b,
            trt.b,
            xb,
            kb,
            top,
        ) || same_lane(b, trt.a, xb, kb, top) && same_lane(b, trt.b, xa, ka, top));
        if !oka || !okb || xa == VNONE && xb == VNONE || !trunc && !narrow || self.reads(b, u, sv) != 1 + trunc as u32 || self.reads(
            b,
            u,
            t.a,
        ) != 1 || self.reads(b, u, tr) != 1 {
            return false;
        }
        let x = (i - b.blocks[u as usize].start) as usize;
        self.vid[x] = ID_SAT;
        // A constant operand second.
        self.vida[x] = ast::pick(xa == VNONE, xb, xa);
        self.vidb[x] = ast::pick(xa == VNONE, xa, xb);
        self.vidk[x] = ast::pick(xa == VNONE, ka, kb);
        let parts = [t.a, tr, sv, st.a, st.b];
        self.idiom_parts(b, u, parts[0..5]);
        return true;
    }

    // `v`, an operand of a sum of `ty` lanes widened (`sat_sum`) read only there, as such a lane: (true, x,
    // 0) for `zext(x)` of an `x` of `ty`, (true, VNONE, k) for a constant `k` at most `top`; else false.
    fn narrow_of(self: &mut Self, b: &Body, u: u32, v: Value, ty: u8, top: u64) (bool, Value, u64) {
        if is_const(b, v) {
            let k = raw_const(b, v) & mask_of(type_bits(b.type_of(v), 8));
            return (k <= top, VNONE, k);
        }
        if (v & (VPARAM | VFLAG)) != 0 || v == VNONE {
            return (false, VNONE, 0u64);
        }
        let t = b.insts[v as usize];
        let ok = t.op == O_ZEXT && b.type_of(t.a) == ty && (!self.in_body(b, u, v) || self.reads(b, u, v) == 1);
        return (ok, t.a, 0u64);
    }

    // Whether select `t` (instruction `i` of body `u` of loop `h`) is the absolute difference of `w`-bit `a`
    // and `b`: `select(d <s 0, -d, d)` (or `d >s -1`, `d >=s 0` with the sides swapped), `-d` a negation or `0
    // - d`, `d` the difference of `a` and `b` both zero- or both sign-extended, read by the idiom alone; its
    // value, at most `2^w - 1`, read only by truncations to `w` bits and by sums of a header parameter that
    // widen it (`widening`): `SIMD_ABS_DIFF` of the lanes. Sets the root's entries.
    fn abs_diff(self: &mut Self, b: &Body, h: u32, u: u32, i: u32, t: Inst) bool {
        let m = type_bytes(t.ty, 8);
        let neg1 = mask_of(8 * m);
        let c = b.insts[t.a as usize];
        if c.op != O_ICMP {
            return false;
        }
        let (d, kc, rel) = if is_const(b, c.b) {
            (c.a, raw_const(b, c.b) & neg1, c.aux)
        } else if is_const(b, c.a) {
            (c.b, raw_const(b, c.a) & neg1, mirror(c.aux))
        } else {
            return false;
        };
        let below = rel == C_SLT && kc == 0 || rel == C_SLE && kc == neg1;
        let above = rel == C_SGT && kc == neg1 || rel == C_SGE && kc == 0;
        let (ng, ps) = if below {
            (t.b, t.c)
        } else if above {
            (t.c, t.b)
        } else {
            return false;
        };
        if ps != d || !self.in_body(b, u, ng) || !self.in_body(b, u, d) {
            return false;
        }
        let nt = b.insts[ng as usize];
        let dt = b.insts[d as usize];
        let swapped = dt.op == O_SUB && nt.op == O_SUB && nt.ty == t.ty && nt.a == dt.b && nt.b == dt.a;
        let negated = swapped || nt.op == O_SUB && nt.b == d && is_const(b, nt.a) && (raw_const(b, nt.a) & neg1) == 0 || nt.op == O_NEG && nt.a == d;
        if !negated || dt.op != O_SUB || dt.ty != t.ty || (dt.a & (VPARAM | VFLAG)) != 0 || (dt.b & (VPARAM | VFLAG)) != 0 || dt.a == dt.b || dt.a == VNONE || dt.b == VNONE {
            return false;
        }
        let ea = b.insts[dt.a as usize];
        let eb = b.insts[dt.b as usize];
        if ea.op != O_ZEXT && ea.op != O_SEXT || eb.op != ea.op {
            return false;
        }
        let ty = b.type_of(ea.a);
        let n = type_bytes(ty, 8);
        if b.type_of(eb.a) != ty || !is_int(ty) || n >= m || (self.vabsd & n as u8) == 0 {
            return false;
        }
        let want_e = ast::pick(swapped, 2u32, 1u32);
        let want_d = ast::pick(swapped, 2u32, 3u32);
        if self.in_body(b, u, dt.a) && self.reads(b, u, dt.a) != want_e || self.in_body(b, u, dt.b) && self.reads(
            b,
            u,
            dt.b,
        ) != want_e {
            return false;
        }
        if self.reads(b, u, d) != want_d || self.reads(b, u, ng) != 1 || self.reads(b, u, t.a) != 1 {
            return false;
        }
        // The readers: truncations to `w` bits, sums of a header parameter the target widens.
        let ub = b.blocks[u as usize];
        let hb = b.blocks[h as usize];
        for j in ub.start..ub.start + ub.len {
            let r = b.insts[j as usize];
            self.outside_uses(b, r);
            if !self.uses.contains(&i) {
                continue;
            }
            let pa = ast::pick(r.a == i, r.b, r.a);
            let hp = (pa & VPARAM) != 0 && (pa & ~VPARAM) >= hb.param_start && (pa & ~VPARAM) < hb.param_start + hb.param_len as u32;
            if r.op == O_TRUNC && r.ty == ty {
                continue;
            }
            if r.op != O_ADD || r.a == r.b || !hp || self.wide_lanes(n, m) == 0 {
                return false;
            }
        }
        let x = (i - ub.start) as usize;
        self.vid[x] = ast::pick(ea.op == O_SEXT, ID_ABSDS, ID_ABSD);
        self.vida[x] = ea.a;
        self.vidb[x] = eb.a;
        let parts = [t.a, ng, d, dt.a, dt.b];
        self.idiom_parts(b, u, parts[0..5]);
        // The truncations of the root are its narrow lanes.
        for j in ub.start..ub.start + ub.len - 1 {
            let r = b.insts[j as usize];
            if r.op == O_TRUNC && r.a == i {
                self.vk[(j - ub.start) as usize] = VK_TLANE;
            }
        }
        return true;
    }

    // Whether product `t` (instruction `i` of body `u`) multiplies two zero-extended or two sign-extended
    // values of one integer type at most half its width, or one such value and a constant whose narrow bits
    // extend to it, where the target computes their lanes' widening product (`vmulw`): `O_VMULW` of the
    // narrow lanes. A narrow value is one of the body but a header parameter, or one from before the loop;
    // an extension in the body that only the product reads is the idiom's part. Sets the root's entries.
    fn mul_wide(self: &mut Self, b: &Body, u: u32, i: u32, t: Inst) bool {
        let m = type_bytes(t.ty, 8);
        let ops = [t.a, t.b];
        let mut nar = [VNONE, VNONE];
        let mut op: u8 = 0;
        let mut nt = T_NONE;
        for k in 0..2usize {
            let v = unsafe ops[k];
            if is_const(b, v) {
                continue;
            }
            if (v & (VPARAM | VFLAG)) != 0 || v == VNONE {
                return false;
            }
            let e = b.insts[v as usize];
            let x = e.a;
            if e.op != O_SEXT && e.op != O_ZEXT || op != 0 && e.op != op || nt != T_NONE && b.type_of(x) != nt || (x & VFLAG) != 0 || x == VNONE {
                return false;
            }
            if !self.in_body(b, u, x) && self.defined_in(x) {
                return false;
            }
            op = e.op;
            nt = b.type_of(x);
            unsafe {
                nar[k] = x;
            }
        }
        let n = type_bytes(nt, 8);
        // A product the target computes only as part of a dot product is one when a sum takes it (`widening`,
        // `idiom_class`).
        let sh = ast::pick(op == O_SEXT, 8u32, 0u32);
        if op == 0 || !is_int(nt) || 2 * n > m || ((self.vmulw | self.vdot) >> sh & n as u16) == 0 {
            return false;
        }
        // A constant operand second, its narrow bits: they extend to it.
        let mut kn: u64 = 0;
        if nar[0] == VNONE || nar[1] == VNONE {
            let c = ast::pick(nar[0] == VNONE, t.a, t.b);
            let wm = mask_of(8 * m);
            let k = raw_const(b, c) & wm;
            kn = k & mask_of(8 * n);
            let back = ast::pick(op == O_SEXT, sign_extend(kn, 8 * n) as u64 & wm, kn);
            if back != k {
                return false;
            }
        }
        let x = (i - b.blocks[u as usize].start) as usize;
        self.vid[x] = ast::pick(op == O_SEXT, ID_MULWS, ID_MULW);
        self.vida[x] = ast::pick(nar[0] == VNONE, nar[1], nar[0]);
        self.vidb[x] = ast::pick(nar[0] == VNONE, VNONE, nar[1]);
        self.vidk[x] = kn;
        // The extensions only the product reads.
        let mut parts = Vector::<Value>::with_capacity(2);
        let uses = ast::pick(t.a == t.b, 2u32, 1u32);
        for k in 0..2usize {
            let v = unsafe ops[k];
            if !parts.contains(&v) && self.in_body(b, u, v) && self.reads(b, u, v) == uses {
                parts.push(v);
            }
        }
        self.idiom_parts(b, u, &parts);
        return true;
    }

    // Each of `vs` that body `u` defines: VK_IDI (an idiom's part).
    const fn idiom_parts(self: &mut Self, b: &Body, u: u32, vs: []Value) {
        self.vtried = true;
        for k in 0..vs.len() {
            if self.in_body(b, u, vs[k]) {
                self.vk[(vs[k] - b.blocks[u as usize].start) as usize] = VK_IDI;
            }
        }
    }

    // The kind of idiom root `x` of body `u` (`idioms`): a lane value of its narrow lanes when an operand is
    // one and each is one, an invariant load, a constant or from outside the loop; else 0.
    const fn idiom_class(self: &mut Self, b: &Body, ptr: u32, u: u32, x: u32) u8 {
        let ops = [self.vida[x as usize], self.vidb[x as usize]];
        let mut lane = false;
        for k in 0..2usize {
            let v = unsafe ops[k];
            let kv = self.kind(b, u, v);
            if v != VNONE && kv != VK_LANE && kv != VK_INV && self.defined_in(v) {
                return 0;
            }
            lane = lane || kv == VK_LANE;
        }
        let nt = b.type_of(ops[0]);
        let id = self.vid[x as usize];
        if id == ID_MULW || id == ID_MULWS {
            // The narrow lanes, their products' and the root's; a product the target computes only in a dot
            // product, which a sum does not take, not at all.
            let rt = b.insts[(b.blocks[u as usize].start + x) as usize].ty;
            let pt = int_type(2 * type_bytes(nt, 8));
            let mulw = (self.vmulw >> ast::pick(id == ID_MULWS, 8u32, 0u32) & type_bytes(nt, 8) as u16) != 0;
            return ast::pick(
                mulw && lane && self.lane_size(nt, ptr) && self.lane_size(pt, ptr) && self.lane_size(rt, ptr),
                VK_LANE,
                0u8,
            );
        }
        return ast::pick(lane && self.lane_size(nt, ptr), VK_LANE, 0u8);
    }

    // The accumulator lane bytes, at least `m`, of a widening sum of lanes of `n` bytes the target computes
    // in registers (`vsumw`, the narrowest); 0 for none.
    const fn wide_lanes(self: &Self, n: u32, m: u32) u32 {
        let mut a = m;
        // Each step doubles the lanes' bytes, up to 8.
        while a <= 8 {
            if a > n && (self.vsumw & sumw_bit(n, a)) != 0 {
                return a;
            }
            a *= 2;
        }
        return 0;
    }

    // Reduction update `at` (an integer `add` of header parameter `pv` of type `ty`, body `u`) as a sum of a
    // narrower value zero-extended (`zext(x)` that only it reads, or an absolute difference, `idioms`) the
    // target widens in registers: (the accumulators' lane bytes, the narrow value, its lane bytes). An `add`
    // of flags' 0 or 1 (`count_bytes`), or its difference from `pv`, is a count on every target
    // (`count_red`): (the lane bytes of its mask, the value, those bytes). (0, VNONE, 0) when neither.
    fn widening(self: &mut Self, b: &Body, u: u32, at: Inst, pv: Value, ty: u8) (u32, Value, u32) {
        self.vdot_at = 0;
        let o = ast::pick(at.a == pv, at.b, at.a);
        if !self.in_body(b, u, o) {
            return (0u32, VNONE, 0u32);
        }
        let ub = b.blocks[u as usize];
        let x = (o - ub.start) as usize;
        let n = self.count_bytes(b, u, o);
        let mut v = ast::pick(n != 0, o, VNONE);
        // The count computes the links that are no flags. Each step takes a link of the chain.
        for _ in 0..FLAG_DEPTH {
            if v != VNONE {
                let (f, next, _, _, _) = count_link(b, v);
                if f != v {
                    self.vk[(v - ub.start) as usize] = VK_IDI;
                }
                v = next;
            }
        }
        if n != 0 {
            return (n, o, n);
        }
        if at.op != O_ADD || self.vnoid {
            return (0u32, VNONE, 0u32);
        }
        let ot = b.insts[o as usize];
        // A product of two extended narrow values only the sum reads, into 4-byte lanes: a dot product
        // (`O_VDOT`) where the target sums the narrow lanes' products so.
        if (self.vid[x] == ID_MULW || self.vid[x] == ID_MULWS) && self.reads(b, u, o) == 1 && type_bytes(ty, 8) == 4 {
            let n = type_bytes(b.type_of(self.vida[x]), 8);
            if n < 4 && (self.vdot >> ast::pick(self.vid[x] == ID_MULWS, 8u32, 0u32) & n as u16) != 0 {
                self.vk[x] = VK_IDI;
                self.vtried = true;
                self.vdot_at = x as u32 + 1;
                return (4u32, self.vida[x], n);
            }
        }
        let (y, nt) = if self.vid[x] == ID_ABSD || self.vid[x] == ID_ABSDS {
            (o, b.type_of(self.vida[x]))
        } else if ot.op == O_ZEXT && self.vk[x] == 0 && self.reads(b, u, o) == 1 {
            (ot.a, b.type_of(ot.a))
        } else {
            return (0u32, VNONE, 0u32);
        };
        if !is_int(nt) {
            return (0u32, VNONE, 0u32);
        }
        let wa = self.wide_lanes(type_bytes(nt, 8), type_bytes(ty, 8));
        if wa == 0 {
            return (0u32, VNONE, 0u32);
        }
        if y != o {
            self.vk[x] = VK_IDI;
        }
        self.vtried = true;
        return (wa, y, type_bytes(nt, 8));
    }

    // The lane bytes of the mask of `o` of body `u` as a count, a value of flags (`flag_bytes`) that is 0 or
    // one unit, 1 or -1: its first flag's. `o` is a chain of at most FLAG_DEPTH links of one unit
    // (`count_link`), each but a flag read by the link before it alone (the first by the sum) and no part
    // of an idiom. 0 when `o` is no such value.
    fn count_bytes(self: &mut Self, b: &Body, u: u32, o: Value) u32 {
        let mut v = o;
        let mut n: u32 = 0;
        let mut unit: i32 = 0;
        // Each step takes a link of the chain.
        for _ in 0..FLAG_DEPTH {
            if !self.in_body(b, u, v) {
                return 0;
            }
            let (f, next, _, _, k) = count_link(b, v);
            let fb = self.flag_bytes(b, u, f, FLAG_DEPTH);
            if fb == 0 || k * unit < 0 || f != v && (self.vk[(v - b.blocks[u as usize].start) as usize] != 0 || self.reads(
                b,
                u,
                v,
            ) != 1) {
                return 0;
            }
            n = ast::pick(n == 0, fb, n);
            unit = ast::pick(k != 0, k, unit);
            if next == VNONE {
                return n;
            }
            v = next;
        }
        return 0;
    }

    // Copy `c` of the mask of count `o` of body `u` (`count_bytes`), of type `vt`, at location `l`: each
    // link's flag's mask, negated where the link takes it so, combined with the mask of the links after it.
    fn count_mask(self: &mut Self, b: &mut Body, u: u32, c: u32, o: Value, vt: u8, l: u32) Value {
        let (f, next, inv, any, _) = count_link(b, o);
        let fv = self.vval(b, u, c, f);
        let mut m = self.vmask(b, fv, vt, l);
        if inv {
            m = self.vi(b, Inst { op: O_NOT, ty: vt, aux: 0, a: m, b: VNONE, c: VNONE }, l);
        }
        if next == VNONE {
            return m;
        }
        let r = self.count_mask(b, u, c, next, vt, l);
        return self.vi(b, Inst { op: ast::pick(any, O_OR, O_AND), ty: vt, aux: 0, a: m, b: r, c: 0 }, l);
    }

    // The lane bytes of the mask of the flag on which select `a`, the next value of integer header parameter
    // `pv` of body `u`, takes `pv` plus or minus 1, else `pv`: a count (`count_red`, `count_how`), when the
    // select alone reads that step and the two alone read `pv`. 0 when `a` is no such select.
    fn cond_count(self: &mut Self, b: &Body, u: u32, pv: Value, a: u32) u32 {
        let s = b.insts[a as usize];
        let w = ast::pick(s.b == pv, s.c, s.b);
        if s.b == pv == (s.c == pv) || !self.in_body(b, u, w) || !is_int(s.ty) || s.ty == T_I128 {
            return 0;
        }
        let t = b.insts[w as usize];
        if t.op != O_ADD && t.op != O_SUB {
            return 0;
        }
        let k = count_unit(b, t.b, type_bits(s.ty, 8));
        if t.a != pv || k != 1 && k != -1 || self.reads(b, u, pv) != 2 || self.reads(b, u, w) != 1 || self.reads(
            b,
            u,
            a,
        ) != 1 {
            return 0;
        }
        return self.flag_bytes(b, u, s.a, FLAG_DEPTH);
    }

    // How count `r` reads its mask: (negated, when its select steps the sum where the flag is 0; taken from
    // the sum, when its update subtracts the unit 1 or adds the unit -1, `count_link`).
    const fn count_how(self: &Self, b: &Body, r: u32) (bool, bool) {
        let up = b.insts[self.vrup[r as usize] as usize];
        let w = self.vcw[r as usize];
        if w != VNONE {
            let t = b.insts[w as usize];
            let down = count_unit(b, t.b, type_bits(t.ty, 8)) < 0;
            return (up.b == self.vred[r as usize], t.op == O_SUB != down);
        }
        let mut v = self.vrn[r as usize];
        let mut unit: i32 = 0;
        // Each step takes a link of the chain.
        for _ in 0..FLAG_DEPTH {
            if v != VNONE {
                let (_, next, _, _, k) = count_link(b, v);
                unit = ast::pick(k != 0, k, unit);
                v = next;
            }
        }
        let down = unit < 0;
        return (false, up.op == O_SUB != down);
    }

    // The lane bytes of the mask of flag `v` of body `u`: a comparison's operands' bytes; of an `and` or `or`
    // of two flags the first's, whose mask type the vector operation takes (`vbody`). 0 when `v` is no flag
    // `depth` operations deep.
    const fn flag_bytes(self: &Self, b: &Body, u: u32, v: Value, depth: u32) u32 {
        if !self.in_body(b, u, v) {
            return 0;
        }
        let t = b.insts[v as usize];
        if t.op == O_ICMP || t.op == O_FCMP {
            return type_bytes(b.type_of(t.a), 8);
        }
        if depth == 0 {
            return 0;
        }
        if t.op == O_XOR {
            if is_const(b, t.b) && (raw_const(b, t.b) & 0xFF) == 1 {
                return self.flag_bytes(b, u, t.a, depth - 1);
            }
            if is_const(b, t.a) && (raw_const(b, t.a) & 0xFF) == 1 {
                return self.flag_bytes(b, u, t.b, depth - 1);
            }
        }
        if t.op != O_AND && t.op != O_OR && t.op != O_XOR || self.flag_bytes(b, u, t.b, depth - 1) == 0 {
            return 0;
        }
        return self.flag_bytes(b, u, t.a, depth - 1);
    }

    // Whether reduction `r` is a count (`widening`): each of its accumulators the sum of its flag's masks, in
    // each lane the count negated, which holds no more masks than the lane's greatest value (`lane_cap`).
    const fn count_red(self: &Self, r: u32) bool {
        return self.vwa[r as usize] != 0 && self.vwa[r as usize] == self.vwn[r as usize];
    }

    // The type of reduction `r`'s accumulators: its lanes' vector (a scalar when ordered), or for a widening
    // sum the narrow vector's bytes in lanes of `vwa` bytes.
    const fn acc_ty(self: &Self, b: &Body, r: u32) u8 {
        let rt = b.params[(self.vred[r as usize] & ~VPARAM) as usize];
        let wa = self.vwa[r as usize];
        if wa != 0 {
            return vec_type(int_type(wa), self.vlanes * self.vwn[r as usize] / wa);
        }
        return ast::pick(self.vord[r as usize], rt, self.lane_ty(rt));
    }

    // Copy `c` of idiom root `x` of body `u` (`idioms`) at location `l`: the vector operation of its narrow
    // operands' lanes.
    fn vidiom(self: &mut Self, b: &mut Body, u: u32, c: u32, x: u32, l: u32) Value {
        let id = self.vid[x as usize];
        let nt = b.type_of(self.vida[x as usize]);
        let vt = vec_type(nt, self.vlanes);
        let mut ops = [VNONE, VNONE];
        let vs = [self.vida[x as usize], self.vidb[x as usize]];
        for k in 0..2usize {
            let v = unsafe vs[k];
            let o = if v == VNONE {
                self.vsplat_const(b, vt, self.vidk[x as usize], l)
            } else {
                self.vval(b, u, c, v)
            };
            unsafe {
                ops[k] = o;
            }
        }
        if id == ID_MULW || id == ID_MULWS {
            // The products at twice the narrow width, extended to the root's.
            let sg = id == ID_MULWS;
            let rt = vec_type(b.insts[(b.blocks[u as usize].start + x) as usize].ty, self.vlanes);
            let pt = vec_type(int_type(2 * type_bytes(nt, 8)), self.vlanes);
            let p = self.vi(
                b,
                Inst { op: O_VMULW, ty: pt, aux: ast::pick(sg, MULW_SIGNED, 0u16), a: ops[0], b: ops[1], c: VNONE },
                l,
            );
            if pt == rt {
                return p;
            }
            return self.vconv(
                b,
                Inst { op: ast::pick(sg, O_SEXT, O_ZEXT), ty: rt, aux: 0, a: p, b: VNONE, c: VNONE },
                l,
            );
        }
        let rule = if id == ID_SAT || id == ID_SATS_ADD {
            core::SIMD_SAT_ADD
        } else if id == ID_SATU_SUB || id == ID_SATS_SUB {
            core::SIMD_SAT_SUB
        } else {
            core::SIMD_ABS_DIFF
        };
        let code = (core::OP_SIMD + rule as u32) as u16 | ast::pick(
            id == ID_ABSDS || id == ID_SATS_ADD || id == ID_SATS_SUB,
            VOP_SIGNED,
            0u16,
        );
        let at = b.pool_list(ops[0..2]);
        return self.vi(b, Inst { op: O_VOP, ty: vt, aux: code, a: at, b: 2, c: VNONE }, l);
    }

    // The plan's kind of value `v` defined in body `u` (0: none or outside it); a truncation of an absolute
    // difference (VK_TLANE) a lane value.
    const fn kind(self: &Self, b: &Body, u: u32, v: Value) u8 {
        if self.vone && v == self.viv || self.vivp.contains(&v) || self.vfop.contains(&v) || v == self.vstep && v != VNONE {
            return VK_LANE;
        }
        if !self.in_body(b, u, v) {
            return 0;
        }
        let k = self.vk[(v - b.blocks[u as usize].start) as usize];
        return ast::pick(k == VK_TLANE, VK_LANE, k);
    }

    // Whether `v` is an instruction's value of block `u`.
    const fn in_body(self: &Self, b: &Body, u: u32, v: Value) bool {
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let ub = b.blocks[u as usize];
        return v >= ub.start && v < ub.start + ub.len;
    }

    // Whether the counter of loop body `u` feeds nothing but its step and the exit test, and its stepped
    // value nothing but the back edge (no lanes, `vstep`): the vector loop may then count its steps down to 0.
    fn counter_free(self: &mut Self, b: &Body, u: u32) bool {
        if self.vstep != VNONE {
            return false;
        }
        let ub = b.blocks[u as usize];
        let tm = b.insts[(ub.start + ub.len - 1) as usize];
        let test = ast::pick(tm.op == O_BR, tm.a, VNONE);
        for i in ub.start..ub.start + ub.len - 1 {
            if self.vk[(i - ub.start) as usize] == VK_STEP || self.vk[(i - ub.start) as usize] == VK_ASSUME || b.insts[i as usize].op == O_ASSUME || i == test {
                continue;
            }
            self.outside_uses(b, b.insts[i as usize]);
            for q in 0..self.uses.len() {
                if self.uses[q] == self.viv {
                    return false;
                }
            }
        }
        return true;
    }

    // The reads of value `v` in block `u`, its edges' arguments included.
    fn reads(self: &mut Self, b: &Body, u: u32, v: Value) u32 {
        let ub = b.blocks[u as usize];
        let mut n: u32 = 0;
        for i in ub.start..ub.start + ub.len {
            let ti = b.insts[i as usize];
            if ti.op == O_ASSUME || u == self.latch && i < ub.start + ub.len - 1 && self.vk.len() == ub.len as usize && self.vk[(i - ub.start) as usize] == VK_ASSUME {
                continue;
            }
            self.outside_uses(b, ti);
            for q in 0..self.uses.len() {
                n += (self.uses[q] == v) as u32;
            }
        }
        return n;
    }

    // With an early exit (`vexit`), the arguments `v` is of the edge of body `u`'s branch that leaves.
    const fn exit_reads(self: &Self, b: &Body, u: u32, v: Value) u32 {
        let t = term(b, u);
        if !self.vexit || t.op != O_BR {
            return 0;
        }
        let e = ast::pick(self.inl[b.edge_target(t.b) as usize], t.c, t.b);
        let mut n: u32 = 0;
        for q in 0..b.edge_nargs(e) {
            n += (b.edge_arg(e, q) == v) as u32;
        }
        return n;
    }

    // The pairs of accesses whose ranges the guard checks apart (`vca`, `vcb`): each store and each other
    // access through another base, but those of different alias classes (`cl`: an exclusive parameter's
    // referent and other memory); an access through the same base must be the same element. False when
    // that does not hold, the pairs are too many, or a store is not apart from a load of one place.
    fn vchecks(self: &mut Self, b: &Body, cl: Classes) bool {
        self.vca.truncate(0);
        self.vcb.truncate(0);
        let ub = b.blocks[self.latch as usize];
        // An invariant load, not a constant of the body (`cond_step`'s 0): the vector loop reads it once,
        // when no store writes its place. Through an address from before the loop, that is a check before
        // the loop (`vrange`).
        for x in 0..ub.len {
            let li = ub.start + x;
            if self.vk[x as usize] != VK_INV && self.vk[x as usize] != VK_INVP || b.insts[li as usize].op != O_LOAD {
                continue;
            }
            let is_invp = self.vk[x as usize] == VK_INVP;
            for y in 0..self.vacc.len() {
                if b.insts[self.vacc[y] as usize].op != O_STORE {
                    continue;
                }
                if is_invp && self.vacc[y] < li && !self.apart(cl, li, self.vacc[y]) {
                    return self.no("a store may write the place an invariant load reads", 0);
                }
                if self.apart(cl, li, self.vacc[y]) || self.inv_below(b, li, self.vacc[y]) {
                    continue;
                }
                if self.defined_in(b.insts[li as usize].a) || self.vca.len() == MAX_CHECKS {
                    return self.no("a store may write the place an invariant load reads", 0);
                }
                self.vca.push(self.vacc[y]);
                self.vcb.push(li);
            }
        }
        // A gathered load may read any element: apart from every store. A scattered store may write any
        // element: apart from every other access.
        for x in 0..self.vgat.len() {
            let g = self.vgat[x];
            let sc = b.insts[g as usize].op == O_STORE;
            for y in 0..self.vacc.len() {
                if (sc || b.insts[self.vacc[y] as usize].op == O_STORE) && !self.apart(cl, g, self.vacc[y]) {
                    return self.no("a store may write what a gathered load reads", 0);
                }
            }
            for y in 0..self.vgat.len() {
                if sc && y != x && !self.apart(cl, g, self.vgat[y]) {
                    return self.no("a scattered store may write what another access touches", 0);
                }
            }
        }
        for x in 0..self.vacc.len() {
            let s = b.insts[self.vacc[x] as usize];
            if s.op != O_STORE {
                continue;
            }
            let sa = b.insts[s.a as usize];
            for y in 0..self.vacc.len() {
                if x == y {
                    continue;
                }
                let o = b.insts[self.vacc[y] as usize];
                let oa = b.insts[o.a as usize];
                // Stores of one group write different elements of each iteration's step.
                if o.a == s.a && self.strided_store(b, s) && self.strided_store(b, o) {
                    continue;
                }
                let rs = self.kind(b, self.latch, s.a) == VK_RADDR;
                let ro = self.kind(b, self.latch, o.a) == VK_RADDR;
                if oa.a == sa.a {
                    if rs && ro && oa.b == sa.b {
                        let step_adj = if self.vrev && self.vstep != VNONE {
                            ast::pick(oa.b == self.vstep, -(scale_of(oa) as i64), 0i64) - ast::pick(
                                sa.b == self.vstep,
                                -(scale_of(sa) as i64),
                                0i64,
                            )
                        } else {
                            0i64
                        };
                        let d = (oa.c as i32) as i64 + (o.c as i32) as i64 - (sa.c as i32) as i64 - (s.c as i32) as i64 + step_adj;
                        if oa.aux != sa.aux || d != 0 {
                            return self.no("a store and another access through its base touch different elements", 0);
                        }
                        continue;
                    }
                    if !rs && !ro {
                        // A modulo address touches the elements of another only through the same index.
                        let modulo = self.kind(b, self.latch, s.a) == VK_MADDR || self.kind(b, self.latch, o.a) == VK_MADDR;
                        if modulo && oa.b != sa.b {
                            return self.no("a store and another access through its base touch different elements", 0);
                        }
                        let step_adj = if self.vrev && self.vstep != VNONE {
                            ast::pick(oa.b == self.vstep, -(scale_of(oa) as i64), 0i64) - ast::pick(
                                sa.b == self.vstep,
                                -(scale_of(sa) as i64),
                                0i64,
                            )
                        } else {
                            0i64
                        };
                        let d = (oa.c as i32) as i64 + (o.c as i32) as i64 - (sa.c as i32) as i64 - (s.c as i32) as i64 + step_adj;
                        if oa.aux != sa.aux || d != 0 && !self.distance_ok(b, self.vacc[x], self.vacc[y], d) {
                            return self.no("a store and another access through its base touch different elements", 0);
                        }
                        continue;
                    }
                }
                if self.apart(cl, self.vacc[x], self.vacc[y]) {
                    continue;
                }
                if !self.vrev && self.vqk == 1 && sa.op == O_PTRADD && oa.op == O_PTRADD && sa.c == 0 && oa.c == 0 && s.c == 0 && o.c == 0 && assumed_apart_bases(
                    b,
                    self.vpre,
                    sa.a,
                    oa.a,
                    self.vn,
                    scale_of(sa),
                    scale_of(oa),
                ) {
                    continue;
                }
                // Each pair once.
                let mut seen = false;
                for z in 0..self.vca.len() {
                    seen = seen || self.vca[z] == self.vacc[y] && self.vcb[z] == self.vacc[x] || self.vca[z] == self.vacc[x] && self.vcb[z] == self.vacc[y];
                }
                if seen {
                    continue;
                }
                if self.vca.len() == MAX_CHECKS {
                    return self.no("its accesses need too many overlap checks", 0);
                }
                self.vca.push(self.vacc[x]);
                self.vcb.push(self.vacc[y]);
            }
        }
        return true;
    }

    // Whether instruction `i` (`t`) of body `u` is the counter, or its extension (`VK_XIV`), of a pointer's
    // width modulo a constant (`mod_k`) that only address sums read, as their index (`VK_MIDX`).
    fn mod_index(self: &mut Self, b: &Body, ptr: u32, u: u32, i: u32, t: Inst) bool {
        if t.op != O_UREM && t.op != O_AND || self.vone || self.vrev || type_bytes(t.ty, ptr) != ptr || mod_k(b, t) == 0 {
            return false;
        }
        if t.a != self.viv && self.kind(b, u, t.a) != VK_XIV {
            return false;
        }
        let ub = b.blocks[u as usize];
        for j in ub.start..ub.start + ub.len {
            let r = b.insts[j as usize];
            self.outside_uses(b, r);
            if self.uses.contains(&i) && !(r.op == O_PTRADD && r.b == i && r.a != i) {
                return false;
            }
        }
        return true;
    }

    // The counter's start, a constant from the preheader (at most 32 bits); None when it is not one.
    const fn ctr_start(self: &Self, b: &Body) Option<u32> {
        if self.vpre == NONE {
            return None;
        }
        let pt = term(b, self.vpre);
        if pt.op != O_JMP {
            return None;
        }
        let hb = b.blocks[self.powner[(self.viv & ~VPARAM) as usize] as usize];
        let init = b.edge_arg(pt.a, (self.viv & ~VPARAM) - hb.param_start);
        if !is_const(b, init) || raw_const(b, init) > 0xFFFFFFFF {
            return None;
        }
        return Some(raw_const(b, init) as u32);
    }

    // Whether invariant load `x` reads bytes below every byte store `y` writes: both through one base
    // pointer, the load at a constant offset, the store at `base + i * size + offset` with the counter `i`
    // counting up from a constant `i0` (below `n`, so the address only grows), and the store's first bytes,
    // at `i0`, past the load's last (TSVC s113: `a[i] = a[0] + b[i]` from `i = 1`).
    const fn inv_below(self: &Self, b: &Body, x: u32, y: u32) bool {
        let l = b.insts[x as usize];
        let s = b.insts[y as usize];
        if self.vrev || self.vpre == NONE || (s.a & (VPARAM | VFLAG)) != 0 || (l.a & VFLAG) != 0 || self.vsigned {
            return false;
        }
        let sa = b.insts[s.a as usize];
        if sa.op != O_PTRADD || sa.b != self.viv || scale_of(sa) == 0 {
            return false;
        }
        // The load's base and constant offset.
        let (base, lo) = if (l.a & VPARAM) == 0 && b.insts[l.a as usize].op == O_PTRADD && b.insts[l.a as usize].b == VNONE {
            let la = b.insts[l.a as usize];
            (la.a, (la.c as i32) as i64 + (l.c as i32) as i64)
        } else {
            (l.a, (l.c as i32) as i64)
        };
        if base != sa.a || lo < 0 {
            return false;
        }
        let pt = term(b, self.vpre);
        if pt.op != O_JMP {
            return false;
        }
        let hb = b.blocks[self.powner[(self.viv & ~VPARAM) as usize] as usize];
        let init = b.edge_arg(pt.a, (self.viv & ~VPARAM) - hb.param_start);
        if !is_const(b, init) || raw_const(b, init) > 0xFFFFFFFF {
            return false;
        }
        let first = raw_const(b, init) as i64 * scale_of(sa) as i64 + (sa.c as i32) as i64 + (s.c as i32) as i64;
        return first >= lo + type_bytes(l.ty, self.vptr) as i64;
    }

    // Vector `v` of type `ty`, its lanes in reverse order (a `swizzle` of indexes `lanes - 1` down to 0).
    fn vreverse(self: &mut Self, b: &mut Body, v: Value, ty: u8, l: u32) Value {
        return self.vswap(b, v, ty, lanes(ty) - 1, l);
    }

    // A shuffle of the lanes of the three vectors `parts` of type `vt` (`vperm3`): every third lane from lane
    // `k` of the three in a row, or with `zip` vector `k` of their interleaving (lane `3 j + f` of it lane `j`
    // of part `f`).
    fn vperm(self: &mut Self, b: &mut Body, vt: u8, parts: &Vector<Value>, k: u32, zip: bool, l: u32) Value {
        let n = lanes(vt);
        let ix = b.pool.len() as u32;
        b.pool.push(n);
        for m in 0..n {
            let q = k * n + m;
            b.pool.push(ast::pick(zip, q % 3 * n + q / 3, 3 * m + k));
        }
        let at = b.pool_list(parts.as_slice());
        let code = (core::OP_SIMD + core::SIMD_SHUFFLE as u32) as u16;
        return self.vi(b, Inst { op: O_VOP, ty: vt, aux: code, a: at, b: 3, c: ix }, l);
    }

    // Vector `v` of type `ty` with lane `k` from lane `k ^ s` (a `swizzle`; `s` all ones below the lane
    // count reverses them, a power of 2 swaps blocks of `s` lanes).
    fn vswap(self: &mut Self, b: &mut Body, v: Value, ty: u8, s: u32, l: u32) Value {
        let n = lanes(ty);
        let ix = b.pool.len() as u32;
        b.pool.push(n);
        for k in 0..n {
            b.pool.push(k ^ s);
        }
        let vs: []Value = [v];
        let at = b.pool_list(vs);
        let code = (core::OP_SIMD + core::SIMD_SWIZZLE as u32) as u16;
        return self.vi(b, Inst { op: O_VOP, ty: ty, aux: code, a: at, b: 1, c: ix }, l);
    }

    // The bytes access address `a` (`base + i * scale`) steps by per iteration: its scale times the counter's
    // step.
    const fn stride(self: &Self, b: &Body, a: Value) u32 {
        return scale_of(b.insts[a as usize]) * self.vqk;
    }

    // Whether the target converts or shifts as instruction `t` does lane by lane (`Package.vops`
    // VOPS_SOME).
    const fn by_lane(self: &Self, b: &Body, t: Inst, ptr: u32) bool {
        if self.vops != VOPS_SOME {
            return false;
        }
        let op = t.op;
        let eb = type_bytes(t.ty, ptr);
        if op == O_SHL || op == O_LSHR || op == O_ASHR {
            // By a constant: SSE2's shifts by an immediate, lanes of 2 to 8 bytes (none arithmetic of 8).
            if is_const(b, t.b) {
                return eb < 2 || op == O_ASHR && eb == 8;
            }
            return self.vbytes < 32 || eb < 4 || op == O_ASHR && eb == 8;
        }
        // A narrower integer to a float extends, then converts as signed (`vconv`).
        let ft = b.type_of(t.a);
        let wider = is_int(ft) && type_bytes(ft, ptr) < eb;
        return (op == O_SITOFP || op == O_UITOFP) && t.ty == T_F64 || op == O_FPTOSI && t.ty == T_I64 || op == O_UITOFP && !wider || op == O_FPTOUI;
    }

    // Whether load `t` reads element `i` of a slice at least as long as the bound the loop counts to:
    // through `ptr + i * size` at offset 0, `ptr` and the bound `n` the loads of one slice's two words, `n`
    // the least of the slice's length and another, or a length a branch into the loop keeps at least `n`
    // (`guard_le`).
    fn counted_slice(self: &mut Self, b: &Body, t: Inst, ptr: u32) bool {
        return self.counted_at(b, b.insts[t.a as usize], t, ptr);
    }

    // `counted_slice` of load `t` through address `a`.
    fn counted_at(self: &mut Self, b: &Body, a: Inst, t: Inst, ptr: u32) bool {
        if a.op != O_PTRADD || scale_of(a) != type_bytes(t.ty, ptr) || (a.a & (VPARAM | VFLAG)) != 0 || self.vn == VNONE || (self.vn & VFLAG) != 0 {
            return false;
        }
        let pl = b.insts[a.a as usize];
        // A fixed-size stack slot whose size covers every iteration `0..vn` at offset `a.c + t.c`.
        if pl.op == O_SLOTADDR {
            let off = (a.c as i32) as i64 + (t.c as i32) as i64;
            let ntop = top_of(b, self.vn, type_bits(b.type_of(self.vn), ptr), ZERO_DEPTH);
            let eb = type_bytes(t.ty, ptr) as u64;
            if off >= 0 && ntop > 0 && ntop <= 0x10000000 {
                let end = off as u64 + ntop * eb;
                if end <= b.slots[pl.a as usize].size as u64 {
                    return true;
                }
            }
            return false;
        }
        if a.c != 0 || t.c != 0 {
            return false;
        }
        return min_of_len(b, self.vn, pl, ptr, GUARD_MIN) || self.guard_le(b, pl, ptr);
    }

    // Whether a branch on the way into the plan's preheader (each block of one edge in, up to GUARD_UP of
    // them) holds `n <=u len` for the bound `n` and the length `len` of the slice whose pointer load is
    // `pl`: one of the conjuncts of a bounds-check versioning guard (`version`), or an assertion's test.
    fn guard_le(self: &mut Self, b: &Body, pl: Inst, ptr: u32) bool {
        let mut k = self.vpre;
        for _ in 0..GUARD_UP {
            // The one edge into `k`: from block `from`, holding `c` as `holds` when a branch.
            let mut from = NONE;
            let mut c = VNONE;
            let mut holds = false;
            let mut n: u32 = 0;
            for j in 0..b.blocks.len() as u32 {
                let tj = term(b, j);
                b.succ_edges(tj, &mut self.edges);
                for e in 0..self.edges.len() {
                    if b.edge_target(self.edges[e]) == k {
                        n += 1;
                        from = j;
                        c = ast::pick(tj.op == O_BR, tj.a, VNONE);
                        holds = tj.op == O_BR && self.edges[e] == tj.b;
                    }
                }
            }
            if n != 1 {
                return false;
            }
            if c != VNONE && self.holds_le(b, c, holds, pl, ptr) {
                return true;
            }
            k = from;
        }
        return false;
    }

    // Whether condition `c`, `holds` true or false, gives `n <=u len` (`guard_le`), alone or as one of the
    // conjuncts of the `and`s it is when true, at most GUARD_AND of them.
    fn holds_le(self: &Self, b: &Body, c: Value, holds: bool, pl: Inst, ptr: u32) bool {
        let mut work: [Value; 8] = [VNONE; 8];
        work[0] = c;
        let mut top: usize = 1;
        let mut seen: u32 = 0;
        while top != 0 && seen < GUARD_AND {
            top -= 1;
            let v = work[top];
            seen += 1;
            if (v & (VPARAM | VFLAG)) != 0 || v == VNONE {
                continue;
            }
            let x = b.insts[v as usize];
            if holds && x.op == O_AND && x.ty == T_I8 && top + 2 <= 8 {
                work[top] = x.a;
                work[top + 1] = x.b;
                top += 2;
                continue;
            }
            if x.op != O_ICMP || is_vec(x.ty) {
                continue;
            }
            // `n <=u len`, `len >=u n`, `n <u len`, `len >u n` holding; their negations failing.
            // Signed comparisons also prove `n <=u len` when `n` is non-negative (`top_of <= SMAX`).
            let bits = type_bits(b.type_of(self.vn), ptr);
            let nn = top_of(b, self.vn, bits, 4) <= type_max(bits, true);
            let (lo, hi) = if holds && (x.aux == C_ULE || x.aux == C_ULT || nn && (x.aux == C_SLE || x.aux == C_SLT)) || !holds && (x.aux == C_UGT || x.aux == C_UGE || nn && (x.aux == C_SGT || x.aux == C_SGE)) {
                (x.a, x.b)
            } else if holds && (x.aux == C_UGE || x.aux == C_UGT || nn && (x.aux == C_SGE || x.aux == C_SGT)) || !holds && (x.aux == C_ULT || x.aux == C_ULE || nn && (x.aux == C_SLT || x.aux == C_SLE)) {
                (x.b, x.a)
            } else {
                (VNONE, VNONE)
            };
            if lo == self.vn && min_of_len(b, hi, pl, ptr, GUARD_MIN) {
                return true;
            }
        }
        return false;
    }

    // A scan with no bound, that leaves at the first element a test fails (a NUL-terminated string's
    // length): loop `h` (latch `u`) of a header of an element's load through `base + q * size` or through
    // pointer `q` (at an offset; `base` from before the loop), lane operations of it and of values from
    // before the loop, and a branch on a comparison of them that stays in the loop, its latch the step of
    // `q` by one element alone. Each iteration that reaches an address aligned to the vector's bytes enters
    // a vector loop of aligned loads (MEM_BLOCK), which runs while every lane stays and gives the loop its
    // vector's counter where a lane would leave. An aligned load whose first byte the scan reads stays in
    // that byte's page (every target's pages hold a multiple of the vector's bytes), so it faults only where
    // the scan does. Whether it applied.
    fn aligned_scan(self: &mut Self, b: &mut Body, h: u32, p: u32, u: u32, ptr: u32, dpre: []u32, dpost: []u32) bool {
        let vb = self.vmax;
        let hb = b.blocks[h as usize];
        let ub = b.blocks[u as usize];
        let th = term(b, h);
        let tu = term(b, u);
        if self.lblocks.len() != 2 || u == h || hb.param_len != 1 || ub.param_len != 0 || ub.len != 2 || tu.op != O_JMP || b.edge_target(
            tu.a,
        ) != h || b.edge_nargs(tu.a) != 1 || b.edge_arg(tu.a, 0) != ub.start || th.op != O_BR || (hb.flags & BLOCK_NOVEC) != 0 || vb < 16 {
            return false;
        }
        let q = VPARAM | hb.param_start;
        let qt = b.params[hb.param_start as usize];
        // The load, through `base + q * size` (`pa`) or `q`.
        let mut ld = NONE;
        let mut pa = NONE;
        for i in hb.start..hb.start + hb.len - 1 {
            let t = b.insts[i as usize];
            if t.op == O_PTRADD && t.b == q && pa == NONE && !self.defined_in(t.a) {
                pa = i;
            } else if t.op == O_LOAD && ld == NONE {
                ld = i;
            }
        }
        if ld == NONE {
            return false;
        }
        let lt = b.insts[ld as usize];
        let ty = lt.ty;
        let e = type_bytes(ty, ptr);
        let via = ast::pick(pa == NONE, q, pa);
        if !is_int(ty) || ty == T_I128 || e > vb / 4 || (lt.aux & MEM_VOLATILE) != 0 || lt.a != via || pa != NONE && scale_of(
            b.insts[pa as usize],
        ) != e || slot_root(b, via) != VNONE {
            return false;
        }
        // The step: `q + 1` with an address, else `q` a pointer one element on.
        let st = b.insts[ub.start as usize];
        let steps = if pa != NONE {
            is_int(qt) && st.op == O_ADD && st.a == q && is_const(b, st.b) && raw_const(b, st.b) == 1
        } else {
            qt == T_PTR && st.op == O_PTRADD && st.a == q && st.b == VNONE && st.c == e
        };
        if !steps {
            return false;
        }
        // The rest of the header: lane operations of the element's type (SK_LANE), comparisons of them
        // and `and`, `or` of those (SK_MASK, each lane all ones or 0 as a vector); a lane operation's or a
        // comparison's operands lane values, values from before the loop or constants.
        let mut kind = Vector::<u8>::with_capacity(hb.len as usize);
        for i in hb.start..hb.start + hb.len - 1 {
            let t = b.insts[i as usize];
            kind.push(SK_NONE);
            if i == pa {
                continue;
            }
            let x = (i - hb.start) as usize;
            if i == ld {
                kind[x] = SK_LANE;
                continue;
            }
            let ka = if self.in_body(b, h, t.a) {
                kind[(t.a - hb.start) as usize]
            } else {
                SK_NONE
            };
            let kb = if self.in_body(b, h, t.b) {
                kind[(t.b - hb.start) as usize]
            } else {
                SK_NONE
            };
            let oa = ka == SK_LANE || !self.defined_in(t.a);
            let ob = kb == SK_LANE || !self.defined_in(t.b);
            let arith = (t.op == O_ADD || t.op == O_SUB || t.op >= O_AND && t.op <= O_XOR) && t.ty == ty;
            if (arith || t.op == O_ICMP) && (ka == SK_LANE || kb == SK_LANE) && oa && ob {
                kind[x] = ast::pick(t.op == O_ICMP, SK_MASK, SK_LANE);
            } else if (t.op == O_AND || t.op == O_OR) && ka == SK_MASK && kb == SK_MASK {
                kind[x] = SK_MASK;
            } else {
                return false;
            }
        }
        // The branch on a mask, one side the latch.
        let stay_b = b.edge_target(th.b) == u;
        let stay = ast::pick(stay_b, th.b, th.c);
        if !self.in_body(b, h, th.a) || kind[(th.a - hb.start) as usize] != SK_MASK || b.edge_target(stay) != u || b.edge_nargs(
            stay,
        ) != 0 || self.inl[b.edge_target(ast::pick(stay_b, th.c, th.b)) as usize] {
            return false;
        }
        let n = vb / e;
        let vt = vec_type(ty, n);
        let mt = mask_type(vt);
        let it = int_type(ptr);
        let l = b.locs[(hb.start + hb.len - 1) as usize];
        let (ba, poff) = if pa == NONE {
            (VNONE, 0i64)
        } else {
            (b.insts[pa as usize].a, (b.insts[pa as usize].c as i32) as i64)
        };
        let off = (lt.c as i32) as i64 + poff;
        // The preheader's jump gives the first counter; an index is as wide as an address (an aligned block
        // may start below the base); each element at a multiple of its size, as the load's alignment says.
        let tp = term(b, p);
        if off < -0x80000000 || off > 0x7FFFFFFF || tp.op != O_JMP || b.edge_target(tp.a) != h || b.edge_nargs(tp.a) != 1 || pa != NONE && qt != it || (lt.aux & 15) as u32 < e.trailing_zeros() as u32 {
            return false;
        }
        // The loop's values leave it through edges (`close`), and its first SCAN_FIRST elements run before it
        // (`peel`): a short string's take no vector test. The last copy's latch then enters block `bm`: the
        // aligned block of the next element, its lanes before that element made to stay; on to the vector
        // loop `bv` when every lane stays, else to `bxm`, which enters the loop at the first lane that leaves
        // (through `bj`, its one preheader). `bv`: each next aligned block, on while every lane stays, else to
        // `bxv`, the same. The loop runs on from the element that leaves.
        if !self.close(b, h, dpre, dpost) {
            return false;
        }
        let first = b.blocks.len() as u32;
        let nl = self.lblocks.len() as u32;
        let lu = self.lpos(u);
        self.peel(b, h, p, SCAN_FIRST);
        let pl = first + (SCAN_FIRST - 1) * nl + lu;
        let q0 = b.edge_arg(term(b, pl).a, 0);
        let fl = b.blocks[pl as usize].flags & ~(BLOCK_NOVEC | BLOCK_EPI);
        // The loop's exit, its values the counter alone (or none): the vectors leave to it at once with the
        // counter of the element that leaves, else through the loop, which tests that element again.
        let th2 = term(b, h);
        let ex = ast::pick(stay_b, th2.c, th2.b);
        let mut direct = true;
        for k in 0..b.edge_nargs(ex) {
            direct = direct && b.edge_arg(ex, k) == q;
        }
        let bm = b.blocks.len() as u32;
        let bxm = bm + 1;
        let bv = bm + 2;
        let bxv = bm + 3;
        let bj = bm + 4;
        let none: []Value = [];
        let sm = b.insts.len() as u32;
        let a0 = self.scan_addr(b, q0, pa, ba, e, off, l);
        let ai = self.vi(b, Inst { op: O_PTRTOINT, ty: it, aux: 0, a: a0, b: VNONE, c: VNONE }, l);
        let km = self.vconst(b, it, vb - 1, l);
        let mis = self.vi(b, Inst { op: O_AND, ty: it, aux: 0, a: ai, b: km, c: 0 }, l);
        let sh = self.vconst(b, it, e.trailing_zeros() as u64, l);
        let ml = self.vi(b, Inst { op: O_LSHR, ty: it, aux: 0, a: mis, b: sh, c: 0 }, l);
        // The counter of the block's first element.
        let j0 = if pa == NONE {
            let z0 = self.vconst(b, it, 0, l);
            let neg = self.vi(b, Inst { op: O_SUB, ty: it, aux: 0, a: z0, b: mis, c: 0 }, l);
            self.vi(b, Inst { op: O_PTRADD, ty: T_PTR, aux: 1, a: q0, b: neg, c: 0 }, l)
        } else {
            self.vi(b, Inst { op: O_SUB, ty: qt, aux: 0, a: q0, b: ml, c: 0 }, l)
        };
        // The lanes of each value from before the loop.
        let mut inv = Vector::<Value>::new();
        let mut spl = Vector::<Value>::new();
        for i in hb.start..hb.start + hb.len - 1 {
            let t = b.insts[i as usize];
            if i == pa || i == ld {
                continue;
            }
            let ops = [t.a, t.b];
            for k in 0..2usize {
                let v = unsafe ops[k];
                if self.defined_in(v) || inv.contains(&v) {
                    continue;
                }
                let sv = if (v & (VPARAM | VFLAG)) == 0 && b.insts[v as usize].op == O_ICONST {
                    self.vsplat_const(b, vt, raw_const(b, v), l)
                } else {
                    self.vi(b, Inst { op: O_SPLAT, ty: vt, aux: 0, a: v, b: VNONE, c: VNONE }, l)
                };
                inv.push(v);
                spl.push(sv);
            }
        }
        let tag = lt.aux & MEM_TBAA;
        let narrow = vb == 16;
        let lane = ScanLane {
            h: h,
            pa: pa,
            ld: ld,
            ba: ba,
            e: e,
            off: off,
            stay_b: stay_b,
            vt: vt,
            mt: mt,
            aux: vb.trailing_zeros() as u16 | tag | MEM_BLOCK,
            test: th.a,
            ptr: ptr,
            to: ast::pick(direct, b.edge_target(ex), bj),
            nargs: ast::pick(direct, b.edge_nargs(ex), 1u32),
        };
        let s0 = self.scan_block(b, &lane, &kind, &inv, &spl, j0, l);
        let x0 = self.scan_leaves(b, &lane, s0, l);
        let j1 = self.scan_next(b, &lane, j0, l);
        let next0 = [j1];
        let to_v = b.edge(bv, next0[0..1]);
        let to_xm = b.edge(bxm, none);
        if narrow {
            // A bit (`scan_bits`) or a nibble (`nibbles`) a byte, shifted to the first element's: its lowest set
            // bit the lane that leaves from that element on.
            let w0 = self.scan_bits(b, x0, l);
            let mw = if it == T_I64 {
                mis
            } else {
                self.vi(b, Inst { op: O_ZEXT, ty: T_I64, aux: 0, a: mis, b: VNONE, c: VNONE }, l)
            };
            let k2 = self.vconst(b, T_I64, ast::pick(self.vmsk, 0u64, 2u64), l);
            let sb = self.vi(b, Inst { op: O_SHL, ty: T_I64, aux: 0, a: mw, b: k2, c: 0 }, l);
            let w1 = self.vi(b, Inst { op: O_LSHR, ty: T_I64, aux: 0, a: w0, b: sb, c: 0 }, l);
            let z = self.vconst(b, T_I64, 0, l);
            let on0 = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_EQ, a: w1, b: z, c: 0 }, l);
            let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: on0, b: to_v, c: to_xm }, l);
            self.vblock(b, bm, sm, b.params.len() as u32, 0, fl, pl);
            let sxm = b.insts.len() as u32;
            self.scan_at(b, &lane, w1, ast::pick(self.vmsk, 1u32, 4u32), q0, l);
            self.vblock(b, bxm, sxm, b.params.len() as u32, 0, fl, pl);
        } else {
            let x1 = self.scan_first(b, &lane, x0, ml, to_v, to_xm, l);
            self.vblock(b, bm, sm, b.params.len() as u32, 0, fl, pl);
            let sxm = b.insts.len() as u32;
            self.scan_exit(b, &lane, x1, j0, l);
            self.vblock(b, bxm, sxm, b.params.len() as u32, 0, fl, pl);
        }
        // The vector loop.
        let ps = b.params.len() as u32;
        b.params.push(qt);
        let j = VPARAM | ps;
        let svs = b.insts.len() as u32;
        let sv0 = self.scan_block(b, &lane, &kind, &inv, &spl, j, l);
        let sv = self.scan_leaves(b, &lane, sv0, l);
        let on = self.scan_stays(b, &lane, sv, l);
        let j2 = self.scan_next(b, &lane, j, l);
        let next = [j2];
        let again = b.edge(bv, next[0..1]);
        let to_xv = b.edge(bxv, none);
        let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: on, b: again, c: to_xv }, l);
        self.vblock(b, bv, svs, ps, 1, fl | BLOCK_NOVEC, pl);
        let sxv = b.insts.len() as u32;
        if narrow {
            let wv = self.scan_bits(b, sv, l);
            self.scan_at(b, &lane, wv, ast::pick(self.vmsk, 1u32, 4u32), j, l);
        } else {
            self.scan_exit(b, &lane, sv, j, l);
        }
        self.vblock(b, bxv, sxv, b.params.len() as u32, 0, fl, pl);
        // `bj`, the loop's one preheader; the last copy's latch enters `bm`; the loop vectorizes no more.
        let pj = b.params.len() as u32;
        b.params.push(qt);
        let sj = b.insts.len() as u32;
        let at = [VPARAM | pj];
        let eh = b.edge(h, at[0..1]);
        let _ = self.vi(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: eh, b: 0, c: 0 }, l);
        self.vblock(b, bj, sj, pj, 1, fl, pl);
        let into = b.edge(bm, none);
        let pt = tp_at(b, pl);
        b.insts.index_mut(pt as usize).a = into;
        b.blocks.index_mut(h as usize).flags |= BLOCK_NOVEC;
        return true;
    }

    // A filter: loop `h` (preheader `p`, latch `u`) of counter `i`, its header's test `i <u n`, and running
    // index `k`, whose body branches on a comparison of lane values (loads through `base + i * size`, lane
    // operations of them and of values from before the loop); one side checks `k <u len` (else a block that
    // ends the program), stores a lane value at `out + k * size` and steps `k` by 1; the latch steps `i` by
    // 1. Elements of 4 or 8 bytes. A vector loop before it takes 16 bytes of lanes a step: the comparison's
    // mask bits pick a row of a table (in a slot its entry fills) whose byte shuffle moves the active lanes
    // to the front (`swizzle_zero`); they replace the first of the 16 bytes at `out + k * size`, the other
    // lanes written back as they were, and `k` steps by their count. The old lanes at `k` ride in a register
    // from step to step: the next ones are its lanes past the count, then those of the 16 bytes after the
    // store (two table shuffles by the count), so no load reads bytes a store just wrote. It runs while 16
    // bytes of lanes remain to read and 32 to write, when `out` is no later than each loaded base or past its
    // elements; the loop runs the rest, its check included. Whether it applied.
    fn compress_loop(self: &mut Self, b: &mut Body, h: u32, p: u32, u: u32, ptr: u32) bool {
        let hb = b.blocks[h as usize];
        let ub = b.blocks[u as usize];
        let th = term(b, h);
        let it = int_type(ptr);
        if self.lblocks.len() != 5 || u == h || hb.param_len != 2 || hb.len != 2 || th.op != O_BR || (hb.flags & BLOCK_NOVEC) != 0 || self.vmax < 16 {
            return false;
        }
        // The header: `i <u n`, on into the body, else out with `k` alone.
        let c0 = b.insts[hb.start as usize];
        if th.a != hb.start || c0.op != O_ICMP || c0.aux != C_ULT || self.defined_in(c0.b) || !self.inl[b.edge_target(
            th.b,
        ) as usize] || self.inl[b.edge_target(th.c) as usize] {
            return false;
        }
        let ps = hb.param_start;
        let pi = c0.a;
        let n = c0.b;
        let first_i = pi == (VPARAM | ps);
        let pk = if first_i {
            VPARAM | ps + 1
        } else {
            VPARAM | ps
        };
        if !first_i && pi != (VPARAM | ps + 1) || b.params[(pi & ~VPARAM) as usize] != it || b.params[(pk & ~VPARAM) as usize] != it {
            return false;
        }
        for q in 0..b.edge_nargs(th.c) {
            if b.edge_arg(th.c, q) != pk {
                return false;
            }
        }
        // The latch: `i + 1` back into the header with its one parameter, `k`.
        let tu = term(b, u);
        let st = b.insts[ub.start as usize];
        let kk = VPARAM | ub.param_start;
        if ub.param_len != 1 || ub.len != 2 || tu.op != O_JMP || b.edge_target(tu.a) != h || st.op != O_ADD || st.a != pi || !is_const(
            b,
            st.b,
        ) || raw_const(b, st.b) != 1 || b.edge_arg(tu.a, ast::pick(first_i, 0u32, 1u32)) != ub.start || b.edge_arg(
            tu.a,
            ast::pick(first_i, 1u32, 0u32),
        ) != kk {
            return false;
        }
        // The body: lane values and a branch on their comparison, one side into the latch with `k`.
        let bb = b.edge_target(th.b);
        let bbk = b.blocks[bb as usize];
        let tb = term(b, bb);
        if b.edge_nargs(th.b) != 0 || bbk.param_len != 0 || tb.op != O_BR || bb == u || (tb.a & (VPARAM | VFLAG)) != 0 || tb.a < bbk.start || tb.a >= bbk.start + bbk.len {
            return false;
        }
        let skip_t = b.edge_target(tb.b) == u;
        let (es, ek) = ast::pick(skip_t, (tb.c, tb.b), (tb.b, tb.c));
        if b.edge_target(ek) != u || b.edge_nargs(ek) != 1 || b.edge_arg(ek, 0) != pk || b.edge_nargs(es) != 0 {
            return false;
        }
        // The check: `k >=u len` into a block that ends the program, else on to the store.
        let tc = b.edge_target(es);
        let tcb = b.blocks[tc as usize];
        let tt = term(b, tc);
        let ck = b.insts[tcb.start as usize];
        if tcb.param_len != 0 || tcb.len != 2 || tt.op != O_BR || tt.a != tcb.start || ck.op != O_ICMP || ck.aux != C_UGE || ck.a != pk || self.defined_in(
            ck.b,
        ) || b.edge_nargs(tt.b) != 0 || b.edge_nargs(tt.c) != 0 {
            return false;
        }
        let len = ck.b;
        let pb = b.edge_target(tt.b);
        let sb = b.edge_target(tt.c);
        let pbk = b.blocks[pb as usize];
        let pend = b.insts[(pbk.start + pbk.len - 1) as usize].op;
        if self.inl[pb as usize] || pend != O_UNREACHABLE && pend != O_PANIC {
            return false;
        }
        // The store of a lane value at `out + k * size`, then `k + 1` into the latch.
        let sbk = b.blocks[sb as usize];
        let ts = term(b, sb);
        if sbk.param_len != 0 || sbk.len != 4 || ts.op != O_JMP || b.edge_target(ts.a) != u || b.edge_nargs(ts.a) != 1 || b.edge_arg(
            ts.a,
            0,
        ) != sbk.start + 2 {
            return false;
        }
        let ad = b.insts[sbk.start as usize];
        let so = b.insts[(sbk.start + 1) as usize];
        let k1 = b.insts[(sbk.start + 2) as usize];
        if ad.op != O_PTRADD || ad.b != pk || ad.c != 0 || self.defined_in(ad.a) || so.op != O_STORE || so.a != sbk.start || so.c != 0 || (so.aux & MEM_VOLATILE) != 0 || k1.op != O_ADD || k1.a != pk || !is_const(
            b,
            k1.b,
        ) || raw_const(b, k1.b) != 1 {
            return false;
        }
        let ty = b.type_of(so.b);
        let e = type_bytes(ty, ptr);
        if is_vec(ty) || ty == T_PTR || ty == T_I128 || !is_int(ty) && !is_float(ty) || e != 4 && e != 8 || scale_of(ad) != e {
            return false;
        }
        // The body's instructions: element addresses, their loads, lane operations, the one comparison.
        let mut kind = Vector::<u8>::with_capacity(bbk.len as usize);
        let mut bases = Vector::<Value>::new();
        for i in bbk.start..bbk.start + bbk.len - 1 {
            let t = b.insts[i as usize];
            let ka = if self.in_body(b, bb, t.a) {
                kind[(t.a - bbk.start) as usize]
            } else {
                SK_NONE
            };
            let kb = if self.in_body(b, bb, t.b) {
                kind[(t.b - bbk.start) as usize]
            } else {
                SK_NONE
            };
            let oa = ka == SK_LANE || !self.defined_in(t.a);
            let ob = kb == SK_LANE || !self.defined_in(t.b);
            let arith = t.ty == ty && (is_int(ty) && (t.op == O_ADD || t.op == O_SUB || t.op == O_MUL || t.op >= O_AND && t.op <= O_XOR) || is_float(
                ty,
            ) && (t.op == O_FADD || t.op == O_FSUB || t.op == O_FMUL));
            let cmp = (t.op == O_ICMP && is_int(ty) || t.op == O_FCMP && is_float(ty)) && b.type_of(t.a) == ty && b.type_of(
                t.b,
            ) == ty && vcmp_ok(t.aux, ty) && i == tb.a;
            let k = if t.op == O_PTRADD && t.b == pi && t.c == 0 && !self.defined_in(t.a) && scale_of(t) == e {
                bases.push(t.a);
                SK_ADDR
            } else if t.op == O_LOAD && ka == SK_ADDR && t.ty == ty && t.c == 0 && (t.aux & MEM_VOLATILE) == 0 {
                SK_LANE
            } else if (arith || cmp) && (ka == SK_LANE || kb == SK_LANE) && oa && ob {
                ast::pick(cmp, SK_MASK, SK_LANE)
            } else {
                return false;
            };
            kind.push(k);
        }
        let vk = if self.in_body(b, bb, so.b) {
            kind[(so.b - bbk.start) as usize]
        } else {
            SK_NONE
        };
        if kind[(tb.a - bbk.start) as usize] != SK_MASK || vk != SK_LANE && self.defined_in(so.b) || bases.len() > MAX_CHECKS {
            return false;
        }
        // The body's values are read in the body alone, but the stored one.
        for k in 0..self.lblocks.len() {
            let lb = self.lblocks[k];
            if lb == bb {
                continue;
            }
            let lk = b.blocks[lb as usize];
            for i in lk.start..lk.start + lk.len {
                if i == sbk.start + 1 {
                    continue;
                }
                self.outside_uses(b, b.insts[i as usize]);
                for q in 0..self.uses.len() {
                    let v = self.uses[q];
                    if (v & (VPARAM | VFLAG)) == 0 && v >= bbk.start && v < bbk.start + bbk.len {
                        return false;
                    }
                }
            }
        }
        // The comparison as mask bits (`SIMD_CMP_EQ` .. `SIMD_CMP_GE`, signed or not).
        let cm = b.insts[tb.a as usize];
        let code = cmp_code(cm);
        if code == NONE16 {
            return false;
        }
        // The preheader's edge into the loop gives `i` and `k` their first values.
        let tp = tp_at(b, p);
        let pt = b.insts[tp as usize];
        let fp = op_form(pt.op);
        let pe = if fp == F_JMP && b.edge_target(pt.a) == h {
            pt.a
        } else if fp == F_BR && b.edge_target(pt.b) == h {
            pt.b
        } else if fp == F_BR && b.edge_target(pt.c) == h {
            pt.c
        } else {
            NONE
        };
        if pe == NONE || b.edge_nargs(pe) != 2 {
            return false;
        }
        let i0 = b.edge_arg(pe, ast::pick(first_i, 0u32, 1u32));
        let k0 = b.edge_arg(pe, ast::pick(first_i, 1u32, 0u32));
        let nl = 16 / e;
        let vt = vec_type(ty, nl);
        let mt = mask_type(vt);
        let bt8 = vec_type(T_I8, 16);
        let l = b.locs[tb.a as usize];
        let fl = b.blocks[p as usize].flags & ~(BLOCK_NOVEC | BLOCK_EPI | BLOCK_RARE);
        let bc = b.blocks.len() as u32;
        // The checks that `out` is apart from each base: a block of their own after `bc`'s branch on the
        // counts, as `vectorize`'s guard.
        let checks = bases.len() != 0;
        let bt = bc + 1 + checks as u32;
        let bv = bt + 1;
        let none: []Value = [];
        // `bc`: 16 bytes of lanes to read and to write; then `out` apart from each base.
        let sc = b.insts.len() as u32;
        let vl = self.vconst(b, it, nl, l);
        let vl2 = self.vconst(b, it, 2 * nl as u64, l);
        let ie = self.vi(b, Inst { op: O_ADD, ty: it, aux: 0, a: i0, b: vl, c: 0 }, l);
        let mut ok = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_ULE, a: ie, b: n, c: 0 }, l);
        let ke = self.vi(b, Inst { op: O_ADD, ty: it, aux: 0, a: k0, b: vl2, c: 0 }, l);
        let okk = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_ULE, a: ke, b: len, c: 0 }, l);
        ok = self.vi(b, Inst { op: O_AND, ty: T_I8, aux: 0, a: ok, b: okk, c: 0 }, l);
        let args0 = [b.edge_arg(pe, 0), b.edge_arg(pe, 1)];
        if checks {
            let to_h = b.edge(h, args0[0..2]);
            let to_checks = b.edge(bc + 1, none);
            let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: ok, b: to_checks, c: to_h }, l);
            self.vblock(b, bc, sc, b.params.len() as u32, 0, fl, p);
            ok = VNONE;
        }
        let sk = b.insts.len() as u32;
        let oi = self.vi(b, Inst { op: O_PTRTOINT, ty: it, aux: 0, a: ad.a, b: VNONE, c: VNONE }, l);
        for q in 0..bases.len() {
            let bi = self.vi(b, Inst { op: O_PTRTOINT, ty: it, aux: 0, a: bases[q], b: VNONE, c: VNONE }, l);
            let before = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_ULE, a: oi, b: bi, c: 0 }, l);
            let be = self.vi(b, Inst { op: O_PTRADD, ty: T_PTR, aux: e as u16, a: bases[q], b: n, c: 0 }, l);
            let bei = self.vi(b, Inst { op: O_PTRTOINT, ty: it, aux: 0, a: be, b: VNONE, c: VNONE }, l);
            let past = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_UGE, a: oi, b: bei, c: 0 }, l);
            let apart = self.vi(b, Inst { op: O_OR, ty: T_I8, aux: 0, a: before, b: past, c: 0 }, l);
            ok = self.both(b, ok, apart, l);
        }
        let to_t = b.edge(bt, none);
        let to_h = b.edge(h, args0[0..2]);
        let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: ok, b: to_t, c: to_h }, l);
        if checks {
            self.vblock(b, bc + 1, sk, b.params.len() as u32, 0, fl, bc);
        } else {
            self.vblock(b, bc, sc, b.params.len() as u32, 0, fl, p);
        }
        // `bt`: the tables, rows of 16 bytes (0x80: a byte the shuffle makes 0). Per mask, the active lanes'
        // bytes first; per count `c`, the lanes from `c` on (`ta`), and the lanes of the next 16 bytes after
        // them (`tb`).
        let stt = b.insts.len() as u32;
        let slot = b.slots.len() as u32;
        let rows = 1u32 << nl;
        let ta = rows;
        let tb_ = rows + nl + 1;
        b.slots.push(Slot { size: 16 * (rows + 2 * (nl + 1)), align_log2: 4 });
        let sa = self.vi(b, Inst { op: O_SLOTADDR, ty: T_PTR, aux: 0, a: slot, b: VNONE, c: VNONE }, l);
        for r in 0..rows + 2 * (nl + 1) {
            let mut row: [u8; 16] = [0x80; 16];
            let mut at: u32 = 0;
            for j in 0..nl {
                if r < rows && (r >> j & 1) != 0 {
                    for q in 0..e {
                        unsafe row[(at + q) as usize] = (j * e + q) as u8;
                    }
                    at += e;
                }
                // Lane `j` of the next old lanes: lane `j + c` of these, else lane `j + c - nl` of the next 16
                // bytes.
                let c = if r >= tb_ {
                    r - tb_
                } else if r >= ta {
                    r - ta
                } else {
                    0
                };
                let from = j + c;
                if r >= ta && r < tb_ == from < nl {
                    for q in 0..e {
                        unsafe row[(j * e + q) as usize] = (from % nl * e + q) as u8;
                    }
                }
            }
            let w = b.words.len() as u32;
            for h2 in 0..2usize {
                let mut word: u64 = 0;
                for q in 0..8usize {
                    word |= (unsafe row[h2 * 8 + q]) as u64 << (8 * q) as u64;
                }
                b.words.push(word);
            }
            let rv = self.vi(b, Inst { op: O_WCONST, ty: bt8, aux: 0, a: w, b: 2, c: VNONE }, l);
            let _ = self.vi(b, Inst { op: O_STORE, ty: T_NONE, aux: 4, a: sa, b: rv, c: 16 * r }, l);
        }
        // Each lane's index, and each value from before the loop in every lane.
        let w = b.words.len() as u32;
        let per = 8 / e;
        for q in 0..2u32 {
            let mut word: u64 = 0;
            for j in 0..per {
                word |= (q * per + j) as u64 << (8 * e * j) as u64;
            }
            b.words.push(word);
        }
        let iota = self.vi(b, Inst { op: O_WCONST, ty: mt, aux: 0, a: w, b: 2, c: VNONE }, l);
        let mut inv = Vector::<Value>::new();
        let mut spl = Vector::<Value>::new();
        for i in bbk.start..bbk.start + bbk.len {
            let t = b.insts[i as usize];
            let k = (i - bbk.start) as usize;
            if k + 1 == bbk.len as usize || kind[k] == SK_ADDR || t.op == O_LOAD {
                continue;
            }
            let ops = [t.a, t.b];
            for q in 0..2usize {
                let v = unsafe ops[q];
                if v == VNONE || self.defined_in(v) || inv.contains(&v) {
                    continue;
                }
                inv.push(v);
                spl.push(self.vi(b, Inst { op: O_SPLAT, ty: vt, aux: 0, a: v, b: VNONE, c: VNONE }, l));
            }
        }
        if !self.defined_in(so.b) && !inv.contains(&so.b) {
            inv.push(so.b);
            spl.push(self.vi(b, Inst { op: O_SPLAT, ty: vt, aux: 0, a: so.b, b: VNONE, c: VNONE }, l));
        }
        let oa0 = self.vi(b, Inst { op: O_PTRADD, ty: T_PTR, aux: ad.aux, a: ad.a, b: k0, c: 0 }, l);
        let old0 = self.vi(
            b,
            Inst { op: O_LOAD, ty: vt, aux: so.aux & ~(MEM_BOOL | MEM_RANGE), a: oa0, b: VNONE, c: 0 },
            l,
        );
        let into = [i0, k0, old0];
        let to_v = b.edge(bv, into[0..3]);
        let _ = self.vi(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: to_v, b: 0, c: 0 }, l);
        self.vblock(b, bt, stt, b.params.len() as u32, 0, fl, p);
        // `bv`, of `i` and `k`: the body's lanes, the comparison's bits and their count, the shuffled lanes
        // over the old ones, the next step while 16 bytes of lanes remain.
        let vp = b.params.len() as u32;
        b.params.push(it);
        b.params.push(it);
        b.params.push(vt);
        let vi_ = VPARAM | vp;
        let vk_ = VPARAM | vp + 1;
        let old = VPARAM | vp + 2;
        let sv = b.insts.len() as u32;
        let mut vmap = Vector::<Value>::with_capacity(bbk.len as usize);
        for i in bbk.start..bbk.start + bbk.len - 1 {
            let t = b.insts[i as usize];
            let k = (i - bbk.start) as usize;
            let mut ops = [t.a, t.b];
            for q in 0..2usize {
                let v = unsafe ops[q];
                if self.in_body(b, bb, v) {
                    unsafe ops[q] = vmap[(v - bbk.start) as usize];
                } else if v != VNONE && !self.defined_in(v) && kind[k] != SK_ADDR && t.op != O_LOAD {
                    unsafe ops[q] = self.vmapped(b, bb, &vmap, &inv, &spl, v);
                }
            }
            let x = if kind[k] == SK_ADDR {
                self.vi(b, Inst { op: O_PTRADD, ty: T_PTR, aux: t.aux, a: t.a, b: vi_, c: 0 }, l)
            } else if t.op == O_LOAD {
                self.vi(
                    b,
                    Inst { op: O_LOAD, ty: vt, aux: t.aux & ~(MEM_BOOL | MEM_RANGE), a: ops[0], b: VNONE, c: 0 },
                    l,
                )
            } else if kind[k] == SK_MASK {
                VNONE
            } else {
                self.vi(b, Inst { op: t.op, ty: vt, aux: t.aux, a: ops[0], b: ops[1], c: t.c }, l)
            };
            vmap.push(x);
        }
        let ca = self.vmapped(b, bb, &vmap, &inv, &spl, cm.a);
        let cb = self.vmapped(b, bb, &vmap, &inv, &spl, cm.b);
        let val = self.vmapped(b, bb, &vmap, &inv, &spl, so.b);
        let pl = b.pool_list([ca, cb]);
        let bits0 = self.vi(b, Inst { op: O_VOP, ty: T_I8, aux: code, a: pl, b: 2, c: VNONE }, l);
        let pc = self.vi(b, Inst { op: O_POPCNT, ty: T_I8, aux: 0, a: bits0, b: VNONE, c: VNONE }, l);
        // The store's side: the lanes whose comparison holds, or fails when the store is on the other side.
        let (bits, cnt8) = if skip_t {
            let full = self.vconst(b, T_I8, (1u32 << nl) - 1, l);
            let bx = self.vi(b, Inst { op: O_XOR, ty: T_I8, aux: 0, a: bits0, b: full, c: 0 }, l);
            let nk = self.vconst(b, T_I8, nl, l);
            (bx, self.vi(b, Inst { op: O_SUB, ty: T_I8, aux: 0, a: nk, b: pc, c: 0 }, l))
        } else {
            (bits0, pc)
        };
        let cnt = self.vi(b, Inst { op: O_ZEXT, ty: it, aux: 0, a: cnt8, b: VNONE, c: VNONE }, l);
        let bz = self.vi(b, Inst { op: O_ZEXT, ty: it, aux: 0, a: bits, b: VNONE, c: VNONE }, l);
        let ra = self.vi(b, Inst { op: O_PTRADD, ty: T_PTR, aux: 16 | PTR_INBOUNDS, a: sa, b: bz, c: 0 }, l);
        let row = self.vi(b, Inst { op: O_LOAD, ty: bt8, aux: 4, a: ra, b: VNONE, c: 0 }, l);
        let vb8 = self.vi(b, Inst { op: O_BITCAST, ty: bt8, aux: 0, a: val, b: VNONE, c: VNONE }, l);
        let sl = b.pool_list([vb8, row]);
        let sh = self.vi(
            b,
            Inst {
                op: O_VOP,
                ty: bt8,
                aux: (core::OP_SIMD + core::SIMD_SWIZZLE_ZERO as u32) as u16,
                a: sl,
                b: 2,
                c: VNONE,
            },
            l,
        );
        let packed = self.vi(b, Inst { op: O_BITCAST, ty: vt, aux: 0, a: sh, b: VNONE, c: VNONE }, l);
        let oa = self.vi(b, Inst { op: O_PTRADD, ty: T_PTR, aux: ad.aux, a: ad.a, b: vk_, c: 0 }, l);
        let cl = self.vi(b, Inst { op: O_TRUNC, ty: lane_type(mt), aux: 0, a: cnt, b: VNONE, c: VNONE }, l);
        let cs = self.vi(b, Inst { op: O_SPLAT, ty: mt, aux: 0, a: cl, b: VNONE, c: VNONE }, l);
        let lm = self.vi(b, Inst { op: O_VCMP, ty: mt, aux: C_ULT, a: iota, b: cs, c: VNONE }, l);
        let res = self.vi(b, Inst { op: O_VSEL, ty: vt, aux: 0, a: lm, b: packed, c: old }, l);
        let _ = self.vi(b, Inst { op: O_STORE, ty: T_NONE, aux: so.aux, a: oa, b: res, c: 0 }, l);
        // The next old lanes: these past the count, then those of the 16 bytes after the store.
        let nxt = self.vi(
            b,
            Inst { op: O_LOAD, ty: vt, aux: so.aux & ~(MEM_BOOL | MEM_RANGE), a: oa, b: VNONE, c: 16 },
            l,
        );
        let ca_ = self.vi(b, Inst { op: O_PTRADD, ty: T_PTR, aux: 16 | PTR_INBOUNDS, a: sa, b: cnt, c: 16 * ta }, l);
        let cb_ = self.vi(b, Inst { op: O_PTRADD, ty: T_PTR, aux: 16 | PTR_INBOUNDS, a: sa, b: cnt, c: 16 * tb_ }, l);
        let rwa = self.vi(b, Inst { op: O_LOAD, ty: bt8, aux: 4, a: ca_, b: VNONE, c: 0 }, l);
        let rwb = self.vi(b, Inst { op: O_LOAD, ty: bt8, aux: 4, a: cb_, b: VNONE, c: 0 }, l);
        let o8 = self.vi(b, Inst { op: O_BITCAST, ty: bt8, aux: 0, a: old, b: VNONE, c: VNONE }, l);
        let n8 = self.vi(b, Inst { op: O_BITCAST, ty: bt8, aux: 0, a: nxt, b: VNONE, c: VNONE }, l);
        let pa_ = b.pool_list([o8, rwa]);
        let pb_ = b.pool_list([n8, rwb]);
        let swz = (core::OP_SIMD + core::SIMD_SWIZZLE_ZERO as u32) as u16;
        let sa_ = self.vi(b, Inst { op: O_VOP, ty: bt8, aux: swz, a: pa_, b: 2, c: VNONE }, l);
        let sb_ = self.vi(b, Inst { op: O_VOP, ty: bt8, aux: swz, a: pb_, b: 2, c: VNONE }, l);
        let s8 = self.vi(b, Inst { op: O_OR, ty: bt8, aux: 0, a: sa_, b: sb_, c: 0 }, l);
        let old2 = self.vi(b, Inst { op: O_BITCAST, ty: vt, aux: 0, a: s8, b: VNONE, c: VNONE }, l);
        let i2 = self.vi(b, Inst { op: O_ADD, ty: it, aux: 0, a: vi_, b: vl, c: 0 }, l);
        let k2 = self.vi(b, Inst { op: O_ADD, ty: it, aux: 0, a: vk_, b: cnt, c: 0 }, l);
        let ie2 = self.vi(b, Inst { op: O_ADD, ty: it, aux: 0, a: i2, b: vl, c: 0 }, l);
        let c1 = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_ULE, a: ie2, b: n, c: 0 }, l);
        let ke2 = self.vi(b, Inst { op: O_ADD, ty: it, aux: 0, a: k2, b: vl2, c: 0 }, l);
        let c2 = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_ULE, a: ke2, b: len, c: 0 }, l);
        let more = self.vi(b, Inst { op: O_AND, ty: T_I8, aux: 0, a: c1, b: c2, c: 0 }, l);
        let nx = [i2, k2, old2];
        let again = b.edge(bv, nx[0..3]);
        let hx = ast::pick(first_i, [i2, k2], [k2, i2]);
        let out = b.edge(h, hx[0..2]);
        let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: more, b: again, c: out }, l);
        self.vblock(b, bv, sv, vp, 3, fl | BLOCK_NOVEC, p);
        // The preheader enters `bc` with the loop's first values; the loop vectorizes no more.
        let ent = b.edge(bc, none);
        if fp == F_JMP {
            b.insts.index_mut(tp as usize).a = ent;
        } else if pe == pt.b {
            b.insts.index_mut(tp as usize).b = ent;
        } else {
            b.insts.index_mut(tp as usize).c = ent;
        }
        b.blocks.index_mut(h as usize).flags |= BLOCK_NOVEC;
        return true;
    }

    // Body value `v` of `compress_loop` (body block `bb`) as its vector: its copy (`vmap`), else its splat.
    const fn vmapped(
        self: &Self,
        b: &Body,
        bb: u32,
        vmap: &Vector<Value>,
        inv: &Vector<Value>,
        spl: &Vector<Value>,
        v: Value,
    ) Value {
        if self.in_body(b, bb, v) {
            return vmap[(v - b.blocks[bb as usize].start) as usize];
        }
        for q in 0..inv.len() {
            if inv[q] == v {
                return spl[q];
            }
        }
        return VNONE;
    }

    // The end of scan `ls`'s first block past 16 bytes, of which lanes `x0` leave, `ml` lanes before the first
    // element: those made to stay (each lane's index against theirs), then on along edge `to_v` when no lane
    // leaves, else along `to_xm`. The mask of the lanes that leave.
    fn scan_first(self: &mut Self, b: &mut Body, ls: &ScanLane, x0: Value, ml: Value, to_v: u32, to_xm: u32, l: u32) Value {
        let vt = ls.vt;
        let ty = lane_type(vt);
        let n = lanes(vt);
        let it = b.type_of(ml);
        let lb = type_bits(ty, 8);
        let w = b.words.len() as u32;
        let nw = (n * lb + 63) / 64;
        b.words.resize_default(b.words.len() + nw as usize);
        for k in 0..n {
            let bit = (k * lb) as u64;
            let at = (w as u64 + bit / 64) as usize;
            b.words[at] = b.words[at] | k as u64 << bit % 64;
        }
        let iota = self.vi(b, Inst { op: O_WCONST, ty: vt, aux: 0, a: w, b: nw, c: VNONE }, l);
        let mlt = if ty == it {
            ml
        } else {
            self.vi(b, Inst { op: O_TRUNC, ty: ty, aux: 0, a: ml, b: VNONE, c: VNONE }, l)
        };
        let ms = self.vi(b, Inst { op: O_SPLAT, ty: vt, aux: 0, a: mlt, b: VNONE, c: VNONE }, l);
        let after = self.vi(b, Inst { op: O_VCMP, ty: ls.mt, aux: C_UGE, a: iota, b: ms, c: 0 }, l);
        let s1 = self.vi(b, Inst { op: O_AND, ty: ls.mt, aux: 0, a: x0, b: after, c: 0 }, l);
        let on0 = self.scan_stays(b, ls, s1, l);
        let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: on0, b: to_v, c: to_xm }, l);
        return s1;
    }

    // The bits of lane mask `x` of 16 bytes as a 64-bit integer: a bit a byte where the target makes them in
    // one instruction (`vmsk`: the bytes' signs, `vop.lt` with 0), else a nibble a byte (`nibbles`).
    fn scan_bits(self: &mut Self, b: &mut Body, x: Value, l: u32) Value {
        if !self.vmsk {
            return self.nibbles(b, x, l);
        }
        let bt = vec_type(T_I8, 16);
        let y = if b.type_of(x) == bt {
            x
        } else {
            self.vi(b, Inst { op: O_BITCAST, ty: bt, aux: 0, a: x, b: VNONE, c: VNONE }, l)
        };
        let z = self.vsplat_const(b, bt, 0, l);
        let ops = [y, z];
        let at = b.pool_list(ops[0..2]);
        let code = (core::OP_SIMD + core::SIMD_CMP_LT as u32) as u16 | VOP_SIGNED;
        let m = self.vi(b, Inst { op: O_VOP, ty: T_I16, aux: code, a: at, b: 2, c: VNONE }, l);
        return self.vi(b, Inst { op: O_ZEXT, ty: T_I64, aux: 0, a: m, b: VNONE, c: VNONE }, l);
    }

    // The bits of lane mask `x` of 16 bytes as a 64-bit integer, a nibble a byte (byte `k` in bits `4 * k` on):
    // its 2-byte lanes shifted right by 4 and truncated to bytes (arm64 USHR and XTN, x86-64 PSRLW and
    // PACKUSWB, wasm32 `i16x8.shr_u` and `i8x16.narrow_i16x8_u`), which arm64 and wasm32 make with no lane
    // mask instruction (x86-64's PMOVMSKB).
    fn nibbles(self: &mut Self, b: &mut Body, x: Value, l: u32) Value {
        let ht = vec_type(T_I16, 8);
        let h = self.vi(b, Inst { op: O_BITCAST, ty: ht, aux: 0, a: x, b: VNONE, c: VNONE }, l);
        let k4 = self.vsplat_const(b, ht, 4, l);
        let sh = self.vi(b, Inst { op: O_LSHR, ty: ht, aux: 0, a: h, b: k4, c: 0 }, l);
        let nt = vec_type(T_I8, 8);
        let nr = self.vi(b, Inst { op: O_TRUNC, ty: nt, aux: 0, a: sh, b: VNONE, c: VNONE }, l);
        return self.vi(b, Inst { op: O_BITCAST, ty: T_I64, aux: 0, a: nr, b: VNONE, c: VNONE }, l);
    }

    // The end of scan `ls`'s block at counter `j` whose lanes that leave set bits of `w` (`bits` a byte, a
    // power of two), one or more: the loop at the first one's element, `ctz(w) / bits` bytes on.
    fn scan_at(self: &mut Self, b: &mut Body, ls: &ScanLane, w: Value, bits: u32, j: Value, l: u32) {
        let tz = self.vi(b, Inst { op: O_CTZ, ty: T_I64, aux: CNT_NONZERO, a: w, b: VNONE, c: VNONE }, l);
        self.scan_go(b, ls, tz, bits.trailing_zeros() as u32, j, l);
    }

    // The loop of scan `ls` at the element `bit >> s` bytes past the block at counter `j` (an index: elements).
    fn scan_go(self: &mut Self, b: &mut Body, ls: &ScanLane, bit: Value, s0: u32, j: Value, l: u32) {
        let s = s0 + ast::pick(ls.pa == NONE, 0u32, ls.e.trailing_zeros() as u32);
        let ks = self.vconst(b, T_I64, s, l);
        let by = self.vi(b, Inst { op: O_LSHR, ty: T_I64, aux: 0, a: bit, b: ks, c: 0 }, l);
        let qt = b.type_of(j);
        let ct = ast::pick(ls.pa == NONE, int_type(ls.ptr), qt);
        let d = if ct == T_I64 {
            by
        } else {
            self.vi(b, Inst { op: O_TRUNC, ty: ct, aux: 0, a: by, b: VNONE, c: VNONE }, l)
        };
        let qx = if ls.pa == NONE {
            self.vi(b, Inst { op: O_PTRADD, ty: T_PTR, aux: 1, a: j, b: d, c: 0 }, l)
        } else {
            self.vi(b, Inst { op: O_ADD, ty: qt, aux: 0, a: j, b: d, c: 0 }, l)
        };
        let mut at = Vector::<Value>::new();
        for _ in 0..ls.nargs {
            at.push(qx);
        }
        let eh = b.edge(ls.to, &at);
        let _ = self.vi(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: eh, b: 0, c: 0 }, l);
    }

    // The address of the element at counter `j` of scan `ls`'s kind: `ba + j * e + off`, or `j + off`.
    fn scan_addr(self: &mut Self, b: &mut Body, j: Value, pa: u32, ba: Value, e: u32, off: i64, l: u32) Value {
        return self.vi(
            b,
            Inst {
                op: O_PTRADD,
                ty: T_PTR,
                aux: ast::pick(pa == NONE, 0u16, e as u16),
                a: ast::pick(pa == NONE, j, ba),
                b: ast::pick(pa == NONE, VNONE, j),
                c: off as u32,
            },
            l,
        );
    }

    // The aligned block of scan `ls` at counter `j` (`MEM_BLOCK`), each lane's test as the header's (`kind`;
    // the values from before the loop `inv` as the vectors `spl`): the vector of the test the header branches
    // on.
    fn scan_block(
        self: &mut Self,
        b: &mut Body,
        ls: &ScanLane,
        kind: &Vector<u8>,
        inv: &Vector<Value>,
        spl: &Vector<Value>,
        j: Value,
        l: u32,
    ) Value {
        let hb = b.blocks[ls.h as usize];
        let va = self.scan_addr(b, j, ls.pa, ls.ba, ls.e, ls.off, l);
        let vx = self.vi(b, Inst { op: O_LOAD, ty: ls.vt, aux: ls.aux, a: va, b: VNONE, c: 0 }, l);
        self.vmap.truncate(0);
        for i in hb.start..hb.start + hb.len - 1 {
            let t = b.insts[i as usize];
            let mut v = VNONE;
            if i == ls.ld {
                v = vx;
            } else if i != ls.pa {
                let ops = [t.a, t.b];
                let mut vs = [VNONE, VNONE];
                for k in 0..2usize {
                    let o = unsafe ops[k];
                    let mut m = VNONE;
                    if self.in_body(b, ls.h, o) {
                        m = self.vmap[(o - hb.start) as usize];
                    }
                    for k2 in 0..inv.len() {
                        if inv[k2] == o {
                            m = spl[k2];
                        }
                    }
                    unsafe {
                        vs[k] = m;
                    }
                }
                v = if t.op == O_ICMP {
                    self.vi(b, Inst { op: O_VCMP, ty: ls.mt, aux: t.aux, a: vs[0], b: vs[1], c: 0 }, l)
                } else {
                    let kt = ast::pick(kind[(i - hb.start) as usize] == SK_MASK, ls.mt, ls.vt);
                    self.vi(b, Inst { op: t.op, ty: kt, aux: 0, a: vs[0], b: vs[1], c: 0 }, l)
                };
            }
            self.vmap.push(v);
        }
        return self.vmap[(ls.test - hb.start) as usize];
    }

    // The lanes of test `m` of scan `ls` that leave: those false for a stay on the true side (of a
    // comparison, the opposite comparison), else the true.
    fn scan_leaves(self: &mut Self, b: &mut Body, ls: &ScanLane, m: Value, l: u32) Value {
        if !ls.stay_b {
            return m;
        }
        let t = b.insts[m as usize];
        if t.op == O_VCMP {
            return self.vi(b, Inst { op: O_VCMP, ty: t.ty, aux: opposite(t.aux), a: t.a, b: t.b, c: 0 }, l);
        }
        let ones = self.vsplat_const(b, ls.mt, ~0u64, l);
        return self.vi(b, Inst { op: O_XOR, ty: ls.mt, aux: 0, a: m, b: ones, c: 0 }, l);
    }

    // Whether no lane of mask `x` of scan `ls` leaves (`scan_leaves`): the `or` of its lanes 0, which a
    // target tests in the mask's register (`codegen::live::FOLD_ANY`).
    fn scan_stays(self: &mut Self, b: &mut Body, ls: &ScanLane, x: Value, l: u32) Value {
        let rl = lane_type(ls.mt);
        let rc = (core::OP_SIMD + core::SIMD_REDUCE_OR as u32) as u16;
        let red = [x];
        let at = b.pool_list(red[0..1]);
        let rv = self.vi(b, Inst { op: O_VOP, ty: rl, aux: rc, a: at, b: 1, c: VNONE }, l);
        let z = self.vconst(b, rl, 0, l);
        return self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_EQ, a: rv, b: z, c: 0 }, l);
    }

    // The counter of scan `ls`'s next block after the one at `j`.
    fn scan_next(self: &mut Self, b: &mut Body, ls: &ScanLane, j: Value, l: u32) Value {
        let vb = type_bytes(ls.vt, 8);
        if ls.pa == NONE {
            return self.vi(b, Inst { op: O_PTRADD, ty: T_PTR, aux: 0, a: j, b: VNONE, c: vb }, l);
        }
        let qt = b.type_of(j);
        let k = self.vconst(b, qt, vb / ls.e, l);
        return self.vi(b, Inst { op: O_ADD, ty: qt, aux: 0, a: j, b: k, c: 0 }, l);
    }

    // The end of scan `ls`'s block at counter `j` of which lanes `leave` leave (`scan_leaves`), one or
    // more: the loop at the first one's element. Its lane: the lowest set bit of the mask's 8-byte words
    // (`ctz`), the last word's when no other has one, over 8 bits a byte.
    fn scan_exit(self: &mut Self, b: &mut Body, ls: &ScanLane, leave: Value, j: Value, l: u32) {
        let vb = type_bytes(ls.vt, 8);
        let wt = vec_type(T_I64, vb / 8);
        let w = self.vi(b, Inst { op: O_BITCAST, ty: wt, aux: 0, a: leave, b: VNONE, c: VNONE }, l);
        let z = self.vconst(b, T_I64, 0, l);
        let mut r = VNONE;
        let mut k = vb / 8;
        while k > 0 {
            k -= 1;
            let wk = self.vi(b, Inst { op: O_VEXTRACT, ty: T_I64, aux: k as u16, a: w, b: VNONE, c: VNONE }, l);
            let tz = self.vi(b, Inst { op: O_CTZ, ty: T_I64, aux: 0, a: wk, b: VNONE, c: VNONE }, l);
            let kb = self.vconst(b, T_I64, 64 * k as u64, l);
            let bit = self.vi(b, Inst { op: O_ADD, ty: T_I64, aux: 0, a: tz, b: kb, c: 0 }, l);
            r = if r == VNONE {
                bit
            } else {
                let nz = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_NE, a: wk, b: z, c: 0 }, l);
                self.vi(b, Inst { op: O_SELECT, ty: T_I64, aux: 0, a: nz, b: bit, c: r }, l)
            };
        }
        // Bits to bytes (a pointer's step), or to elements (an index).
        self.scan_go(b, ls, r, 3, j, l);
    }

    // Whether load `t` of a loop counting down from `start` (VNONE: unknown) reads the element below the
    // counter of a slice `start` long: through `ptr + (i - 1) * size`, or `ptr + i * size` less the size,
    // `ptr` and `start` the loads of one slice's two words. Every element below `start` may then be read.
    const fn counted_down(self: &Self, b: &Body, t: Inst, start: Value, ptr: u32) bool {
        let a = b.insts[t.a as usize];
        if start == VNONE || (start & VFLAG) != 0 || a.op != O_PTRADD || scale_of(a) != type_bytes(t.ty, ptr) || (a.a & (VPARAM | VFLAG)) != 0 || a.b == VNONE {
            return false;
        }
        let off = (a.c as i32) as i64 + (t.c as i32) as i64;
        let below = (a.b & (VPARAM | VFLAG)) == 0 && down_by_one(b, b.insts[a.b as usize], self.viv) && off == 0 || a.b == self.viv && off == -(type_bytes(
            t.ty,
            ptr,
        ) as i64);
        if !below {
            return false;
        }
        let pl = b.insts[a.a as usize];
        if pl.op == O_SLOTADDR {
            let stop = top_of(b, start, type_bits(b.type_of(start), ptr), ZERO_DEPTH);
            let eb = type_bytes(t.ty, ptr) as u64;
            return stop > 0 && stop <= 0x10000000 && stop * eb <= b.slots[pl.a as usize].size as u64;
        }
        return min_of_len(b, start, pl, ptr, GUARD_MIN);
    }

    // Whether store `s` and access `o` through one base `d` bytes apart (both `base + i * step`) keep their
    // order in the vector loop: `o` a load, its elements no wider than the step; ahead of the store (`d` > 0)
    // and before it in the body, it reads each element before any iteration writes it; behind it by at least
    // a vector loop's iterations, it reads what an earlier vector iteration wrote (the dependence distance);
    // at another element of each step (a group's other field), it reads no byte any iteration writes.
    const fn distance_ok(self: &Self, b: &Body, s: u32, o: u32, d: i64) bool {
        let st = b.insts[s as usize];
        let ot = b.insts[o as usize];
        let step = self.stride(b, st.a) as i64;
        if ot.op != O_LOAD || step < type_bytes(ot.ty, 8) as i64 || step < type_bytes(b.type_of(st.b), 8) as i64 {
            return false;
        }
        // Never the same bytes: `d` modulo the step puts the load's element past the store's, and before the
        // next step's store.
        let r = d.rem_euclid(step);
        if r >= type_bytes(b.type_of(st.b), 8) as i64 && r <= step - type_bytes(ot.ty, 8) as i64 {
            return true;
        }
        if self.vrev {
            return false;
        }
        if d > 0 {
            return o < s || !self.vexit && self.ahead_load(b, o) != NONE;
        }
        return -d >= (self.vlanes * self.vnv) as i64 * step;
    }

    // For load `o` of the plan, through `base + i * step`: the first store through that base the body runs
    // before it when the load reads an element ahead of each such store (it reads each element before any
    // iteration writes it) and its address comes before that store, so the vector loop loads it before
    // the store (`vlord`); `o` when no such store comes before it; NONE otherwise.
    const fn ahead_load(self: &Self, b: &Body, o: u32) u32 {
        let ot = b.insts[o as usize];
        let oa = b.insts[ot.a as usize];
        let mut first = o;
        for y in 0..self.vacc.len() {
            let s = self.vacc[y];
            let st = b.insts[s as usize];
            if st.op != O_STORE || s > o || b.insts[st.a as usize].a != oa.a {
                continue;
            }
            let sa = b.insts[st.a as usize];
            let d = (oa.c as i32) as i64 + (ot.c as i32) as i64 - (sa.c as i32) as i64 - (st.c as i32) as i64;
            if sa.aux != oa.aux || d <= 0 {
                return NONE;
            }
            first = first.min(s);
        }
        return ast::pick(first == o || !self.in_body(b, self.latch, ot.a) || ot.a < first, first, NONE);
    }

    // Whether accesses `x` and `y` touch different bytes in every iteration of the loop at hand
    // (`cl`): different classes, neither CL_MANY nor a scope's whose roots the loop holds, each in the
    // other's scope.
    const fn apart(self: &Self, cl: Classes, x: u32, y: u32) bool {
        let ox = obj_at(cl, self.orig(x));
        let oy = obj_at(cl, self.orig(y));
        if ox != oy && (ox != NONE && oy != NONE || private_obj(ox) || private_obj(oy)) {
            return true;
        }
        let cx = class_at(cl, self.orig(x));
        let cy = class_at(cl, self.orig(y));
        return cx != cy && self.scope_ok(cl, cx, y) && self.scope_ok(cl, cy, x);
    }

    // Whether class `c` keeps apart, for the loop at hand, an access in it from instruction `i`'s: no
    // CL_MANY, and a scope's when its roots are outside the loop and `i` is in its copy.
    const fn scope_ok(self: &Self, cl: Classes, c: u8, i: u32) bool {
        if c >= CL_MANY {
            return false;
        }
        if c < 64 && (cl.scoped >> c as u64 & 1) == 0 {
            return true;
        }
        let r = cl.root[c as usize];
        let o = self.orig(i);
        let m = if o as usize < cl.member.len() {
            cl.member[o as usize]
        } else {
            0u64
        };
        return r != NONE && !self.inl[r as usize] && (m >> c as u64 & 1) != 0;
    }

    // Vectorize loop `h` (preheader `p`, body `u`) as planned, `nv` vectors interleaved. The preheader
    // enters a guard that runs the vector loop or enters the loop through a new preheader: a block that
    // branches on the count, then one of the range and alignment checks, when the plan has any. The vector
    // loop's exit reduces its accumulators and enters the loop with the iterations left. With a count whose
    // lanes are narrower than its sum (`count_red`), the guard takes at most the iterations the count's
    // accumulators hold (`lane_cap`), and the exit enters the guard again after that many.
    fn vectorize(self: &mut Self, b: &mut Body, h: u32, p: u32, u: u32, nv: u32) {
        self.wide = self.wide || !self.vone && self.vlanes * self.vsz > self.vmax;
        self.vdummy = NONE;
        let hb = b.blocks[h as usize];
        // A loop an earlier round refused (`report`) vectorizes now.
        if self.report && !self.vone {
            let vl = b.lines[b.locs[hb.start as usize] as usize];
            self.unreject(vl);
            if (hb.flags & BLOCK_EPI) == 0 {
                self.vectorized.push(VecEvent { loc: vl, lanes: self.vlanes, copies: nv, kind: "loop" });
            }
        }
        // The flags the new blocks take: no `BLOCK_EPI`, which only `h` keeps.
        let hf = hb.flags & ~BLOCK_EPI;
        let ub = b.blocks[u as usize];
        let l0 = b.locs[hb.start as usize];
        let qt = b.params[(self.viv & ~VPARAM) as usize];
        let step = self.vlanes * nv;
        let nred = self.vred.len() as u32;
        let nfo = self.vfop.len() as u32;
        let ks = self.vqk.trailing_zeros();
        // The most iterations the vectors run per entry of the guard, 0 for no bound: as many vector
        // iterations as each count's accumulators hold masks (`lane_cap`). No bound either where the
        // counter's type holds no more iterations, or the loop runs no more: at most its bound's greatest
        // value counting up (from 0 or above when signed, `vplan`), its start's counting down (`top_of`).
        let mut cap: u64 = 0;
        for r in 0..nred {
            if self.count_red(r) {
                cap = lane_cap(cap, self.acc_ty(b, r), b.params[(self.vred[r as usize] & ~VPARAM) as usize]);
            }
        }
        let mut most = cap * step as u64;
        let from = b.edge_arg(term(b, p).a, (self.viv & ~VPARAM) - hb.param_start);
        let far = top_of(b, ast::pick(self.vrev, from, self.vn), type_bits(qt, 8), 4);
        if most > mask_of(type_bits(qt, 8)) / self.vqk as u64 || far <= most {
            most = 0;
        }
        self.vmt = self.masked_tail(b, u, nv);
        let (min_trip, _) = if !self.vrev && self.vqk == 1 && !self.vstrided {
            assumed_trip_bounds(b, p, from, self.vn, self.vsigned, type_bits(qt, 8))
        } else {
            (0u64, u64::MAX)
        };
        let exact_div = !self.vrev && !self.vexit && self.vqk == 1 && !self.vstrided && most == 0 && !is_const(
            b,
            self.vn,
        ) && is_const(b, from) && (raw_const(b, from) & mask_of(type_bits(qt, 8))) == 0 && assumed_divisible(
            b,
            p,
            self.vn,
            step,
        );
        if exact_div {
            self.vtail = false;
            self.vmt = false;
        }
        // A constant count of iterations, from a constant start, that the vector iterations divide ends with
        // them: no overlapping or masked last one, and the loop that runs the rest runs no iteration.
        if self.vtail || self.vmt {
            let init = b.edge_arg(term(b, p).a, (self.viv & ~VPARAM) - hb.param_start);
            let top = 1u64 << (type_bits(qt, 8) - 1) as u64;
            if is_const(b, init) && is_const(b, self.vn) {
                let (i, n) = (
                    raw_const(b, init) & mask_of(type_bits(qt, 8)),
                    raw_const(b, self.vn) & mask_of(type_bits(qt, 8))
                );
                if i <= n && n < top && (n - i) % step as u64 == 0 {
                    self.vtail = false;
                    self.vmt = false;
                }
            }
        }
        // A constant count, from a constant start counting up by one, of one vector iteration's lanes and
        // fewer than two: the vector loop runs once, its back edge never (the copies' loads then forward).
        let mut once = false;
        {
            let init = b.edge_arg(term(b, p).a, (self.viv & ~VPARAM) - hb.param_start);
            if !self.vrev && !self.vexit && self.vqk == 1 && !self.vstrided && is_const(b, init) && is_const(b, self.vn) {
                let m = mask_of(type_bits(qt, 8));
                let (i, n) = (raw_const(b, init) & m, raw_const(b, self.vn) & m);
                once = i <= n && n - i >= step as u64 && n - i < 2 * step as u64;
            }
        }
        // Whether the guard checks ranges or alignments: a block of their own, after the count's branch.
        let mut checks = self.vca.len() != 0 || self.vblk.len() != 0;
        for k in 0..self.lcl.len() {
            checks = checks || self.lcl[k] >= ub.start && self.lcl[k] < ub.start + ub.len;
        }
        // The block numbers: guard, (its checks,) vector preheader, vector loop, (with an early exit, the
        // vector loop's latch,) vector exit, the loop's new preheader.
        let g = b.blocks.len() as u32;
        let vp = g + 1 + checks as u32;
        let vl = vp + 1;
        let lb = vp + 2;
        let vx = vp + 2 + self.vexit as u32;
        let sp = vx + 1;
        // The guard: the header's parameters; the count of iterations the vectors run, and the checks.
        let gps = self.vblock_params(b, h);
        let gstart = b.insts.len() as u32;
        let i0 = VPARAM | gps + (self.viv & ~VPARAM) - hb.param_start;
        let lt = if self.vrev && self.vsigned {
            self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_SLT, a: self.vn, b: i0, c: 0 }, l0)
        } else {
            self.vi(
                b,
                Inst { op: O_ICMP, ty: T_I8, aux: ast::pick(self.vsigned, C_SLT, C_ULT), a: i0, b: self.vn, c: 0 },
                l0,
            )
        };
        let mut d = if self.vrev {
            i0
        } else {
            self.vi(b, Inst { op: O_SUB, ty: qt, aux: 0, a: self.vn, b: i0, c: 0 }, l0)
        };
        if self.vqk > 1 {
            // The iterations from `i0` by `k` below `n`: ((n - i0 - 1) / k) + 1 (`i0 < n`);
            // for non-power-of-two `k`, leave 1 iteration to the scalar tail so `i0 + cnt * k` never wraps.
            let one = self.vconst(b, qt, 1, l0);
            let d1 = self.vi(b, Inst { op: O_SUB, ty: qt, aux: 0, a: d, b: one, c: 0 }, l0);
            if self.vqk.is_power_of_two() {
                let sh = self.vconst(b, qt, ks as u64, l0);
                let d2 = self.vi(b, Inst { op: O_LSHR, ty: qt, aux: 0, a: d1, b: sh, c: 0 }, l0);
                d = self.vi(b, Inst { op: O_ADD, ty: qt, aux: 0, a: d2, b: one, c: 0 }, l0);
            } else {
                let kv = self.vconst(b, qt, self.vqk, l0);
                d = self.vi(b, Inst { op: O_UDIV, ty: qt, aux: 0, a: d1, b: kv, c: 0 }, l0);
            }
        }
        if self.vstrided && !self.vrev && (self.vqk == 1 || self.vqk.is_power_of_two()) {
            // A strided load's last vector reads up to the next iteration's element: the loop runs the
            // last iteration, whose element is past every byte the vectors read (counting down, the loads
            // read whole groups: `group_start`).
            let one = self.vconst(b, qt, 1, l0);
            d = self.vi(b, Inst { op: O_SUB, ty: qt, aux: 0, a: d, b: one, c: 0 }, l0);
        }
        let z = self.vconst(b, qt, 0, l0);
        // Counting down unsigned from `i0`, the loop runs `i0` iterations; signed (`i0 >s 0`), `max(i0, 0)`.
        let mut trips = if self.vrev && !self.vsigned || !self.vrev && self.vqk == 1 && !self.vstrided && min_trip >= 1 {
            d
        } else {
            self.vi(b, Inst { op: O_SELECT, ty: qt, aux: 0, a: lt, b: d, c: z }, l0)
        };
        if most != 0 {
            trips = self.at_most(b, trips, most, l0);
        }
        // The trips the vector iterations take: a multiple of the step (a mask for a power of 2; else less
        // the remainder: the copies of a modulo address, `vcopies`).
        let cnt = if exact_div {
            trips
        } else if step.is_power_of_two() {
            let mk = self.vconst(b, qt, ~((step - 1) as u64) & mask_of(type_bits(qt, 8)), l0);
            self.vi(b, Inst { op: O_AND, ty: qt, aux: 0, a: trips, b: mk, c: 0 }, l0)
        } else {
            let sv = self.vconst(b, qt, step, l0);
            let rem = self.vi(b, Inst { op: O_UREM, ty: qt, aux: 0, a: trips, b: sv, c: 0 }, l0);
            self.vi(b, Inst { op: O_SUB, ty: qt, aux: 0, a: trips, b: rem, c: 0 }, l0)
        };
        // Check whether a proved-exact vector loop can jump directly to `h`'s exit block (skipping `sp -> h`).
        let direct_exit = if exact_div && !checks {
            self.clean_exit_edge(b, h)
        } else {
            NONE
        };
        let always_vec = !checks && !self.vmt && most == 0 && min_trip >= step as u64;
        // With a masked last iteration, any iteration enters the vectors (under a run-time test of SVE,
        // `vsve`, the test before it sends the rest to the scalar loop where the processor lacks it).
        let mut ok = self.vi(
            b,
            Inst { op: O_ICMP, ty: T_I8, aux: C_NE, a: ast::pick(self.vmt, trips, cnt), b: z, c: 0 },
            l0,
        );
        self.args.truncate(0);
        for q in 0..hb.param_len as u32 {
            self.args.push(VPARAM | gps + q);
        }
        let none: []Value = [];
        // The count's own branch ends the guard block; the checks follow in a block of their own, so they
        // and the addresses they compare run only where the vectors have iterations.
        if checks {
            let to_sp = b.edge(sp, &self.args);
            let to_checks = b.edge(g + 1, none);
            let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: ok, b: to_checks, c: to_sp }, l0);
            self.vblock(b, g, gstart, gps, hb.param_len, hf, p);
            ok = VNONE;
        }
        self.vinvp.truncate(0);
        let cstart = b.insts.len() as u32;
        if checks {
            for i in ub.start..ub.start + ub.len - 1 {
                if self.vk[(i - ub.start) as usize] == VK_INVP {
                    let s = self.vi(b, b.insts[i as usize], b.locs[i as usize]);
                    self.vinvp.push((i, s));
                }
            }
        }
        for k in 0..self.vca.len() {
            let (alo, ahi) = self.vrange(b, self.vca[k], i0, l0);
            let (blo, bhi) = self.vrange(b, self.vcb[k], i0, l0);
            let c1 = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_ULE, a: ahi, b: blo, c: 0 }, l0);
            let c2 = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_ULE, a: bhi, b: alo, c: 0 }, l0);
            let apart = self.vi(b, Inst { op: O_OR, ty: T_I8, aux: 0, a: c1, b: c2, c: 0 }, l0);
            ok = self.both(b, ok, apart, l0);
        }
        // A side's load's first element aligned to a vector's bytes (`lcl`): each copy's block holds the
        // elements its lanes read.
        for k in 0..self.lcl.len() {
            if self.lcl[k] < ub.start || self.lcl[k] >= ub.start + ub.len {
                continue;
            }
            let it = self.vblkt;
            let (lo, _) = self.vrange(b, self.lcl[k], i0, l0);
            let ai = self.vi(b, Inst { op: O_PTRTOINT, ty: it, aux: 0, a: lo, b: VNONE, c: VNONE }, l0);
            let km = self.vconst(b, it, self.vlanes * type_bytes(b.insts[self.lcl[k] as usize].ty, 8) - 1, l0);
            let mis = self.vi(b, Inst { op: O_AND, ty: it, aux: 0, a: ai, b: km, c: 0 }, l0);
            let z0 = self.vconst(b, it, 0, l0);
            let al = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_EQ, a: mis, b: z0, c: 0 }, l0);
            ok = self.both(b, ok, al, l0);
        }
        // An aligned-block load's first element aligned to the bytes one vector iteration reads of it: each
        // block then holds an element the loop reads.
        for k in 0..self.vblk.len() {
            let it = self.vblkt;
            let (lo, _) = self.vrange(b, self.vblk[k], i0, l0);
            let ai = self.vi(b, Inst { op: O_PTRTOINT, ty: it, aux: 0, a: lo, b: VNONE, c: VNONE }, l0);
            let gb = step * type_bytes(b.insts[self.vblk[k] as usize].ty, 8);
            let km = self.vconst(b, it, gb - 1, l0);
            let mis = self.vi(b, Inst { op: O_AND, ty: it, aux: 0, a: ai, b: km, c: 0 }, l0);
            let z0 = self.vconst(b, it, 0, l0);
            let al = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_EQ, a: mis, b: z0, c: 0 }, l0);
            ok = self.both(b, ok, al, l0);
        }
        let to_sp = if direct_exit != NONE {
            self.mapped_exit_edge(b, h, direct_exit, gps, true)
        } else {
            b.edge(sp, &self.args)
        };
        let to_vp = b.edge(vp, none);
        if always_vec {
            let _ = self.vi(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: to_vp, b: 0, c: 0 }, l0);
        } else {
            let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: ok, b: to_vp, c: to_sp }, l0);
        }
        if checks {
            self.vblock(b, g + 1, cstart, b.params.len() as u32, 0, hf, g);
        } else {
            self.vblock(b, g, gstart, gps, hb.param_len, hf, p);
        }
        // The vector preheader: the end of the vector iterations, the splats, the accumulators' start.
        let pstart = b.insts.len() as u32;
        // The counter's end: the iterations times its step.
        let cu = if self.vqk > 1 && self.vqk.is_power_of_two() {
            let sh = self.vconst(b, qt, ks as u64, l0);
            self.vi(b, Inst { op: O_SHL, ty: qt, aux: 0, a: cnt, b: sh, c: 0 }, l0)
        } else if self.vqk > 1 {
            let kv = self.vconst(b, qt, self.vqk, l0);
            self.vi(b, Inst { op: O_MUL, ty: qt, aux: 0, a: cnt, b: kv, c: 0 }, l0)
        } else {
            cnt
        };
        let iend = if exact_div && self.vqk == 1 {
            self.vn
        } else {
            self.vi(b, Inst { op: ast::pick(self.vrev, O_SUB, O_ADD), ty: qt, aux: 0, a: i0, b: cu, c: 0 }, l0)
        };
        // The counter after the most iterations (`most`): there the accumulators hold no mask more.
        let lim = if most != 0 {
            let mv = self.vconst(b, qt, most * self.vqk as u64, l0);
            self.vi(b, Inst { op: ast::pick(self.vrev, O_SUB, O_ADD), ty: qt, aux: 0, a: i0, b: mv, c: 0 }, l0)
        } else {
            VNONE
        };
        self.vpowers(b, u, nv, l0);
        self.vinv.truncate(0);
        self.vspl.truncate(0);
        fill(&mut self.vmap, (nv * ub.len) as usize, VNONE);
        if !checks {
            for i in ub.start..ub.start + ub.len - 1 {
                if self.vk[(i - ub.start) as usize] == VK_INVP {
                    let s = self.vi(b, b.insts[i as usize], b.locs[i as usize]);
                    self.vinvp.push((i, s));
                }
            }
        }
        for i in ub.start..ub.start + ub.len - 1 {
            let x = (i - ub.start) as usize;
            if self.vk[x] == VK_INV {
                let s = self.vi(b, b.insts[i as usize], b.locs[i as usize]);
                self.vsplat(b, u, s, l0);
                let sv = self.vval(b, u, 0, s);
                for c in 0..nv {
                    self.vmap[(c * ub.len) as usize + x] = sv;
                }
            }
        }
        for i in ub.start..ub.start + ub.len - 1 {
            let x = (i - ub.start) as usize;
            let t = b.insts[i as usize];
            // A reduction's update reads its parameter and a lane value: no splat; nor does a select's
            // condition from outside the loop, which picks a side for every lane.
            if self.vid[x] != 0 {
                // An idiom's narrow operands from outside the loop.
                self.vsplat(b, u, self.vida[x], l0);
                self.vsplat(b, u, self.vidb[x], l0);
                continue;
            }
            if self.vk[x] == VK_LM {
                let mut m: usize = 0;
                while self.vlma[m] != i {
                    m += 1;
                }
                let xv = ast::pick(self.vlminv[m], t.c, t.b);
                if xv != self.viv {
                    self.vsplat(b, u, xv, l0);
                }
                continue;
            }
            if self.vk[x] == VK_RED && self.vwa[self.red_of(i) as usize] != 0 {
                self.vsplat(b, u, self.vrn[self.red_of(i) as usize], l0);
                continue;
            }
            if self.vk[x] == VK_RED && self.vcw[self.red_of(i) as usize] != VNONE {
                self.vsplat(b, u, self.cond_other(b, i), l0);
                continue;
            }
            if self.vk[x] == VK_LANE || self.vk[x] == VK_STORE || self.vk[x] == VK_MASK || self.vk[x] == VK_GADDR {
                let f = op_form(t.op);
                if t.op == O_STORE {
                    self.vsplat(b, u, t.b, l0);
                } else if t.op == O_SELECT {
                    self.vsplat(b, u, t.b, l0);
                    self.vsplat(b, u, t.c, l0);
                } else if t.op == O_FMA {
                    self.vsplat(b, u, t.a, l0);
                    self.vsplat(b, u, t.b, l0);
                    self.vsplat(b, u, t.c, l0);
                } else if t.op == O_CALL {
                    for q in 0..t.aux as u32 {
                        self.vsplat(b, u, b.pool[(t.c + q) as usize], l0);
                    }
                } else if self.vk[x] == VK_MASK && t.op == O_XOR && (self.kind(b, u, t.a) != VK_MASK || self.kind(
                    b,
                    u,
                    t.b,
                ) != VK_MASK) {
                    // Boolean NOT of a mask (`m ^ 1`): unary bitwise `O_NOT`, no splat needed.
                } else if t.op != O_LOAD {
                    if lv::operand_a(f) {
                        self.vsplat(b, u, t.a, l0);
                    }
                    if lv::operand_b(f) {
                        self.vsplat(b, u, t.b, l0);
                    }
                }
            }
        }
        // A counter that feeds only its step and the exit test (`counter_free`) counts the steps left down
        // to 0 from their sum: the loop runs at least once, and its steps reach 0 exactly. A constant count
        // counts up to its end, which a later round peels.
        let down = !self.vtail && !self.vmt && !self.vexit && !self.vctr && self.vivp.len() == 0 && !is_const(b, cnt) && self.counter_free(
            b,
            u,
        );
        self.carry(b, u, nv);
        let ncar = self.vcar.len() as u32;
        self.args.truncate(0);
        self.args.push(ast::pick(down, cu, i0));
        for r in 0..nred {
            let rt = b.params[(self.vred[r as usize] & ~VPARAM) as usize];
            let vt = self.acc_ty(b, r);
            // An ordered one starts from the start value; a min or max starts each lane at it, which it may
            // take again.
            let id = if self.vord[r as usize] {
                VPARAM | gps + (self.vred[r as usize] & ~VPARAM) - hb.param_start
            } else if self.vrel[r as usize] != 0 || self.vfr[r as usize] != 0 || self.vak.contains(
                &self.vred[r as usize],
            ) {
                let r0 = VPARAM | gps + (self.vred[r as usize] & ~VPARAM) - hb.param_start;
                self.vi(b, Inst { op: O_SPLAT, ty: vt, aux: 0, a: r0, b: VNONE, c: VNONE }, l0)
            } else {
                let idv = self.identity(b, self.red_op(b, r), rt);
                self.vsplat_const(b, vt, idv, l0)
            };
            for _ in 0..nv {
                self.args.push(id);
            }
        }
        // A recurrence's vector starts with the start value in its last lane (every lane).
        for r in 0..nfo {
            let pv = self.vfop[r as usize];
            let rt = b.params[(pv & ~VPARAM) as usize];
            let r0 = VPARAM | gps + (pv & ~VPARAM) - hb.param_start;
            self.args.push(
                self.vi(b, Inst { op: O_SPLAT, ty: self.lane_ty(rt), aux: 0, a: r0, b: VNONE, c: VNONE }, l0),
            );
        }
        // A carried accumulator's copies start as the slot holds them.
        for g in 0..ncar {
            let (ma, off, aux) = self.vcar[g as usize];
            let (base, ty) = self.car_at(b, u, ma);
            for c in 0..nv {
                let o = off + c * self.vlanes * type_bytes(ty, 8);
                self.args.push(
                    self.vi(
                        b,
                        Inst {
                            op: O_LOAD,
                            ty: self.lane_ty(ty),
                            aux: aux & ~(MEM_BOOL | MEM_RANGE),
                            a: base,
                            b: VNONE,
                            c: o,
                        },
                        l0,
                    ),
                );
            }
        }
        // Last-match carried selects (`VK_LM`): `(val = splat(r0), pos = splat(0))` per copy.
        let nlm = self.vlmp.len() as u32;
        for m in 0..nlm {
            let pv = self.vlmp[m as usize];
            let rt = b.params[(pv & ~VPARAM) as usize];
            let r0 = VPARAM | gps + (pv & ~VPARAM) - hb.param_start;
            let v0 = self.vi(b, Inst { op: O_SPLAT, ty: self.lane_ty(rt), aux: 0, a: r0, b: VNONE, c: VNONE }, l0);
            let p0 = self.vsplat_const(b, self.lane_ty(qt), 0u64, l0);
            for _ in 0..nv {
                self.args.push(v0);
                self.args.push(p0);
            }
        }
        let to_vl = b.edge(vl, &self.args);
        if self.vmt {
            // Fewer iterations than one vector's lanes: the masked one alone (`sp + 2`), past the test of
            // SVE (`sp + 1`) under a run-time one.
            let to_mt = b.edge(sp + ast::pick(self.vpred, 2u32, 1u32), &self.args);
            let any = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_NE, a: cnt, b: z, c: 0 }, l0);
            let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: any, b: to_vl, c: to_mt }, l0);
        } else {
            let _ = self.vi(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: to_vl, b: 0, c: 0 }, l0);
        }
        self.vblock(b, vp, pstart, b.params.len() as u32, 0, hf, g);
        // The vector loop: the counter, the accumulators; `nv` copies of the body's lanes, each instruction's
        // copies together (the copies' loads and stores next to each other pair).
        let vps = b.params.len() as u32;
        b.params.push(qt);
        for r in 0..nred {
            let pt = self.acc_ty(b, r);
            for _ in 0..nv {
                b.params.push(pt);
            }
        }
        for r in 0..nfo {
            b.params.push(self.lane_ty(b.params[(self.vfop[r as usize] & ~VPARAM) as usize]));
        }
        self.vcur.truncate(0);
        for g in 0..ncar {
            let (_, ty) = self.car_at(b, u, self.vcar[g as usize].0);
            for _ in 0..nv {
                self.vcur.push(VPARAM | b.params.len() as u32);
                b.params.push(self.lane_ty(ty));
            }
        }
        self.vlm_cur.truncate(0);
        for m in 0..nlm {
            let rt = b.params[(self.vlmp[m as usize] & ~VPARAM) as usize];
            for _ in 0..nv {
                self.vlm_cur.push(VPARAM | b.params.len() as u32);
                b.params.push(self.lane_ty(rt));
                self.vlm_cur.push(VPARAM | b.params.len() as u32);
                b.params.push(self.lane_ty(qt));
            }
        }
        let lstart = b.insts.len() as u32;
        let vi = VPARAM | vps;
        // Scalar copies: copy c's counter, `c` steps on from the loop's.
        self.vqc.truncate(0);
        for c in 0..ast::pick(self.vone, nv, 0u32) {
            self.vqc.push(
                if c == 0 {
                    vi
                } else {
                    let kc = self.vconst(b, qt, c * self.vqk, l0);
                    self.vi(b, Inst { op: ast::pick(self.vrev, O_SUB, O_ADD), ty: qt, aux: 0, a: vi, b: kc, c: 0 }, l0)
                },
            );
        }
        // The order: where the backend pairs accesses (`apairs`), each access's copies together (their loads
        // and stores next to each other pair); every other run of instructions copy by copy (a copy's values
        // die before the next copy's start), a run ending at the early exit's test.
        let end = ub.start + ub.len - 1;
        let split = if self.vexit && self.lsplit != NONE {
            ub.start + self.lsplit
        } else {
            NONE
        };
        // The body's order: a load ahead of the stores through its base before it, before the first of them
        // (`ahead_load`).
        self.vlord.truncate(0);
        for x in ub.start..end {
            self.vlord.push(x);
        }
        for y in 0..self.vacc.len() {
            let o = self.vacc[y];
            let first = if b.insts[o as usize].op == O_LOAD && !self.vexit {
                self.ahead_load(b, o)
            } else {
                NONE
            };
            if first == NONE || first == o {
                continue;
            }
            let mut zo: usize = 0;
            while self.vlord[zo] != o {
                zo += 1;
            }
            let mut zf: usize = 0;
            while self.vlord[zf] != first {
                zf += 1;
            }
            while zo > zf {
                self.vlord[zo] = self.vlord[zo - 1];
                zo -= 1;
            }
            self.vlord[zf] = o;
        }
        self.vic.truncate(0);
        let nb = self.vlord.len();
        let mut ri: usize = 0;
        // Each step takes at least one instruction of the body.
        while ri < nb {
            let mut j = ri + 1;
            if !self.apairs || !mem_op(b.insts[self.vlord[ri] as usize].op) {
                while j < nb && self.vlord[j] != split && (!self.apairs || !mem_op(b.insts[self.vlord[j] as usize].op)) {
                    j += 1;
                }
            }
            for c in 0..nv {
                for x in ri..j {
                    self.vic.push(c as u64 << 32 | self.vlord[x] as u64);
                }
            }
            ri = j;
        }
        let mut ls = self.vbody(b, hb, ub, u, nv, vps, vi, i0, gps, qt, split, vx, lb, lstart, hf, vp, l0);
        if self.vexit && (self.lsplit == NONE || self.lsplit == ub.len - 1) {
            ls = self.vexit_test(b, ub, nv, vps, vi, vx, lb, lstart, hf, vp, l0);
        }
        let sk = self.vconst(b, qt, step * self.vqk, l0);
        let vnext = self.vi(
            b,
            Inst { op: ast::pick(self.vrev || down, O_SUB, O_ADD), ty: qt, aux: 0, a: vi, b: sk, c: 0 },
            l0,
        );
        // An overlapping last iteration: on while below `n - k`, then the tail block (`sp + 1`) runs the
        // iteration at `n - k` once when elements are left; the counter's chain stays an add.
        let last = if self.vtail {
            self.vi(b, Inst { op: O_SUB, ty: qt, aux: 0, a: self.vn, b: sk, c: 0 }, l0)
        } else {
            VNONE
        };
        let more = if once && !self.vtail {
            self.vconst(b, T_I8, 0, l0)
        } else if self.vtail {
            self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_ULT, a: vnext, b: last, c: 0 }, l0)
        } else if down {
            let z = self.vconst(b, qt, 0, l0);
            self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_NE, a: vnext, b: z, c: 0 }, l0)
        } else {
            self.vi(
                b,
                Inst { op: O_ICMP, ty: T_I8, aux: ast::pick(self.vrev, C_UGT, C_ULT), a: vnext, b: iend, c: 0 },
                l0,
            )
        };
        self.args.truncate(0);
        self.args.push(vnext);
        for r in 0..nred {
            for c in 0..nv {
                let x = self.vrup[r as usize] - ub.start;
                // An ordered one's last copy holds its accumulator: in each parameter.
                let cc = ast::pick(self.vord[r as usize], nv - 1, c);
                self.args.push(self.vmap[(cc * ub.len + x) as usize]);
            }
        }
        for r in 0..nfo {
            self.args.push(self.vmap[((nv - 1) * ub.len + self.vfox[r as usize] - ub.start) as usize]);
        }
        for q in 0..self.vcur.len() {
            self.args.push(self.vcur[q]);
        }
        for q in 0..self.vlm_cur.len() {
            self.args.push(self.vlm_cur[q]);
        }
        let back = b.edge(vl, &self.args);
        // Out of the loop the counter is the vectors' end; past the overlapping iteration's tail block, `n`;
        // the masked iteration's test (`sp + 1`) takes the vectors' values.
        self.args[0] = ast::pick(self.vtail, vnext, iend);
        let out = b.edge(ast::pick(self.vtail || self.vmt, sp + 1, vx), &self.args);
        let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: more, b: back, c: out }, l0);
        if self.vexit {
            self.vblock(b, lb, ls, b.params.len() as u32, 0, hf, vl);
        } else {
            self.vblock(
                b,
                vl,
                lstart,
                vps,
                (1 + nred * nv + nfo + ncar * nv + 2 * nlm * nv) as u16,
                hf | BLOCK_NOVEC,
                vp,
            );
        }
        // The vector exit: the counter where the vectors stop; each reduction's accumulators combined and
        // reduced into its start value.
        let xq = b.params.len() as u32;
        b.params.push(qt);
        let xps = b.params.len() as u32;
        for r in 0..nred {
            let pt = self.acc_ty(b, r);
            for _ in 0..nv {
                b.params.push(pt);
            }
        }
        for r in 0..nfo {
            b.params.push(self.lane_ty(b.params[(self.vfop[r as usize] & ~VPARAM) as usize]));
        }
        let xcar = b.params.len() as u32;
        for g in 0..ncar {
            let (_, ty) = self.car_at(b, u, self.vcar[g as usize].0);
            for _ in 0..nv {
                b.params.push(self.lane_ty(ty));
            }
        }
        let xlm = b.params.len() as u32;
        for m in 0..nlm {
            let rt = b.params[(self.vlmp[m as usize] & ~VPARAM) as usize];
            for _ in 0..nv {
                b.params.push(self.lane_ty(rt));
                b.params.push(self.lane_ty(qt));
            }
        }
        let xstart = b.insts.len() as u32;
        // The carried accumulators' copies back into their slot, which the loop reads on.
        for g in 0..ncar {
            let (ma, off, aux) = self.vcar[g as usize];
            let (base, ty) = self.car_at(b, u, ma);
            for c in 0..nv {
                let o = off + c * self.vlanes * type_bytes(ty, 8);
                let v = VPARAM | xcar + g * nv + c;
                let _ = self.vi(b, Inst { op: O_STORE, ty: T_NONE, aux: aux, a: base, b: v, c: o }, l0);
            }
        }
        self.args.truncate(0);
        for q in 0..hb.param_len as u32 {
            let pv = VPARAM | hb.param_start + q;
            if pv == self.viv {
                self.args.push(VPARAM | xq);
                continue;
            }
            if self.vivp.contains(&pv) {
                let mut iv: usize = 0;
                while self.vivp[iv] != pv {
                    iv += 1;
                }
                let ty = b.params[(pv & ~VPARAM) as usize];
                let p0 = VPARAM | gps + (pv & ~VPARAM) - hb.param_start;
                let v = self.ind_at(b, qt, ty, p0, iv, VPARAM | xq, i0, l0);
                self.args.push(v);
                continue;
            }
            if self.vfop.contains(&pv) {
                // A recurrence: the last lane of the last vector the loop made.
                let mut r: u32 = 0;
                while self.vfop[r as usize] != pv {
                    r += 1;
                }
                let rt = b.params[(pv & ~VPARAM) as usize];
                let e = Inst {
                    op: O_VEXTRACT,
                    ty: rt,
                    aux: (self.vlanes - 1) as u16,
                    a: VPARAM | xps + nred * nv + r,
                    b: VNONE,
                    c: VNONE,
                };
                self.args.push(self.vi(b, e, l0));
                continue;
            }
            if self.vlmp.contains(&pv) {
                let mut m: u32 = 0;
                while self.vlmp[m as usize] != pv {
                    m += 1;
                }
                let rt = b.params[(pv & ~VPARAM) as usize];
                let mut bv = VPARAM | gps + (pv & ~VPARAM) - hb.param_start;
                let mut bp = self.vconst(b, qt, 0u64, l0);
                for c in 0..nv {
                    let vp_val = VPARAM | xlm + 2 * (m * nv + c);
                    let vp_pos = VPARAM | xlm + 2 * (m * nv + c) + 1;
                    for j in 0..self.vlanes {
                        let xv = self.vi(
                            b,
                            Inst { op: O_VEXTRACT, ty: rt, aux: j as u16, a: vp_val, b: VNONE, c: VNONE },
                            l0,
                        );
                        let xp = self.vi(
                            b,
                            Inst { op: O_VEXTRACT, ty: qt, aux: j as u16, a: vp_pos, b: VNONE, c: VNONE },
                            l0,
                        );
                        let take = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_UGT, a: xp, b: bp, c: 0 }, l0);
                        bv = self.vi(b, Inst { op: O_SELECT, ty: rt, aux: 0, a: take, b: xv, c: bv }, l0);
                        bp = self.vi(b, Inst { op: O_SELECT, ty: qt, aux: 0, a: take, b: xp, c: bp }, l0);
                    }
                }
                self.args.push(bv);
                continue;
            }
            let r = self.red_param(pv);
            if self.vam.contains(&pv) || self.vak.contains(&pv) {
                self.args.push(self.arg_exit(b, pv, xps, nv, l0));
                continue;
            }
            if self.vord[r as usize] {
                self.args.push(VPARAM | xps + r * nv);
                continue;
            }
            if self.count_red(r) {
                let r0 = VPARAM | gps + (pv & ~VPARAM) - hb.param_start;
                let minus = self.count_how(b, r).1;
                self.args.push(self.lanes_sum(b, r0, VPARAM | xps + r * nv, nv, minus, l0));
                continue;
            }
            let rt = b.params[(pv & ~VPARAM) as usize];
            let op = self.red_op(b, r);
            let vt = self.acc_ty(b, r);
            let rel = self.vrel[r as usize];
            let fr = self.vfr[r as usize];
            let mut acc = VPARAM | xps + r * nv;
            for c in 1..nv {
                acc = if fr != 0 {
                    let ops = [acc, VPARAM | xps + r * nv + c];
                    let at2 = b.pool_list(ops[0..2]);
                    self.vi(b, Inst { op: O_VOP, ty: vt, aux: self.red_code(b, r), a: at2, b: 2, c: VNONE }, l0)
                } else if rel != 0 {
                    self.vbeat(b, rel, VPARAM | xps + r * nv + c, acc, l0)
                } else {
                    self.vi(b, Inst { op: op, ty: vt, aux: 0, a: acc, b: VPARAM | xps + r * nv + c, c: 0 }, l0)
                };
            }
            if rel != 0 {
                // The extreme lane; the start value is in every lane already.
                let lo = rel == C_SLT || rel == C_ULT || rel == C_OLT;
                let code = (core::OP_SIMD + if is_float(rt) && lo {
                    core::SIMD_REDUCE_MIN_NUM
                } else if is_float(rt) {
                    core::SIMD_REDUCE_MAX_NUM
                } else if lo {
                    core::SIMD_REDUCE_MIN
                } else {
                    core::SIMD_REDUCE_MAX
                } as u32) as u16 | ast::pick(rel == C_SLT || rel == C_SGT, VOP_SIGNED, 0);
                let one = [acc];
                let at = b.pool_list(one[0..1]);
                self.args.push(self.vi(b, Inst { op: O_VOP, ty: rt, aux: code, a: at, b: 1, c: VNONE }, l0));
                continue;
            }
            let r0 = VPARAM | gps + (pv & ~VPARAM) - hb.param_start;
            if fr != 0 {
                // The lanes into one by halves (each lane with the one `s` away, `s` halving: every lane
                // then holds the extreme), lane 0 into the start value through the call.
                let t = b.insts[self.vrup[r as usize] as usize];
                let mut s = self.vlanes / 2;
                while s > 0 {
                    let w = self.vswap(b, acc, vt, s, l0);
                    let ops = [acc, w];
                    let at2 = b.pool_list(ops[0..2]);
                    acc = self.vi(b, Inst { op: O_VOP, ty: vt, aux: self.red_code(b, r), a: at2, b: 2, c: VNONE }, l0);
                    s /= 2;
                }
                let e = self.vi(b, Inst { op: O_VEXTRACT, ty: rt, aux: 0, a: acc, b: VNONE, c: VNONE }, l0);
                if t.op == O_SELECT {
                    // `ieee_red`: the lanes started at the start value, which their extreme takes again.
                    self.args.push(e);
                    continue;
                }
                let ops = [r0, e];
                let at2 = b.pool_list(ops[0..2]);
                self.args.push(self.vi(b, Inst { op: O_CALL, ty: rt, aux: 2, a: t.a, b: t.b, c: at2 }, l0));
                continue;
            }
            if self.vone {
                self.args.push(self.vi(b, Inst { op: op, ty: rt, aux: 0, a: r0, b: acc, c: 0 }, l0));
                continue;
            }
            let code = (core::OP_SIMD + if op == O_AND {
                core::SIMD_REDUCE_AND
            } else if op == O_OR {
                core::SIMD_REDUCE_OR
            } else if op == O_XOR {
                core::SIMD_REDUCE_XOR
            } else if op == O_MUL || op == O_FMUL {
                core::SIMD_REDUCE_MUL
            } else {
                core::SIMD_REDUCE_ADD
            } as u32) as u16;
            let one = [acc];
            let at = b.pool_list(one[0..1]);
            // A widening sum's lanes sum to a value of their width, which wraps as the sum of `rt`.
            let lt = lane_type(vt);
            let mut red = self.vi(b, Inst { op: O_VOP, ty: lt, aux: code, a: at, b: 1, c: VNONE }, l0);
            if lt != rt {
                red = self.vi(b, Inst { op: O_TRUNC, ty: rt, aux: 0, a: red, b: VNONE, c: VNONE }, l0);
            }
            // A flag's mask lanes (all ones or 0) reduce to the flag's 1 or 0.
            if self.vbo[r as usize] != 0 {
                let one = self.vconst(b, rt, 1, l0);
                red = self.vi(b, Inst { op: O_AND, ty: rt, aux: 0, a: red, b: one, c: 0 }, l0);
            }
            let sum = self.vi(b, Inst { op: op, ty: rt, aux: 0, a: r0, b: red, c: 0 }, l0);
            self.args.push(sum);
        }
        let to_sp2 = b.edge(sp, &self.args);
        // A float min or max of zero: the loop again from the start (`vzr`).
        let mut again = VNONE;
        for q in 0..hb.param_len as u32 {
            let pv = VPARAM | hb.param_start + q;
            if pv == self.viv || self.vivp.contains(&pv) || self.vfop.contains(&pv) || self.vlmp.contains(&pv) || !self.vzr[self.red_param(
                pv,
            ) as usize] {
                continue;
            }
            let rt = b.params[(pv & ~VPARAM) as usize];
            let z = self.vi(b, Inst { op: O_FCONST, ty: rt, aux: 0, a: 0, b: 0, c: VNONE }, l0);
            let e = self.vi(b, Inst { op: O_FCMP, ty: T_I8, aux: C_OEQ, a: self.args[q as usize], b: z, c: 0 }, l0);
            again = if again == VNONE {
                e
            } else {
                self.vi(b, Inst { op: O_OR, ty: T_I8, aux: 0, a: again, b: e, c: 0 }, l0)
            };
        }
        if again == VNONE && lim == VNONE {
            let to_done = if direct_exit != NONE {
                self.mapped_exit_edge(b, h, direct_exit, 0, false)
            } else {
                to_sp2
            };
            let _ = self.vi(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: to_done, b: 0, c: 0 }, l0);
        } else if lim == VNONE {
            self.args.truncate(0);
            for q in 0..hb.param_len as u32 {
                self.args.push(VPARAM | gps + q);
            }
            let from0 = b.edge(sp, &self.args);
            let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: again, b: from0, c: to_sp2 }, l0);
        } else {
            // Bounded vector iterations (`most`) that ran in full: the guard again, which runs what is left.
            // The counter is at `lim` after no fewer (an early exit and the masked last iteration leave it
            // elsewhere).
            let mut full = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_EQ, a: VPARAM | xq, b: lim, c: 0 }, l0);
            if again != VNONE {
                // A float min or max of zero beside the counts: the loop from this entry's start.
                let z8 = self.vconst(b, T_I8, 0, l0);
                full = self.vi(b, Inst { op: O_SELECT, ty: T_I8, aux: 0, a: again, b: z8, c: full }, l0);
                for q in 0..hb.param_len as usize {
                    let ty = b.params[hb.param_start as usize + q];
                    self.args[q] = self.vi(
                        b,
                        Inst { op: O_SELECT, ty: ty, aux: 0, a: again, b: VPARAM | gps + q as u32, c: self.args[q] },
                        l0,
                    );
                }
            }
            let to_g = b.edge(g, &self.args);
            let to_sp3 = b.edge(sp, &self.args);
            let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: full, b: to_g, c: to_sp3 }, l0);
        }
        self.vblock(b, vx, xstart, xq, (1 + nred * nv + nfo + ncar * nv + 2 * nlm * nv) as u16, hf, vl);
        // The loop's new preheader.
        let sps = self.vblock_params(b, h);
        let sstart = b.insts.len() as u32;
        self.args.truncate(0);
        for q in 0..hb.param_len as u32 {
            let pv = VPARAM | hb.param_start + q;
            let spv = VPARAM | sps + q;
            if pv != self.viv && !self.vivp.contains(&pv) && !self.vfop.contains(&pv) && !self.vlmp.contains(&pv) && is_float(
                b.params[(pv & ~VPARAM) as usize],
            ) {
                let r = self.red_param(pv) as usize;
                if r < self.vzr.len() && !self.vzr[r] && self.vrel[r] != 0 && self.vcw[r] == VNONE && self.vfr[r] == 0 {
                    let _ = self.vi(
                        b,
                        Inst { op: O_ASSUME, ty: T_NONE, aux: AK_FLOAT | AF_NO_NEG0, a: spv, b: VNONE, c: VNONE },
                        l0,
                    );
                }
            }
            self.args.push(spv);
        }
        let to_h = b.edge(h, &self.args);
        let _ = self.vi(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: to_h, b: 0, c: 0 }, l0);
        self.vblock(b, sp, sstart, sps, hb.param_len, hf, g);
        if self.vtail {
            // The tail block: the vector loop once more at `n - k` while elements are left, else out.
            let tq = b.params.len() as u32;
            b.params.push(qt);
            let tstart = b.insts.len() as u32;
            let rem = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_ULT, a: VPARAM | tq, b: self.vn, c: 0 }, l0);
            let again = [last];
            let to_vl = b.edge(vl, again[0..1]);
            let done = [self.vn];
            let to_vx = b.edge(vx, done[0..1]);
            let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: rem, b: to_vl, c: to_vx }, l0);
            self.vblock(b, sp + 1, tstart, tq, 1, hf, vl);
        }
        if self.vmt {
            self.masked_last(b, hb, ub, u, vl, vps, vx, i0, gps, qt, lim, l0, hf, vp);
        }
        if self.vxbr != NONE {
            self.first_lane(b, ub, nv, vi, vx, vl, hf, l0);
        }
        // The preheader enters the guard; the loop runs what the vectors leave and vectorizes no more, but
        // once without interleaving what interleaved vectors of EPI_LANES lanes or more leave (`BLOCK_EPI`).
        let pe = term(b, p).a;
        b.pool[pe as usize] = g;
        let epi = !exact_div && nv > 1 && self.vlanes > 1 && (nv * self.vlanes >= EPI_LANES || self.masked_tail(b, u, 1)) && (hb.flags & BLOCK_EPI) == 0 && !self.vone && !self.vtail && !self.vexit && !self.vrev;
        b.blocks.index_mut(h as usize).flags = hf | ast::pick(epi, BLOCK_EPI, BLOCK_NOVEC);
    }

    // The vector body of block `ub` (`vectorize`): `nv` copies of each instruction, in `vic`'s order, into
    // `vmap`, from counter `vi` and the accumulators of the block whose parameters start at `vps` (`hb`, the
    // header; `gps`, the guard's parameters; `i0`, the counter's start); with an early exit, its test at
    // instruction `split` (`vexit_test`): the latch block's start, else 0. With a count left `vtr`, the masked
    // last iteration's (`masked_tail`).
    fn vbody(
        self: &mut Self,
        b: &mut Body,
        hb: Block,
        ub: Block,
        u: u32,
        nv: u32,
        vps: u32,
        vi: Value,
        i0: Value,
        gps: u32,
        qt: u8,
        split: u32,
        vx: u32,
        lb: u32,
        lstart: u32,
        hf: u16,
        vp: u32,
        l0: u32,
    ) u32 {
        let nred = self.vred.len() as u32;
        let nfo = self.vfop.len() as u32;
        let step = self.vlanes * nv;
        // The counter's lanes per copy (`vctr`), before the body's.
        self.vctrv.truncate(0);
        for c in 0..nv * self.vctr as u32 {
            let v = self.vector_ctr(b, qt, vi, c, l0);
            self.vctrv.push(v);
        }
        self.vstepv.truncate(0);
        if self.vstep != VNONE && self.vctr {
            let st = b.insts[self.vstep as usize];
            for c in 0..nv {
                let k = self.vsplat_const(b, self.lane_ty(qt), raw_const(b, st.b), l0);
                let v = self.vi(
                    b,
                    Inst { op: st.op, ty: self.lane_ty(qt), aux: 0, a: self.vctrv[c as usize], b: k, c: 0 },
                    l0,
                );
                self.vstepv.push(v);
            }
        }
        // Each induction's lanes per copy, from its value at the counter's iteration.
        self.vivv.truncate(0);
        self.vnc = nv;
        fill(&mut self.vfov, (nfo * nv) as usize, VNONE);
        for r in 0..self.vivp.len() {
            let pv = self.vivp[r];
            let ty = b.params[(pv & ~VPARAM) as usize];
            let p0 = VPARAM | gps + (pv & ~VPARAM) - hb.param_start;
            let at = self.ind_at(b, qt, ty, p0, r, vi, i0, l0);
            for c in 0..nv {
                let v = if self.vivs[r] == VNONE {
                    self.vector_ramp(b, ty, at, c, self.vivk[r], l0)
                } else {
                    self.vector_ramp_by(b, ty, at, c, r, l0)
                };
                self.vivv.push(v);
            }
        }
        // With an early exit, the latch block's start: past the exit test.
        let mut ls: u32 = 0;
        for q in 0..self.vic.len() {
            let i = self.vic[q] as u32;
            let c = (self.vic[q] >> 32) as u32;
            if i == split && c == 0 {
                ls = self.vexit_test(b, ub, nv, vps, vi, vx, lb, lstart, hf, vp, l0);
            }
            if nfo != 0 {
                self.vslides(b, ub, nv, c, VPARAM | vps + 1 + nred * nv, b.locs[i as usize]);
            }
            {
                let x = i - ub.start;
                let t = b.insts[i as usize];
                let k = self.vk[x as usize];
                let at = (c * ub.len + x) as usize;
                if k == VK_RADDR {
                    // One address per iteration, of the lowest element copy 0 reads: `k - (i + lanes - 1)`;
                    // the copies' accesses subtract their offsets from it.
                    self.vmap[at] = if c == 0 {
                        let up = self.vconst(b, qt, self.vlanes - 1, l0);
                        let top = self.vi(b, Inst { op: O_ADD, ty: qt, aux: 0, a: vi, b: up, c: 0 }, l0);
                        let ix = self.vi(
                            b,
                            Inst { op: O_SUB, ty: qt, aux: 0, a: b.insts[t.b as usize].a, b: top, c: 0 },
                            l0,
                        );
                        self.vi(
                            b,
                            Inst {
                                op: O_PTRADD,
                                ty: T_PTR,
                                aux: t.aux & PTR_SCALE,
                                a: self.invp_base(t.a),
                                b: ix,
                                c: t.c,
                            },
                            b.locs[i as usize],
                        )
                    } else {
                        self.vmap[x as usize]
                    };
                } else if k == VK_MADDR {
                    // One address per iteration, of the counter's value modulo `K`: the copies' accesses add
                    // their offsets to it (`vmodk`: no copy wraps). When the copies cover `K` lanes from a
                    // multiple of `K`, that value is 0 every iteration: the address is the base's.
                    let m = b.insts[t.b as usize];
                    let whole = mod_k(b, m) == self.vlanes * nv && self.vmodk == self.vlanes * nv;
                    self.vmap[at] = if c == 0 && whole {
                        let z = self.vconst(b, m.ty, 0, l0);
                        self.vi(
                            b,
                            Inst { op: O_PTRADD, ty: T_PTR, aux: t.aux & PTR_SCALE, a: t.a, b: z, c: t.c },
                            b.locs[i as usize],
                        )
                    } else if c == 0 {
                        let mut ix = vi;
                        if m.a != self.viv {
                            // Through the counter's extension (`VK_XIV`).
                            let e = b.insts[m.a as usize];
                            ix = self.vi(b, Inst { op: e.op, ty: e.ty, aux: 0, a: ix, b: VNONE, c: VNONE }, l0);
                        }
                        let kv = self.vconst(b, m.ty, raw_const(b, m.b), l0);
                        ix = self.vi(b, Inst { op: m.op, ty: m.ty, aux: 0, a: ix, b: kv, c: VNONE }, l0);
                        self.vi(
                            b,
                            Inst {
                                op: O_PTRADD,
                                ty: T_PTR,
                                aux: t.aux & PTR_SCALE,
                                a: self.invp_base(t.a),
                                b: ix,
                                c: t.c,
                            },
                            b.locs[i as usize],
                        )
                    } else {
                        self.vmap[x as usize]
                    };
                } else if k == VK_ADDR {
                    // One address per iteration: the copies' accesses add their offsets to it. Counting
                    // down, the lowest element's: the counter's value `step - 1` on (or `step` on for `i - 1`).
                    self.vmap[at] = if c == 0 {
                        let down_step = self.vrev && t.b == self.vstep && self.vstep != VNONE;
                        let mut ix = if self.vrev {
                            let sk1 = self.vconst(b, qt, ast::pick(down_step, step, step - 1), l0);
                            self.vi(b, Inst { op: O_SUB, ty: qt, aux: 0, a: vi, b: sk1, c: 0 }, l0)
                        } else {
                            vi
                        };
                        if t.b != self.viv && !down_step {
                            // Through the counter's extension (`VK_XIV`).
                            let e = b.insts[t.b as usize];
                            ix = self.vi(b, Inst { op: e.op, ty: e.ty, aux: 0, a: ix, b: VNONE, c: VNONE }, l0);
                        }
                        self.vi(
                            b,
                            Inst {
                                op: O_PTRADD,
                                ty: T_PTR,
                                aux: t.aux & PTR_SCALE,
                                a: self.invp_base(t.a),
                                b: ix,
                                c: t.c,
                            },
                            b.locs[i as usize],
                        )
                    } else {
                        self.vmap[x as usize]
                    };
                } else if !self.vone && k == VK_GADDR {
                    // A gathered address: each lane's at its access (`vgather`).
                    self.vmap[at] = VNONE;
                } else if !self.vone && (t.op == O_LOAD || t.op == O_STORE) && self.kind(b, u, t.a) == VK_GADDR {
                    self.vmap[at] = self.vgather(b, u, c, t, b.locs[i as usize]);
                } else if k == VK_LANE && self.vid[x as usize] != 0 {
                    self.vmap[at] = self.vidiom(b, u, c, x, b.locs[i as usize]);
                } else if k == VK_TLANE {
                    self.vmap[at] = self.vval(b, u, c, t.a);
                } else if k == VK_RED && self.vdr[self.red_of(i) as usize] != 0 {
                    // A dot product: the accumulator plus the narrow lanes' products, summed by runs.
                    let r = self.red_of(i);
                    let acc = VPARAM | vps + 1 + r * nv + c;
                    let dx = self.vdr[r as usize] - 1;
                    let nt = vec_type(b.type_of(self.vida[dx as usize]), self.vlanes);
                    let xv = self.vval(b, u, c, self.vida[dx as usize]);
                    let yv = if self.vidb[dx as usize] == VNONE {
                        self.vsplat_const(b, nt, self.vidk[dx as usize], b.locs[i as usize])
                    } else {
                        self.vval(b, u, c, self.vidb[dx as usize])
                    };
                    self.vmap[at] = self.vi(
                        b,
                        Inst {
                            op: O_VDOT,
                            ty: self.acc_ty(b, r),
                            aux: ast::pick(self.vid[dx as usize] == ID_MULWS, DOT_SIGNED, 0u16),
                            a: acc,
                            b: xv,
                            c: yv,
                        },
                        b.locs[i as usize],
                    );
                } else if k == VK_RED && self.vwa[self.red_of(i) as usize] != 0 {
                    let r = self.red_of(i);
                    let acc = VPARAM | vps + 1 + r * nv + c;
                    let l = b.locs[i as usize];
                    let vt = self.acc_ty(b, r);
                    self.vmap[at] = if self.count_red(r) {
                        // A mask's lanes are 0 or -1: added, the lanes hold the count negated.
                        let mut m = self.count_mask(b, u, c, self.vrn[r as usize], vt, l);
                        if self.count_how(b, r).0 {
                            m = self.vi(b, Inst { op: O_NOT, ty: vt, aux: 0, a: m, b: VNONE, c: VNONE }, l);
                        }
                        self.vi(b, Inst { op: O_ADD, ty: vt, aux: 0, a: acc, b: m, c: 0 }, l)
                    } else {
                        let xv = self.vval(b, u, c, self.vrn[r as usize]);
                        self.vi(b, Inst { op: O_VSUMW, ty: vt, aux: 0, a: acc, b: xv, c: VNONE }, l)
                    };
                } else if k == VK_LANE && self.vind.contains(&i) {
                    self.vmap[at] = self.vector_ind(b, t, vi, c, b.locs[i as usize]);
                } else if k == VK_LANE || k == VK_STORE || k == VK_MASK || k == VK_GADDR {
                    let mut nt = t;
                    let f = op_form(t.op);
                    if t.op != O_STORE {
                        nt.ty = self.lane_ty(t.ty);
                    }
                    if t.op == O_LOAD {
                        nt.aux &= ~(MEM_BOOL | MEM_RANGE);
                        nt.b = VNONE;
                    }
                    if (t.op == O_LOAD || t.op == O_STORE) && self.kind(b, u, t.a) == VK_RADDR {
                        // Copy c's elements lie `c * lanes` below copy 0's, in memory in the reverse of the
                        // lanes' order.
                        let l = b.locs[i as usize];
                        let ty = if t.op == O_LOAD {
                            nt.ty
                        } else {
                            self.lane_ty(b.type_of(t.b))
                        };
                        nt.a = self.vval(b, u, c, t.a);
                        nt.c = (((t.c as i32) as i64 - (c * self.vlanes * scale_of(b.insts[t.a as usize])) as i64) as i32) as u32;
                        if t.op == O_LOAD {
                            let ld = self.vi(b, nt, l);
                            self.vmap[at] = self.vreverse(b, ld, ty, l);
                        } else {
                            let v = self.vval(b, u, c, t.b);
                            nt.b = self.vreverse(b, v, ty, l);
                            self.vmap[at] = self.vi(b, nt, l);
                        }
                        continue;
                    }
                    let strided = (t.op == O_LOAD || t.op == O_STORE) && (self.kind(b, u, t.a) == VK_ADDR || self.kind(
                        b,
                        u,
                        t.a,
                    ) == VK_MADDR);
                    let g = if strided {
                        self.car_of(t.a, t.c)
                    } else {
                        NONE
                    };
                    let sl = if strided && t.op == O_LOAD {
                        self.side_load(i)
                    } else {
                        NONE
                    };
                    if sl != NONE {
                        // A side's load: the copy's aligned block when a lane picks the side, else the
                        // slot's (whose lanes the select drops).
                        let l = b.locs[i as usize];
                        let eb2 = type_bytes(t.ty, 8);
                        let vb = self.vlanes * eb2;
                        if self.vdummy == NONE {
                            self.vdummy = b.slots.len() as u32;
                            b.slots.push(Slot { size: 64, align_log2: 6 });
                        }
                        let m = self.int_mask(b, u, c, self.lclc[sl as usize], self.lclw[sl as usize], l);
                        let mt = mask_int(self.vlanes);
                        let z = self.vconst(b, mt, 0, l);
                        let any = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_NE, a: m, b: z, c: 0 }, l);
                        let off = (((t.c as i32) as i64 + (c * vb) as i64) as i32) as u32;
                        let pa = self.vi(
                            b,
                            Inst { op: O_PTRADD, ty: T_PTR, aux: 0, a: self.vval(b, u, c, t.a), b: VNONE, c: off },
                            l,
                        );
                        let da = self.vi(
                            b,
                            Inst { op: O_SLOTADDR, ty: T_PTR, aux: 0, a: self.vdummy, b: VNONE, c: VNONE },
                            l,
                        );
                        let sa = self.vi(b, Inst { op: O_SELECT, ty: T_PTR, aux: 0, a: any, b: pa, c: da }, l);
                        let aux = t.aux & MEM_TBAA | vb.trailing_zeros() as u16 | MEM_BLOCK;
                        self.vmap[at] = self.vi(b, Inst { op: O_LOAD, ty: nt.ty, aux: aux, a: sa, b: VNONE, c: 0 }, l);
                        continue;
                    }
                    if g != NONE {
                        // A carried accumulator: the copy's value, which a store replaces.
                        if t.op == O_LOAD {
                            self.vmap[at] = self.vcur[(g * nv + c) as usize];
                        } else {
                            self.vcur[(g * nv + c) as usize] = self.vval(b, u, c, t.b);
                        }
                        continue;
                    }
                    if strided && self.strided_store(b, t) {
                        // A group's vectors interleaved, stored after its last store (`store_group`).
                        self.store_group(b, u, c, i);
                        continue;
                    }
                    if strided {
                        // Copy c starts `c * lanes` iterations on; counting down, its elements are the
                        // `nv - 1 - c`th lanes' from the lowest.
                        let step = self.stride(b, t.a);
                        let cc = ast::pick(self.vrev, nv - 1 - c, c);
                        nt.c = (((t.c as i32) as i64 + (cc * self.vlanes * step) as i64) as i32) as u32;
                        let eb = type_bytes(t.ty, 8);
                        if t.op == O_LOAD {
                            nt.aux = t.aux & ~(MEM_BOOL | MEM_RANGE);
                            if (t.aux & MEM_RANGE) != 0 {
                                nt.b = VNONE;
                            }
                        }
                        if self.vblk.contains(&i) {
                            // An aligned block (the guard checked the first one's alignment).
                            nt.aux = nt.aux & ~15u16 | (self.vlanes * eb).trailing_zeros() as u16 | MEM_BLOCK;
                        }
                        if t.op == O_LOAD && step != eb && !self.vone {
                            // The element `e` of its group of the step's bytes: past the lowest offset
                            // another load of its type through the address reads, less than a step below.
                            // The vectors from the group's first element on, each lane its own element's,
                            // then the lanes of each pair of the parity of `e`'s next bit until one vector
                            // is left: the group's loads read the same vectors, which the optimizer
                            // merges.
                            let mut lo = (t.c as i32) as i64;
                            for y in 0..self.vacc.len() {
                                let o = b.insts[self.vacc[y] as usize];
                                let d = (t.c as i32) as i64 - (o.c as i32) as i64;
                                if o.op == O_LOAD && o.a == t.a && o.ty == t.ty && d > 0 && d < step as i64 && d % eb as i64 == 0 {
                                    lo = lo.min(o.c as i32);
                                }
                            }
                            let mut e = (((t.c as i32) as i64 - lo) / eb as i64) as u32;
                            nt.a = self.vval(b, u, c, t.a);
                            nt.c = (((nt.c as i32) as i64 - (e * eb) as i64) as i32) as u32;
                            let mut parts = Vector::<Value>::new();
                            for j in 0..step / eb {
                                let mut lt = nt;
                                lt.c = (((nt.c as i32) as i64 + (j * self.vlanes * eb) as i64) as i32) as u32;
                                parts.push(self.vi(b, lt, b.locs[i as usize]));
                            }
                            if parts.len() == 3 {
                                // Every third lane of the three from lane `e` (`vperm3`).
                                self.vmap[at] = self.vperm(b, nt.ty, &parts, e, false, b.locs[i as usize]);
                                continue;
                            }
                            while parts.len() > 1 {
                                let odd = (e & 1) as u16;
                                e >>= 1;
                                let mut next = Vector::<Value>::new();
                                for q in 0..parts.len() / 2 {
                                    next.push(
                                        self.vi(
                                            b,
                                            Inst {
                                                op: O_VUNZIP,
                                                ty: nt.ty,
                                                aux: odd,
                                                a: parts[2 * q],
                                                b: parts[2 * q + 1],
                                                c: VNONE,
                                            },
                                            b.locs[i as usize],
                                        ),
                                    );
                                }
                                parts = next;
                            }
                            self.vmap[at] = parts[0];
                            continue;
                        }
                    }
                    let cs = if t.op == O_STORE {
                        self.cond_store(i)
                    } else {
                        NONE
                    };
                    if cs != NONE {
                        // The lanes the condition picks: a lane mask of the comparison, its complement for
                        // the other side; the store's address at the copy's offset.
                        let l = b.locs[i as usize];
                        let mt = mask_int(self.vlanes);
                        let mut m = self.int_mask(b, u, c, self.lcc[cs as usize], self.lcw[cs as usize], l);
                        if self.lcc2[cs as usize] != VNONE {
                            // A nested branch's side: the lanes both conditions pick.
                            let m2 = self.int_mask(b, u, c, self.lcc2[cs as usize], self.lcw2[cs as usize], l);
                            m = self.vi(b, Inst { op: O_AND, ty: mt, aux: 0, a: m, b: m2, c: 0 }, l);
                        }
                        if self.vtr != VNONE {
                            // The masked last iteration's lanes too.
                            let tm = self.tail_lanes(b, 1, true, l);
                            m = self.vi(b, Inst { op: O_AND, ty: mt, aux: 0, a: m, b: tm, c: 0 }, l);
                        }
                        let pa = self.vi(
                            b,
                            Inst { op: O_PTRADD, ty: T_PTR, aux: 0, a: self.vval(b, u, c, t.a), b: VNONE, c: nt.c },
                            l,
                        );
                        let mut val = self.vval(b, u, c, t.b);
                        if self.kind(b, u, t.b) == VK_MASK {
                            let vt = self.lane_ty(T_I8);
                            let vm = self.vmask(b, val, mask_type(vt), l);
                            val = self.vi(b, Inst { op: O_NEG, ty: vt, aux: 0, a: vm, b: VNONE, c: VNONE }, l);
                        }
                        let sv = [pa, m, val];
                        let at3 = b.pool_list(sv[0..3]);
                        let code = (core::OP_SIMD + core::SIMD_STORE_MASKED_PTR as u32) as u16;
                        self.vmap[at] = self.vi(b, Inst { op: O_VOP, ty: T_NONE, aux: code, a: at3, b: 3, c: VNONE }, l);
                        continue;
                    }
                    if t.op == O_POPCNT && !self.vone && (self.vbits >> 8 & type_bytes(t.ty, 8)) == 0 {
                        let x = self.vval(b, u, c, t.a);
                        self.vmap[at] = if self.by_table(type_bytes(nt.ty, 8)) {
                            self.nibble_count(b, nt.ty, x, b.locs[i as usize])
                        } else {
                            self.swar_count(b, nt.ty, x, b.locs[i as usize])
                        };
                        continue;
                    }
                    if t.op == O_CLZ && !self.vone && (self.vbits & type_bytes(t.ty, 8)) == 0 {
                        let x = self.vval(b, u, c, t.a);
                        self.vmap[at] = self.smear_clz(b, nt.ty, x, b.locs[i as usize]);
                        continue;
                    }
                    if (t.op == O_CLZ || t.op == O_POPCNT || t.op == O_BSWAP) && !self.vone {
                        let one = [self.vval(b, u, c, t.a)];
                        let at1 = b.pool_list(one[0..1]);
                        let code = (core::OP_SIMD + bit_code(t.op) as u32) as u16;
                        self.vmap[at] = self.vi(
                            b,
                            Inst { op: O_VOP, ty: nt.ty, aux: code, a: at1, b: 1, c: VNONE },
                            b.locs[i as usize],
                        );
                        continue;
                    }
                    if t.op == O_MUL && !self.vone && type_bytes(t.ty, 8) == 8 {
                        // By a constant of one or two powers of 2 (`mul_split`): the shifted lanes, added or
                        // subtracted; by another, of 32-bit lanes' products.
                        let l = b.locs[i as usize];
                        let x = self.vval(b, u, c, t.a);
                        let (sp, sq, how) = mul_split(raw_const(b, t.b));
                        if how == 0 {
                            self.vmap[at] = self.mul_by_halves(b, nt.ty, x, raw_const(b, t.b), l);
                            continue;
                        }
                        let kp = self.vsplat_const(b, nt.ty, sp, l);
                        let hi = self.vi(b, Inst { op: O_SHL, ty: nt.ty, aux: 0, a: x, b: kp, c: 0 }, l);
                        self.vmap[at] = if how == 1 {
                            hi
                        } else {
                            let lo = if sq == 0 {
                                x
                            } else {
                                let kq = self.vsplat_const(b, nt.ty, sq, l);
                                self.vi(b, Inst { op: O_SHL, ty: nt.ty, aux: 0, a: x, b: kq, c: 0 }, l)
                            };
                            self.vi(
                                b,
                                Inst { op: ast::pick(how == 2, O_ADD, O_SUB), ty: nt.ty, aux: 0, a: hi, b: lo, c: 0 },
                                l,
                            )
                        };
                        continue;
                    }
                    if t.op == O_FMA && !self.vone {
                        let ops = [self.vval(b, u, c, t.a), self.vval(b, u, c, t.b), self.vval(b, u, c, t.c)];
                        let at3 = b.pool_list(ops[0..3]);
                        let code = (core::OP_SIMD + core::SIMD_FMA as u32) as u16;
                        self.vmap[at] = self.vi(
                            b,
                            Inst { op: O_VOP, ty: nt.ty, aux: code, a: at3, b: 3, c: VNONE },
                            b.locs[i as usize],
                        );
                        continue;
                    }
                    if t.op == O_CALL {
                        let mut args = Vector::<Value>::with_capacity(t.aux as usize);
                        for q in 0..t.aux as u32 {
                            args.push(self.vval(b, u, c, b.pool[(t.c + q) as usize]));
                        }
                        if self.vfn[t.a as usize] == ROUND_AWAY {
                            self.vmap[at] = self.vround_away(b, nt.ty, args[0], b.locs[i as usize]);
                            continue;
                        }
                        let at2 = b.pool_list(args[0..args.len()]);
                        let code = lane_code(self.vfn[t.a as usize]);
                        self.vmap[at] = self.vi(
                            b,
                            Inst { op: O_VOP, ty: nt.ty, aux: code, a: at2, b: t.aux, c: VNONE },
                            b.locs[i as usize],
                        );
                        continue;
                    }
                    if !self.vone && k == VK_MASK && t.op == O_XOR && (self.kind(b, u, t.a) != VK_MASK || self.kind(
                        b,
                        u,
                        t.b,
                    ) != VK_MASK) {
                        let mv = self.vval(b, u, c, ast::pick(self.kind(b, u, t.a) == VK_MASK, t.a, t.b));
                        self.vmap[at] = self.vi(
                            b,
                            Inst { op: O_NOT, ty: b.type_of(mv), aux: 0, a: mv, b: VNONE, c: VNONE },
                            b.locs[i as usize],
                        );
                        continue;
                    }
                    if lv::operand_a(f) && !(t.op == O_SELECT && !self.defined_in(t.a)) {
                        nt.a = self.vval(b, u, c, t.a);
                    }
                    if lv::operand_b(f) && t.b != VNONE {
                        nt.b = self.vval(b, u, c, t.b);
                    }
                    if lv::operand_c(f) {
                        nt.c = self.vval(b, u, c, t.c);
                    }
                    if !self.vone {
                        // A mask's lanes are integers of its comparison's operands' width: a vector
                        // comparison; `and` and `or` of masks, and a select on one, convert one of
                        // another width (`vmask`).
                        let l = b.locs[i as usize];
                        if t.op == O_ICMP || t.op == O_FCMP {
                            nt.op = O_VCMP;
                            nt.ty = mask_type(self.lane_ty(b.type_of(t.a)));
                        } else if t.op == O_ADDO || t.op == O_SUBO {
                            nt.op = ast::pick(t.op == O_ADDO, O_ADD, O_SUB);
                            nt.aux = 0;
                        } else if k == VK_MASK {
                            nt.ty = b.type_of(nt.a);
                            nt.b = self.vmask(b, nt.b, nt.ty, l);
                        } else if t.op == O_SELECT && self.defined_in(t.a) {
                            nt.op = O_VSEL;
                            nt.a = self.vmask(b, nt.a, mask_type(nt.ty), l);
                        } else if (t.op == O_ZEXT || t.op == O_SEXT) && self.kind(b, u, t.a) == VK_MASK {
                            // The mask's lanes are 0 or -1: negated, the flag's 0 or 1.
                            let m = self.vmask(b, nt.a, mask_type(nt.ty), l);
                            self.vmap[at] = self.vi(
                                b,
                                Inst { op: O_NEG, ty: nt.ty, aux: 0, a: m, b: VNONE, c: VNONE },
                                l,
                            );
                            continue;
                        } else if t.op >= O_SEXT && t.op <= O_UITOFP {
                            self.vmap[at] = self.vconv(b, nt, l);
                            continue;
                        } else if t.op == O_STORE && self.kind(b, u, t.b) == VK_MASK {
                            // A flag stored: the mask's lanes (0 or -1) as bytes, negated to 0 or 1.
                            let vt = self.lane_ty(T_I8);
                            let m = self.vmask(b, nt.b, mask_type(vt), l);
                            nt.b = self.vi(b, Inst { op: O_NEG, ty: vt, aux: 0, a: m, b: VNONE, c: VNONE }, l);
                        }
                    }
                    if self.vtr != VNONE && (t.op == O_LOAD || t.op == O_STORE) {
                        self.vmap[at] = self.masked_access(b, nt, b.locs[i as usize]);
                        continue;
                    }
                    self.vmap[at] = self.vi(b, nt, b.locs[i as usize]);
                } else if k == VK_RED && self.vord[self.red_of(i) as usize] {
                    // In order: copy c's lanes after copy c - 1's, each through the update.
                    let r = self.red_of(i);
                    let mut acc = if c == 0 {
                        VPARAM | vps + 1 + r * nv
                    } else {
                        self.vmap[((c - 1) * ub.len + x) as usize]
                    };
                    let pv = self.vred[r as usize];
                    let lx = if t.op == O_SELECT {
                        ast::pick(t.b == pv, t.c, t.b)
                    } else {
                        ast::pick(t.a == pv, t.b, t.a)
                    };
                    let xv = self.vval(b, u, c, lx);
                    let l = b.locs[i as usize];
                    let nl = ast::pick(self.vone, 1u32, self.vlanes);
                    for j0 in 0..nl {
                        // Counting down, the highest lane is the first iteration.
                        let j = ast::pick(self.vrev, nl - 1 - j0, j0);
                        let e = if self.vone {
                            xv
                        } else {
                            self.vi(b, Inst { op: O_VEXTRACT, ty: t.ty, aux: j as u16, a: xv, b: VNONE, c: VNONE }, l)
                        };
                        let mut nt = t;
                        if t.op == O_SELECT {
                            let mut ct = b.insts[t.a as usize];
                            ct.a = ast::pick(ct.a == pv, acc, e);
                            ct.b = ast::pick(ct.b == pv, acc, e);
                            nt.a = self.vi(b, ct, l);
                            nt.b = ast::pick(t.b == pv, acc, e);
                            nt.c = ast::pick(t.c == pv, acc, e);
                        } else {
                            nt.a = ast::pick(t.a == pv, acc, e);
                            nt.b = ast::pick(t.b == pv, acc, e);
                        }
                        acc = self.vi(b, nt, l);
                    }
                    self.vmap[at] = acc;
                } else if k == VK_LM {
                    let mut m: usize = 0;
                    while self.vlma[m] != i {
                        m += 1;
                    }
                    let l = b.locs[i as usize];
                    let slot = 2 * (m * nv as usize + c as usize);
                    let old_v = self.vlm_cur[slot];
                    let old_p = self.vlm_cur[slot + 1];
                    let vt = b.type_of(old_v);
                    let pt = b.type_of(old_p);
                    let mut mk = self.vval(b, u, c, t.a);
                    if self.vlminv[m] {
                        mk = self.vi(b, Inst { op: O_NOT, ty: b.type_of(mk), aux: 0, a: mk, b: VNONE, c: VNONE }, l);
                    }
                    let x_op = ast::pick(self.vlminv[m], t.c, t.b);
                    let xv = if x_op == self.viv {
                        self.vctrv[c as usize]
                    } else {
                        self.vval(b, u, c, x_op)
                    };
                    let one = self.vsplat_const(b, pt, 1u64, l);
                    let pos_c = self.vi(
                        b,
                        Inst { op: O_ADD, ty: pt, aux: 0, a: self.vctrv[c as usize], b: one, c: 0 },
                        l,
                    );
                    let mv = self.vmask(b, mk, mask_type(vt), l);
                    let mp = self.vmask(b, mk, mask_type(pt), l);
                    let nv_v = self.vi(b, Inst { op: O_VSEL, ty: vt, aux: 0, a: mv, b: xv, c: old_v }, l);
                    let nv_p = self.vi(b, Inst { op: O_VSEL, ty: pt, aux: 0, a: mp, b: pos_c, c: old_p }, l);
                    self.vlm_cur[slot] = nv_v;
                    self.vlm_cur[slot + 1] = nv_p;
                    self.vmap[at] = nv_v;
                } else if k == VK_RED && self.vak.contains(&self.vred[self.red_of(i) as usize]) {
                    // The counter's lanes where the value's step takes its lanes (`vbeat`'s mask).
                    let r = self.red_of(i);
                    let mut y: usize = 0;
                    while self.vak[y] != self.vred[r as usize] {
                        y += 1;
                    }
                    let rm = self.red_param(self.vam[y]);
                    let sm = b.insts[self.vrup[rm as usize] as usize];
                    let xv = self.vval(b, u, c, ast::pick(sm.b == self.vam[y], sm.c, sm.b));
                    let accm = VPARAM | vps + 1 + rm * nv + c;
                    let acc = VPARAM | vps + 1 + r * nv + c;
                    let l = b.locs[i as usize];
                    let mk = self.vi(
                        b,
                        Inst { op: O_VCMP, ty: mask_type(b.type_of(xv)), aux: self.vapr[y], a: xv, b: accm, c: 0 },
                        l,
                    );
                    let at_ = b.type_of(acc);
                    let mw = self.vmask(b, mk, mask_type(at_), l);
                    self.vmap[at] = self.vi(
                        b,
                        Inst { op: O_VSEL, ty: at_, aux: 0, a: mw, b: self.vctrv[c as usize], c: acc },
                        l,
                    );
                } else if k == VK_RED && self.vrel[self.red_of(i) as usize] != 0 {
                    let r = self.red_of(i);
                    let acc = VPARAM | vps + 1 + r * nv + c;
                    let x = ast::pick(t.b == self.vred[r as usize], t.c, t.b);
                    let xv = self.vval(b, u, c, x);
                    self.vmap[at] = self.vbeat(b, self.vrel[r as usize], xv, acc, b.locs[i as usize]);
                } else if k == VK_RED && self.vfr[self.red_of(i) as usize] != 0 {
                    let r = self.red_of(i);
                    let mut xv = self.vval(b, u, c, self.call_other(b, i));
                    let code = self.red_code(b, r);
                    if t.op == O_SELECT && self.vminnum == VMIN_QUIET {
                        // `num_red` by C's operations: the lane quieted (its own maximum), which they skip
                        // when a NaN; the accumulators hold no NaN.
                        let q2 = [xv, xv];
                        let atq = b.pool_list(q2[0..2]);
                        let mx = (core::OP_SIMD + core::SIMD_MAX as u32) as u16 | VOP_NUM;
                        xv = self.vi(
                            b,
                            Inst { op: O_VOP, ty: self.lane_ty(t.ty), aux: mx, a: atq, b: 2, c: VNONE },
                            b.locs[i as usize],
                        );
                    }
                    let ops = [VPARAM | vps + 1 + r * nv + c, xv];
                    let at2 = b.pool_list(ops[0..2]);
                    self.vmap[at] = self.vi(
                        b,
                        Inst { op: O_VOP, ty: self.lane_ty(t.ty), aux: code, a: at2, b: 2, c: VNONE },
                        b.locs[i as usize],
                    );
                } else if k == VK_RED && self.vbo[self.red_of(i) as usize] != 0 {
                    // The comparison's mask at the flag's lane width, or'ed or and'ed into the lanes.
                    let r = self.red_of(i);
                    let l = b.locs[i as usize];
                    let vt = self.lane_ty(t.ty);
                    let mv = self.vval(b, u, c, self.bool_other(b, i));
                    let m = self.vmask(b, mv, mask_type(vt), l);
                    self.vmap[at] = self.vi(
                        b,
                        Inst { op: self.vbo[r as usize], ty: vt, aux: 0, a: VPARAM | vps + 1 + r * nv + c, b: m, c: 0 },
                        l,
                    );
                } else if k == VK_RED && self.vcw[self.red_of(i) as usize] != VNONE {
                    // The update's operand in the lanes the select takes the update in, the identity in the
                    // others.
                    let r = self.red_of(i);
                    let w = self.vcw[r as usize];
                    let l = b.locs[i as usize];
                    let vt = self.lane_ty(t.ty);
                    let xv = self.vval(b, u, c, self.cond_other(b, i));
                    let id = self.vsplat_const(b, vt, self.identity(b, b.insts[w as usize].op, t.ty), l);
                    let mv = self.vval(b, u, c, t.a);
                    let m = self.vmask(b, mv, mask_type(vt), l);
                    let on = t.b == w;
                    let sel = self.vi(
                        b,
                        Inst { op: O_VSEL, ty: vt, aux: 0, a: m, b: ast::pick(on, xv, id), c: ast::pick(on, id, xv) },
                        l,
                    );
                    let mut nt = b.insts[w as usize];
                    nt.ty = vt;
                    nt.a = VPARAM | vps + 1 + r * nv + c;
                    nt.b = sel;
                    self.vmap[at] = self.vi(b, nt, l);
                } else if k == VK_RED && self.vpow[self.red_of(i) as usize] != VNONE {
                    // One product by the factor's power per iteration of the copies; the other
                    // accumulators stay 1.
                    let r = self.red_of(i);
                    let acc = VPARAM | vps + 1 + r * nv + c;
                    self.vmap[at] = if c == 0 {
                        self.vi(
                            b,
                            Inst { op: O_MUL, ty: t.ty, aux: 0, a: acc, b: self.vpow[r as usize], c: VNONE },
                            b.locs[i as usize],
                        )
                    } else {
                        acc
                    };
                } else if k == VK_RED {
                    let r = self.red_of(i);
                    let acc = VPARAM | vps + 1 + r * nv + c;
                    let o = ast::pick(t.a == self.vred[r as usize], t.b, t.a);
                    let mut nt = t;
                    nt.ty = self.lane_ty(t.ty);
                    nt.a = acc;
                    nt.b = self.vval(b, u, c, o);
                    self.vmap[at] = self.vi(b, nt, b.locs[i as usize]);
                }
            }
        }
        return ls;
    }

    // Whether the vector loop of `nv` copies of body `u` runs what its vectors leave as one masked iteration
    // (`vpred`, `masked_last`): one copy (an interleaved loop's rest vectorizes once more, `BLOCK_EPI`) of at
    // least TAIL_LANES lanes counting up by 1, each access of consecutive elements (no stride, group, gather,
    // reversed, modulo or aligned-block access), no early exit, overlapping last iteration (`vtail`) or
    // recurrence, and each reduction's accumulator a lane per iteration, unordered (a count's too; no dot
    // product, widening sum, counter's lanes, `vak`, or float sum in order, `vord`).
    const fn masked_tail(self: &Self, b: &Body, u: u32, nv: u32) bool {
        if !(self.vpred || self.vsve) || nv != 1 || self.vone || self.vlanes < TAIL_LANES || self.vtail || self.vexit || self.vrev || self.vqk != 1 || self.vstrided || self.vgroups || self.vgat.len() != 0 || self.vblk.len() != 0 || self.vfop.len() != 0 || self.vak.len() != 0 || self.vam.len() != 0 || self.vlmp.len() != 0 {
            return false;
        }
        let ub = b.blocks[u as usize];
        for x in 0..ub.len - 1 {
            let k = self.vk[x as usize];
            if k == VK_GADDR || k == VK_RADDR || k == VK_RIDX || k == VK_MADDR || k == VK_MIDX {
                return false;
            }
        }
        for x in 0..self.vacc.len() {
            let t = b.insts[self.vacc[x] as usize];
            let ty = if t.op == O_STORE {
                b.type_of(t.b)
            } else {
                t.ty
            };
            if self.kind(b, u, t.a) == VK_ADDR && self.stride(b, t.a) != type_bytes(ty, 8) {
                return false;
            }
        }
        for r in 0..self.vred.len() {
            if self.vwa[r] != self.vwn[r] || self.vord[r] {
                return false;
            }
        }
        return true;
    }

    // The masked last iteration (`masked_tail`) of vector loop `vl` (its parameters from `vps`), blocks
    // `sp + 1` and `sp + 2` past the new preheader, both of `vl`'s parameters: the first leaves to the vector
    // exit `vx` when no element is left (or, under a run-time test, `vsve`, the processor lacks SVE; or the
    // counter is `lim`, not VNONE, where the counts' accumulators hold no mask more: `vectorize`), else
    // enters the second, which runs the elements left (`vtr`, fewer than a vector's lanes) as one vector
    // iteration whose loads and stores take those lanes alone (`masked_access`) and whose reductions keep
    // their other lanes, then leaves to `vx` with the counter at the bound.
    fn masked_last(
        self: &mut Self,
        b: &mut Body,
        hb: Block,
        ub: Block,
        u: u32,
        vl: u32,
        vps: u32,
        vx: u32,
        i0: Value,
        gps: u32,
        qt: u8,
        lim: Value,
        l0: u32,
        hf: u16,
        vp: u32,
    ) {
        let np = b.blocks[vl as usize].param_len;
        let tb = b.blocks.len() as u32;
        let tps = b.params.len() as u32;
        for q in 0..np as u32 {
            b.params.push(b.params[(vps + q) as usize]);
        }
        let tstart = b.insts.len() as u32;
        let mut left = self.vi(
            b,
            Inst { op: O_ICMP, ty: T_I8, aux: ast::pick(self.vsigned, C_SLT, C_ULT), a: VPARAM | tps, b: self.vn, c: 0 },
            l0,
        );
        if lim != VNONE {
            let room = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_NE, a: VPARAM | tps, b: lim, c: 0 }, l0);
            left = self.vi(b, Inst { op: O_AND, ty: T_I8, aux: 0, a: left, b: room, c: 0 }, l0);
        }
        if !self.vpred {
            // Without SVE the scalar loop runs the rest, past the vector exit: one conditional comparison
            // more.
            let sv = self.vi(b, Inst { op: O_SYS, ty: T_I8, aux: SYS_SVE, a: VNONE, b: VNONE, c: VNONE }, l0);
            let z8 = self.vconst(b, T_I8, 0, l0);
            let has = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_NE, a: sv, b: z8, c: 0 }, l0);
            left = self.vi(b, Inst { op: O_AND, ty: T_I8, aux: 0, a: left, b: has, c: 0 }, l0);
        }
        self.args.truncate(0);
        for q in 0..np as u32 {
            self.args.push(VPARAM | tps + q);
        }
        let to_mt = b.edge(tb + 1, &self.args);
        let to_vx = b.edge(vx, &self.args);
        let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: left, b: to_mt, c: to_vx }, l0);
        self.vblock(b, tb, tstart, tps, np, hf, vp);
        let mps = b.params.len() as u32;
        for q in 0..np as u32 {
            b.params.push(b.params[(vps + q) as usize]);
        }
        let mstart = b.insts.len() as u32;
        let vi = VPARAM | mps;
        self.vtr = self.vi(b, Inst { op: O_SUB, ty: qt, aux: 0, a: self.vn, b: vi, c: 0 }, l0);
        self.vtl = [VNONE; 8];
        let _ = self.vbody(b, hb, ub, u, 1, mps, vi, i0, gps, qt, NONE, vx, 0, mstart, hf, vp, l0);
        self.args.truncate(0);
        self.args.push(self.vn);
        for r in 0..self.vred.len() {
            let nw = self.vmap[(self.vrup[r] - ub.start) as usize];
            let acc = VPARAM | mps + 1 + r as u32;
            // An integer sum, `or` or `xor` of lanes the masked loads made 0 past the count (`zero_lanes`)
            // keeps the accumulator's lanes there.
            let t = b.insts[nw as usize];
            let id0 = is_int(lane_type(b.type_of(acc))) && (t.op == O_ADD || t.op == O_OR || t.op == O_XOR) && t.a == acc;
            if id0 && zero_lanes(b, t.b, ZERO_DEPTH) {
                self.args.push(nw);
                continue;
            }
            let at = b.type_of(acc);
            let m = self.tail_lanes(b, type_bytes(lane_type(at), 8), false, l0);
            self.args.push(self.vi(b, Inst { op: O_VSEL, ty: at, aux: 0, a: m, b: nw, c: acc }, l0));
        }
        let to_vx2 = b.edge(vx, &self.args);
        let _ = self.vi(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: to_vx2, b: 0, c: 0 }, l0);
        self.vblock(b, tb + 1, mstart, mps, np, hf, vp);
        self.vtr = VNONE;
    }

    // The lanes the masked last iteration runs: those below the count left (`vtr`), compared at lanes of
    // `eb` bytes; as the bits a masked load or store takes (`SIMD_CMP_LT`, which the target turns into its
    // predicate, `Cpu.vpred`) when `bits`, else as a lane mask (`O_VCMP`).
    fn tail_lanes(self: &mut Self, b: &mut Body, eb: u32, bits: bool, l: u32) Value {
        let k = ast::pick(bits, 0usize, 4usize) + eb.trailing_zeros();
        if self.vtl[k] == VNONE {
            self.vtl[k] = self.tail_mask(b, eb, bits, l);
        }
        return self.vtl[k];
    }

    // `tail_lanes`' value, made.
    fn tail_mask(self: &mut Self, b: &mut Body, eb: u32, bits: bool, l: u32) Value {
        let it = int_type(eb);
        let vt = vec_type(it, self.vlanes);
        let qb = type_bits(b.type_of(self.vtr), 8);
        let r = if qb > 8 * eb {
            self.vi(b, Inst { op: O_TRUNC, ty: it, aux: 0, a: self.vtr, b: VNONE, c: VNONE }, l)
        } else if qb < 8 * eb {
            self.vi(b, Inst { op: O_ZEXT, ty: it, aux: 0, a: self.vtr, b: VNONE, c: VNONE }, l)
        } else {
            self.vtr
        };
        let sv = self.vi(b, Inst { op: O_SPLAT, ty: vt, aux: 0, a: r, b: VNONE, c: VNONE }, l);
        let io = self.ramp_const(b, it, 0, 1, l);
        if !bits {
            return self.vi(b, Inst { op: O_VCMP, ty: mask_type(vt), aux: C_ULT, a: io, b: sv, c: 0 }, l);
        }
        let ops = [io, sv];
        let at2 = b.pool_list(ops[0..2]);
        let code = (core::OP_SIMD + core::SIMD_CMP_LT as u32) as u16;
        return self.vi(b, Inst { op: O_VOP, ty: mask_int(self.vlanes), aux: code, a: at2, b: 2, c: VNONE }, l);
    }

    // Load or store `nt` (a vector one) of the masked last iteration: through its address and offset, in the
    // lanes below the count left (`tail_lanes`, at its lanes' width); a load's other lanes 0.
    fn masked_access(self: &mut Self, b: &mut Body, nt: Inst, l: u32) Value {
        let pa = if nt.c == 0 {
            nt.a
        } else {
            self.vi(b, Inst { op: O_PTRADD, ty: T_PTR, aux: 0, a: nt.a, b: VNONE, c: nt.c }, l)
        };
        let ld = nt.op == O_LOAD;
        let vt = if ld {
            nt.ty
        } else {
            b.type_of(nt.b)
        };
        let m = self.tail_lanes(b, type_bytes(lane_type(vt), 8), true, l);
        let v = if ld {
            self.vsplat_const(b, vt, 0, l)
        } else {
            nt.b
        };
        let ops = [pa, m, v];
        let at3 = b.pool_list(ops[0..3]);
        let c = ast::pick(ld, core::SIMD_LOAD_MASKED_PTR, core::SIMD_STORE_MASKED_PTR);
        let code = (core::OP_SIMD + c as u32) as u16 | VOP_PRED;
        return self.vi(b, Inst { op: O_VOP, ty: ast::pick(ld, vt, T_NONE), aux: code, a: at3, b: 3, c: VNONE }, l);
    }

    // ---- Partial unrolling ----

    // The copies of counted loop `h`'s body `u` (`counted`) an unrolled loop runs within `budget`
    // instructions and the target's registers (`split_plan`, which sets `ured`): 4 or 2, 0 when the body
    // does not unroll (it leaves the loop itself, `vexit`, where `unroll` takes its jump back; its counter
    // does not step up by a constant, `up_step`; it calls, whose cost the saved tests do not change; holds
    // inline assembly; or reads the header's test).
    fn unroll_factor(self: &mut Self, b: &Body, ptr: u32, fmath: u8, h: u32, u: u32, budget: u32) u32 {
        if self.vexit {
            return 0;
        }
        let ub = b.blocks[u as usize];
        let n = ub.len - 1;
        let mut k: u32 = 4;
        while k > 1 && k * n > budget {
            k /= 2;
        }
        if k == 1 || self.up_step(b, h, u) == 0 {
            return 0;
        }
        for i in ub.start..ub.start + n {
            let op = b.insts[i as usize].op;
            if op == O_CALL || op == O_CALLIND || op == O_ASM {
                return 0;
            }
        }
        if self.reads(b, u, term(b, h).a) != 0 {
            return 0;
        }
        return self.split_plan(b, ptr, fmath, h, u, k);
    }

    // The constant counted loop `h` (latch `u`) adds to its counter (`viv`) per iteration, 0 when it adds
    // another value or one with the sign bit set (a counter that steps down).
    const fn up_step(self: &mut Self, b: &Body, h: u32, u: u32) u64 {
        let c = self.step_of(b, h, u, self.viv, (self.viv & ~VPARAM) - b.blocks[h as usize].param_start);
        return ast::pick(c >> (type_bits(b.type_of(self.viv), 8) - 1) as u64 == 0, c, 0u64);
    }

    // How copies of body `u` may each keep a value of their own for header parameter `pv`, whose back edge
    // passes `a`: RED_NONE unless `a` is one operation of `pv` and one other value that gives the same bits
    // in any order and grouping of the values, and the body reads `pv` and `a` nowhere else (past the loop,
    // `pv` is what the header leaves with; no block but `u` reads `a`: `counted`). An integer `add` or
    // `xor`, a float `fadd` or `fmul` where the function reassociates (FM_ASSOC, the vectorizer's test):
    // RED_ID. An integer `and` or `or`, a minimum or maximum of integer lanes, a scalar one as a select
    // (`minmax`, the vectorizer's reduction; a float one only with no signed zeros): RED_SAME. A minimum or
    // maximum of float lanes (`SIMD_MIN`, `SIMD_MAX`) with `pv` its operand 0, which holds no NaN
    // (VOP_NUMBER): RED_SAME, since each accumulator then starts as a number and stays one, the least or
    // greatest number of the values it took with -0.0 below +0.0, whatever the order; C's (VOP_NUM) only
    // where a number and any other operand give a number: on a target whose instruction gives the other
    // operand for a NaN of either kind (VMIN_NUM, VMIN_EXACT), or, where a signaling NaN gives a NaN
    // (VMIN_QUIET, arm64's `fminnm`), for another operand that is itself the result of C's minimum or
    // maximum there, which is quiet. A vector accumulator fills at most a register (`vmax`).
    fn reduction(self: &mut Self, b: &Body, ptr: u32, fmath: u8, u: u32, pv: Value, a: Value) u8 {
        if !self.in_body(b, u, a) {
            return RED_NONE;
        }
        let t = b.insts[a as usize];
        let ty = b.type_of(pv);
        if t.ty != ty || ty == T_I128 || is_vec(ty) && type_bytes(ty, ptr) > self.vmax {
            return RED_NONE;
        }
        if t.op == O_SELECT {
            // Each accumulator has a lane size of its own.
            self.vsz = 0;
            return ast::pick(self.minmax(b, ptr, fmath, u, pv, a) != NONE16, RED_SAME, RED_NONE);
        }
        let ext = lane_extreme(t);
        let (x, y) = if ext {
            (b.pool[t.a as usize], b.pool[t.a as usize + 1])
        } else {
            (t.a, t.b)
        };
        if x == pv == (y == pv) || self.reads(b, u, pv) != 1 || self.reads(b, u, a) != 1 {
            return RED_NONE;
        }
        let lt = ast::pick(is_vec(ty), lane_type(ty), ty);
        if is_int(lt) {
            return if t.op == O_ADD || t.op == O_XOR || t.op == O_MUL {
                RED_ID
            } else if t.op == O_AND || t.op == O_OR || ext {
                RED_SAME
            } else {
                RED_NONE
            };
        }
        if !is_float(lt) {
            return RED_NONE;
        }
        if t.op == O_FADD || t.op == O_FMUL {
            return ast::pick((fmath & FM_ASSOC) != 0, RED_ID, RED_NONE);
        }
        if !ext || x != pv || (t.aux & VOP_NUMBER) == 0 {
            return RED_NONE;
        }
        let quiet = (y & (VPARAM | VFLAG)) == 0 && lane_extreme(b.insts[y as usize]) && (b.insts[y as usize].aux & VOP_NUM) != 0;
        let closed = (t.aux & VOP_NUM) == 0 || self.vminnum == VMIN_NUM || self.vminnum == VMIN_EXACT || self.vminnum == VMIN_QUIET && quiet;
        return ast::pick(closed, RED_SAME, RED_NONE);
    }

    // The copies, at most `k`, of body `u` that an unrolled loop of header `h` holds in registers, and how
    // they keep each of the header's parameters (`ured`). Each copy has an accumulator of its own for every
    // reduction (`reduction`), so no copy waits for the one before; any other parameter the copies chain.
    // The float and vector values that live through the unrolled loop have a register each of those the
    // generator gives such values (`vhomes`): the accumulators of all the copies, the chained parameters,
    // and the values from before the loop the body reads (`body_regs`). A value that only passes the loop
    // counts none: the generator's plan keeps it in memory around the loop. The values one copy makes and
    // reads itself, and one in flight per chained parameter, take the registers the generator keeps for a
    // block's own values (`vtemps`), then homes too. The integer accumulators are at most `vaccs` (0: no
    // bound). With too many accumulators for 2 copies, the copies chain every parameter (`ured` all
    // RED_NONE); 0 when the chained float and vector values alone are too many.
    fn split_plan(self: &mut Self, b: &Body, ptr: u32, fmath: u8, h: u32, u: u32, k: u32) u32 {
        let hb = b.blocks[h as usize];
        let te = term(b, u).a;
        fill(&mut self.ured, hb.param_len as usize, RED_NONE);
        // The integer reductions; the registers of the float and vector ones, and of the other float and
        // vector parameters.
        let mut ired: u32 = 0;
        let mut fred: u32 = 0;
        let mut chained: u32 = 0;
        for q in 0..hb.param_len as u32 {
            let pv = VPARAM | hb.param_start + q;
            if pv == self.viv {
                continue;
            }
            let r = self.reduction(b, ptr, fmath, u, pv, b.edge_arg(te, q));
            let w = self.vregs(b.type_of(pv), ptr);
            self.ured[q as usize] = r;
            ired += (r != RED_NONE && w == 0) as u32;
            fred += ast::pick(r != RED_NONE, w, 0u32);
            chained += ast::pick(r != RED_NONE, 0u32, w);
        }
        // Without a float or vector value the loop carries, the copies need the registers one copy needs.
        let bound = self.vhomes != 0 && fred + chained != 0;
        let (read, made) = if bound {
            self.body_regs(b, ptr, u)
        } else {
            (0u32, 0u32)
        };
        let mut ka = k;
        if ired + fred == 0 {
            ka = 1;
        }
        let over = (made + chained).saturating_sub(self.vtemps);
        while ka > 1 && (bound && ka * fred + chained + read + over > self.vhomes || self.vaccs != 0 && ka * ired > self.vaccs) {
            ka /= 2;
        }
        if ka > 1 {
            return ka;
        }
        fill(&mut self.ured, hb.param_len as usize, RED_NONE);
        let all = chained + fred;
        return ast::pick(!bound || all + read + (made + all).saturating_sub(self.vtemps) <= self.vhomes, k, 0u32);
    }

    // The vector registers a value of type `ty` takes: 1 for a float, a register per `vmax` bytes of a
    // vector, 0 for an integer or a pointer.
    const fn vregs(self: &Self, ty: u8, ptr: u32) u32 {
        if !is_vec(ty) {
            return is_float(ty) as u32;
        }
        return (type_bytes(ty, ptr) + self.vmax.max(1) - 1) / self.vmax.max(1);
    }

    // The vector registers (`vregs`) one copy of loop body `u` needs besides the header's parameters: those
    // of the values from before the loop it reads, each once, and the most its own values take at one
    // time, but the values its back edge passes (the parameters' next values, in the parameters'
    // registers). A value counts from its instruction to its last read, so an instruction counts its
    // operands and its result apart, as the generator holds them.
    fn body_regs(self: &mut Self, b: &Body, ptr: u32, u: u32) (u32, u32) {
        let ub = b.blocks[u as usize];
        let n = ub.len as usize;
        // Per instruction of the body the last one that reads it (itself for none), NONE for a value the
        // back edge passes; `ucur`: the values from before the loop.
        fill(&mut self.edges, n, 0);
        self.ucur.truncate(0);
        let mut read: u32 = 0;
        for x in 0..n {
            self.edges[x] = x as u32;
            self.outside_uses(b, b.insts[ub.start as usize + x]);
            for q in 0..self.uses.len() {
                let v = self.uses[q];
                if v == VNONE || (v & VFLAG) != 0 {
                    continue;
                }
                if self.in_body(b, u, v) {
                    self.edges[(v - ub.start) as usize] = ast::pick(x + 1 == n, NONE, x as u32);
                } else if !self.defined_in(v) && self.vregs(b.type_of(v), ptr) != 0 && !self.ucur.contains(&v) {
                    self.ucur.push(v);
                    read += self.vregs(b.type_of(v), ptr);
                }
            }
        }
        let mut made: u32 = 0;
        for x in 0..n {
            let mut live: u32 = 0;
            for d in 0..x + 1 {
                if self.edges[d] != NONE && self.edges[d] as usize >= x {
                    live += self.vregs(b.insts[ub.start as usize + d].ty, ptr);
                }
            }
            made = made.max(live);
        }
        return (read, made);
    }

    // Reduction update `a` of header parameter `pv` (`reduction`) on two accumulators: its operation with
    // `x` for `pv` and `y` for its other operand, at the end of the instructions.
    fn combine(self: &mut Self, b: &mut Body, a: u32, pv: Value, x: Value, y: Value) Value {
        let mut t = b.insts[a as usize];
        if t.op == O_SELECT {
            let mut c = b.insts[t.a as usize];
            c.a = ast::pick(c.a == pv, x, y);
            c.b = ast::pick(c.b == pv, x, y);
            let cv = b.push_at(c, t.a);
            t.b = ast::pick(t.b == pv, x, y);
            t.c = ast::pick(t.c == pv, x, y);
            t.a = cv;
        } else if t.op == O_VOP {
            t.a = b.pool_list([x, y]);
        } else {
            t.a = x;
            t.b = y;
        }
        return b.push_at(t, a);
    }

    // Unroll counted loop `h` (preheader `p`, body `u`) by `k`: the preheader enters a guard that runs the
    // iterations a multiple of `k` covers in a loop of `k` copies of the body, then enters the loop with
    // the rest, which unrolls and vectorizes no more. Each copy's header values are the previous one's back
    // edge arguments, but a reduction's (`ured`, `split_plan`): each copy has its own accumulator, which
    // the loop carries as a parameter after the header's, and a block on the loop's exit combines them.
    fn unroll(self: &mut Self, b: &mut Body, h: u32, p: u32, u: u32, k: u32) {
        let hb = b.blocks[h as usize];
        let ub = b.blocks[u as usize];
        let l0 = b.locs[hb.start as usize];
        let qx = (self.viv & ~VPARAM) - hb.param_start;
        let np = hb.param_len as u32;
        let split = self.ured.contains(&RED_ID) || self.ured.contains(&RED_SAME);
        // The block numbers: guard, unrolled loop, (the block that combines the accumulators,) the loop's
        // new preheader.
        let g = b.blocks.len() as u32;
        let ul = g + 1;
        let xc = g + 2;
        let sp = g + 2 + split as u32;
        let iend = self.unroll_guard(b, h, p, u, k, split, ul, sp);
        // The unrolled loop: `ucur` holds its parameters' values as of the copy at hand (a reduction's
        // accumulators for the copies after the first follow the header's parameters, from `xs` on), `vmap`
        // the header's values for that copy, `imap` the body's.
        let lps = self.vblock_params(b, h);
        self.ucur.truncate(0);
        for q in 0..np {
            self.ucur.push(VPARAM | lps + q);
        }
        for q in 0..np {
            for _ in 1..ast::pick(self.ured[q as usize] != RED_NONE, k, 1u32) {
                self.ucur.push(VPARAM | b.params.len() as u32);
                b.params.push(b.params[(hb.param_start + q) as usize]);
            }
        }
        let lstart = b.insts.len() as u32;
        fill(&mut self.vmap, np as usize, VNONE);
        fill(&mut self.imap, b.insts.len(), NONE);
        self.pmap.truncate(0);
        let te = term(b, u).a;
        for j in 0..k {
            let mut xs = np;
            for q in 0..np {
                let red = self.ured[q as usize] != RED_NONE;
                self.vmap[q as usize] = self.ucur[ast::pick(red && j != 0, xs + j - 1, q) as usize];
                xs += ast::pick(red, k - 1, 0u32);
            }
            for i in ub.start..ub.start + ub.len - 1 {
                self.imap[i as usize] = self.copy_unrolled(b, i, h);
            }
            self.args.truncate(0);
            for q in 0..np {
                self.args.push(self.um(b, h, b.edge_arg(te, q)));
            }
            xs = np;
            for q in 0..np {
                let red = self.ured[q as usize] != RED_NONE;
                self.ucur[ast::pick(red && j != 0, xs + j - 1, q) as usize] = self.args[q as usize];
                xs += ast::pick(red, k - 1, 0u32);
            }
        }
        let more = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_NE, a: self.ucur[qx as usize], b: iend, c: 0 }, l0);
        let back = b.edge(ul, &self.ucur);
        let none: []Value = [];
        let out = if split {
            b.edge(xc, none)
        } else {
            b.edge(sp, &self.ucur)
        };
        let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: more, b: back, c: out }, l0);
        self.vblock(b, ul, lstart, lps, self.ucur.len() as u16, hb.flags, g);
        if split {
            // Each reduction's accumulators into one value, the header's parameter for the loop.
            let cstart = b.insts.len() as u32;
            self.args.truncate(0);
            let mut xs = np;
            for q in 0..np {
                let mut v = self.ucur[q as usize];
                if self.ured[q as usize] != RED_NONE {
                    for j in 1..k {
                        let acc = self.ucur[(xs + j - 1) as usize];
                        v = self.combine(b, b.edge_arg(te, q), VPARAM | hb.param_start + q, v, acc);
                    }
                    xs += k - 1;
                }
                self.args.push(v);
            }
            let to_sp = b.edge(sp, &self.args);
            let _ = self.vi(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: to_sp, b: 0, c: 0 }, l0);
            self.vblock(b, xc, cstart, b.params.len() as u32, 0, hb.flags, g);
        }
        self.unroll_exit(b, h, p, sp, g);
    }

    // The guard of a loop `h` (preheader `p`, latch `u`, counter `viv` stepping up by a constant, bound
    // `vn`) that unrolls by `k`, block `b.blocks.len()`, which `p` enters, of the header's parameters: it
    // enters block `ul` with them when the loop runs `k` iterations or more, else `sp`; with `split`, `ul`
    // also takes the start of each reduction's accumulators for the copies after the first (`ured`: the
    // operation's identity, or the parameter itself). The end of the iterations a multiple of `k` covers.
    fn unroll_guard(self: &mut Self, b: &mut Body, h: u32, p: u32, u: u32, k: u32, split: bool, ul: u32, sp: u32) Value {
        let hb = b.blocks[h as usize];
        let l0 = b.locs[hb.start as usize];
        let qx = (self.viv & ~VPARAM) - hb.param_start;
        let qt = b.params[(self.viv & ~VPARAM) as usize];
        let np = hb.param_len as u32;
        let g = b.blocks.len() as u32;
        let c = self.up_step(b, h, u);
        let gps = self.vblock_params(b, h);
        let gstart = b.insts.len() as u32;
        let i0 = VPARAM | gps + qx;
        let lt = self.vi(
            b,
            Inst { op: O_ICMP, ty: T_I8, aux: ast::pick(self.vsigned, C_SLT, C_ULT), a: i0, b: self.vn, c: 0 },
            l0,
        );
        // The iterations before the test first fails, from `i0 < n`: `n - i0` by 1, else, by `c`,
        // `(n - i0 - 1) / c + 1` (unsigned). The counter does not wrap in them: its values are
        // `i0 + j * c <= n - 1`, so each one is an iteration the loop runs, whatever it does after them.
        let mut its = self.vi(b, Inst { op: O_SUB, ty: qt, aux: 0, a: self.vn, b: i0, c: 0 }, l0);
        let pow2 = c.is_power_of_two();
        let mut cv = VNONE;
        if c > 1 {
            cv = self.vconst(b, qt, ast::pick(pow2, c.trailing_zeros() as u64, c), l0);
            let one = self.vconst(b, qt, 1, l0);
            let d1 = self.vi(b, Inst { op: O_SUB, ty: qt, aux: 0, a: its, b: one, c: 0 }, l0);
            let d2 = self.vi(b, Inst { op: ast::pick(pow2, O_LSHR, O_UDIV), ty: qt, aux: 0, a: d1, b: cv, c: 0 }, l0);
            its = self.vi(b, Inst { op: O_ADD, ty: qt, aux: 0, a: d2, b: one, c: 0 }, l0);
        }
        let z = self.vconst(b, qt, 0, l0);
        let trips = self.vi(b, Inst { op: O_SELECT, ty: qt, aux: 0, a: lt, b: its, c: z }, l0);
        // Those the unrolled loop runs, a multiple of `k`, and the counter's value after them, modulo its
        // width: the unrolled loop leaves when its counter is that value, which it is after no fewer
        // iterations, since their steps add up to less than the counter's range plus `c`.
        let mk = self.vconst(b, qt, ~((k - 1) as u64) & ~0u64 >> (64 - type_bits(qt, 8)) as u64, l0);
        let cnt = self.vi(b, Inst { op: O_AND, ty: qt, aux: 0, a: trips, b: mk, c: 0 }, l0);
        let ok = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_NE, a: cnt, b: z, c: 0 }, l0);
        let span = if c > 1 {
            self.vi(b, Inst { op: ast::pick(pow2, O_SHL, O_MUL), ty: qt, aux: 0, a: cnt, b: cv, c: 0 }, l0)
        } else {
            cnt
        };
        let iend = self.vi(b, Inst { op: O_ADD, ty: qt, aux: 0, a: i0, b: span, c: 0 }, l0);
        self.args.truncate(0);
        for q in 0..np {
            self.args.push(VPARAM | gps + q);
        }
        let to_sp = b.edge(sp, &self.args);
        let te = term(b, u).a;
        for q in 0..ast::pick(split, np, 0u32) {
            let r = self.ured[q as usize];
            if r == RED_NONE {
                continue;
            }
            let v = if r == RED_SAME {
                VPARAM | gps + q
            } else {
                let ty = b.params[(hb.param_start + q) as usize];
                let op = b.insts[b.edge_arg(te, q) as usize].op;
                let id = self.identity(b, op, ast::pick(is_vec(ty), lane_type(ty), ty));
                self.vsplat_const(b, ty, id, l0)
            };
            for _ in 1..k {
                self.args.push(v);
            }
        }
        let to_ul = b.edge(ul, &self.args);
        let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: ok, b: to_ul, c: to_sp }, l0);
        self.vblock(b, g, gstart, gps, hb.param_len, hb.flags, p);
        return iend;
    }

    // Block `sp` (dominated as guard `g` is), loop `h`'s new preheader, which jumps to it with its
    // parameters; preheader `p` enters the guard. The loop runs what the unrolled one leaves and
    // vectorizes or unrolls no more.
    fn unroll_exit(self: &mut Self, b: &mut Body, h: u32, p: u32, sp: u32, g: u32) {
        let hb = b.blocks[h as usize];
        let l0 = b.locs[hb.start as usize];
        let np = hb.param_len as u32;
        let sps = self.vblock_params(b, h);
        let sstart = b.insts.len() as u32;
        self.args.truncate(0);
        for q in 0..np {
            self.args.push(VPARAM | sps + q);
        }
        let to_h = b.edge(h, &self.args);
        let _ = self.vi(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: to_h, b: 0, c: 0 }, l0);
        self.vblock(b, sp, sstart, sps, hb.param_len, hb.flags, g);
        let pe = term(b, p).a;
        b.pool[pe as usize] = g;
        b.blocks.index_mut(h as usize).flags |= BLOCK_NOVEC;
    }

    // A copy of instruction `i` of loop `h` for the copy at hand (`unrolled`), at the end of the
    // instructions with `i`'s location: its value.
    fn copy_unrolled(self: &mut Self, b: &mut Body, i: u32, h: u32) Value {
        let t = self.unrolled(b, b.insts[i as usize], h);
        let v = b.push_at(t, i);
        return v;
    }

    // ---- Unroll and jam ----

    // The copies of the loop around innermost loop `h` (latch `u`) that `jam` runs at once, so that the
    // element each iteration stores (4 or 8 bytes, at the outer counter's index) and the values the inner
    // loop computes for it pack into one 16-byte vector per iteration of the jammed inner loop
    // (`lir::slp`); 0 when the loops are not of this shape: an outer header of a counted test that enters
    // a chain of blocks to the inner header, which leaves for a chain of blocks back to the outer header
    // (`jam_chain`); both loops counted and stepping by 1, the inner one's start and bound outside the
    // outer loop (every copy runs it as often); the first chain and the inner loop read the outer
    // header's counter alone of its parameters; the blocks compute without effects or traps but for
    // loads and the second chain's stores, which touch no byte a load of the first chain or of the inner
    // loop reads (`cl`); the copies take at most `budget` instructions. Sets `jb`, `jiv`, the chains
    // (`jblk`, the first `jna` blocks the first one) and the tables to the outer loop.
    fn jam_factor(
        self: &mut Self,
        b: &Body,
        inner: []u32,
        lparent: []u32,
        preh: []u32,
        h: u32,
        u: u32,
        cl: Classes,
        budget: u32,
    ) u32 {
        if !self.counted(b, h, u) || self.vne || self.vrev || self.vexit {
            return 0;
        }
        let iv = self.viv;
        let n2 = self.vn;
        let ib = b.blocks[h as usize];
        let ivx = (iv & ~VPARAM) - ib.param_start;
        if !self.steps_by_one(b, h, u, iv, ivx) {
            return 0;
        }
        let ho = lparent[h as usize];
        if ho == NONE || preh[ho as usize] == NONE || term(b, ho).op != O_BR {
            return 0;
        }
        let to = term(b, ho);
        let th = term(b, h);
        let ex = ast::pick(b.edge_target(th.b) == u, th.c, th.b);
        let a = if b.edge_target(to.b) as usize < inner.len() && inner[b.edge_target(to.b) as usize] == ho {
            b.edge_target(to.b)
        } else {
            b.edge_target(to.c)
        };
        self.jblk.truncate(0);
        if !self.jam_chain(b, a, h) {
            return 0;
        }
        self.jna = self.jblk.len() as u32;
        if !self.jam_chain(b, b.edge_target(ex), ho) {
            return 0;
        }
        // The outer loop is its header, the chains and the inner loop.
        let nb = b.blocks.len();
        let mut others: u32 = 0;
        for k in 0..inner.len().min(nb) {
            others += (inner[k] == ho) as u32;
        }
        let mut listed: u32 = 1;
        for x in 0..self.jblk.len() {
            let k = self.jblk[x] as usize;
            if k < inner.len() {
                if inner[k] != ho {
                    return 0;
                }
                listed += 1;
            }
        }
        if others != listed || self.preds(b, h) != 2 {
            return 0;
        }
        for k in 0..nb {
            self.inl[k] = false;
        }
        self.lblocks.truncate(0);
        self.lblocks.push(ho);
        self.lblocks.push(h);
        self.lblocks.push(u);
        for x in 0..self.jblk.len() {
            self.lblocks.push(self.jblk[x]);
        }
        for x in 0..self.lblocks.len() {
            self.inl[self.lblocks[x] as usize] = true;
        }
        let hb = b.blocks[ho as usize];
        let nj = self.jblk.len();
        let na = self.jna as usize;
        let lc = self.jblk[nj - 1];
        if !self.counted_by(b, ho, a, lc) || self.vne || self.vrev || self.vexit || !self.steps_by_one(
            b,
            ho,
            lc,
            self.viv,
            (self.viv & ~VPARAM) - hb.param_start,
        ) || self.defined_in(n2) || self.defined_in(b.edge_arg(term(b, self.jblk[na - 1]).a, ivx)) {
            return 0;
        }
        // The effects, and the outer header's values the first chain and the inner loop read.
        let mut size: u32 = 0;
        for x in 0..nj + 1 {
            let k = if x == nj {
                u
            } else {
                self.jblk[x]
            };
            let late = x >= na && x < nj;
            let bk = b.blocks[k as usize];
            size += bk.len - 1;
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                let mem = (t.op == O_LOAD || t.op == O_STORE && late) && (t.aux & MEM_VOLATILE) == 0;
                if i + 1 < bk.start + bk.len && !mem && !cf_pure(b, t) {
                    return 0;
                }
                if late {
                    continue;
                }
                self.outside_uses(b, t);
                for q in 0..self.uses.len() {
                    let v = self.uses[q];
                    if v != VNONE && (v & VPARAM) != 0 && v != self.viv && self.powner[(v & ~VPARAM) as usize] == ho {
                        return 0;
                    }
                }
            }
        }
        // The second chain's stores, apart from the loads the copies run before them; the element stored at
        // the outer counter's index.
        let mut sz: u32 = 0;
        for x in na..nj {
            let cb = b.blocks[self.jblk[x] as usize];
            for i in cb.start..cb.start + cb.len - 1 {
                let s = b.insts[i as usize];
                if s.op != O_STORE {
                    continue;
                }
                for y in 0..na + 1 {
                    let k = if y == na {
                        u
                    } else {
                        self.jblk[y]
                    };
                    let bk = b.blocks[k as usize];
                    for j in bk.start..bk.start + bk.len - 1 {
                        if b.insts[j as usize].op == O_LOAD && !self.apart(cl, i, j) {
                            return 0;
                        }
                    }
                }
                if (s.a & (VPARAM | VFLAG)) != 0 || !self.defined_in(s.b) {
                    continue;
                }
                let st = b.type_of(s.b);
                let ad = b.insts[s.a as usize];
                let n = type_bytes(st, 8);
                if !is_vec(st) && st != T_I128 && (n == 4 || n == 8) && ad.op == O_PTRADD && ad.b == self.viv && scale_of(
                    ad,
                ) == n && !self.defined_in(ad.a) {
                    sz = n;
                }
            }
        }
        if sz == 0 || VBYTES / sz * size > budget {
            return 0;
        }
        self.jb = [ho, preh[ho as usize], h, u];
        self.jiv = iv;
        return VBYTES / sz;
    }

    // Block `k0` and the blocks after it up to block `end` (not included), onto `jblk`: at most JAM_CHAIN,
    // each entered from the one before alone (`k0` from outside the chain) and ending in a jump to the
    // next. Whether they are such a chain.
    fn jam_chain(self: &mut Self, b: &Body, k0: u32, end: u32) bool {
        let mut k = k0;
        for _ in 0..JAM_CHAIN {
            let t = term(b, k);
            if k == end || t.op != O_JMP || self.preds(b, k) != 1 {
                return false;
            }
            self.jblk.push(k);
            if b.edge_target(t.a) == end {
                return true;
            }
            k = b.edge_target(t.a);
        }
        return false;
    }

    // The edges into block `k`.
    fn preds(self: &mut Self, b: &Body, k: u32) u32 {
        let mut n: u32 = 0;
        for j in 0..b.blocks.len() {
            b.succ_edges(term(b, j as u32), &mut self.edges);
            for e in 0..self.edges.len() {
                n += (b.edge_target(self.edges[e]) == k) as u32;
            }
        }
        return n;
    }

    // Unroll the loop `jam_factor` took by `k` and jam the copies of its inner loop into one: a guard
    // (`unroll_guard`) enters a block of the copies of the first chain, each with its counter's value,
    // which enters one inner loop of the copies' parameters (the counter one, copy 0's) that tests copy
    // 0's counter and runs the copies of its body, then leaves for a block of the copies of the second
    // chain in order, each with the outer header's values the previous one passes back, which enters the
    // first block again or the outer loop's new preheader with the iterations left (`unroll_exit`).
    fn jam(self: &mut Self, b: &mut Body, k: u32) {
        let ho = self.jb[0];
        let p = self.jb[1];
        let h = self.jb[2];
        let u = self.jb[3];
        let na = self.jna as usize;
        let nj = self.jblk.len();
        let hb = b.blocks[ho as usize];
        let ib = b.blocks[h as usize];
        let ub = b.blocks[u as usize];
        let l0 = b.locs[hb.start as usize];
        let qx = (self.viv & ~VPARAM) - hb.param_start;
        let qt = b.params[(self.viv & ~VPARAM) as usize];
        let np = hb.param_len as u32;
        let ni = ib.param_len as u32;
        let ivx = (self.jiv & ~VPARAM) - ib.param_start;
        let th = term(b, h);
        let ex = ast::pick(b.edge_target(th.b) == u, th.c, th.b);
        // The block numbers: guard, first chain's copies, inner header, its body, second chain's copies,
        // the outer loop's new preheader.
        let g = b.blocks.len() as u32;
        let ua = g + 1;
        let fh = g + 2;
        let fb = g + 3;
        let fc = g + 4;
        let sp = g + 5;
        fill(&mut self.imap, b.insts.len(), NONE);
        fill(&mut self.pmap, b.params.len(), NONE);
        let iend = self.unroll_guard(b, ho, p, self.jblk[nj - 1], k, false, ua, sp);
        // The first chain's copies, and the inner loop's start values.
        let lps = self.vblock_params(b, ho);
        let ustart = b.insts.len() as u32;
        self.vmap.truncate(0);
        for q in 0..np {
            self.vmap.push(VPARAM | lps + q);
        }
        self.jq.truncate(0);
        self.jcopy.truncate(0);
        self.args.truncate(0);
        let q0 = VPARAM | lps + qx;
        for j in 0..k {
            let qj = if j == 0 {
                q0
            } else {
                let cj = self.vconst(b, qt, j, l0);
                self.vi(b, Inst { op: O_ADD, ty: qt, aux: 0, a: q0, b: cj, c: 0 }, l0)
            };
            self.jq.push(qj);
            self.vmap[qx as usize] = qj;
            self.jam_blocks(b, ho, 0, na, NONE, true);
            let te = term(b, self.jblk[na - 1]).a;
            for x in 0..ni {
                self.args.push(self.um(b, ho, b.edge_arg(te, x)));
            }
        }
        let to_fh = b.edge(fh, &self.args);
        let _ = self.vi(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: to_fh, b: 0, c: 0 }, l0);
        self.vblock(b, ua, ustart, lps, hb.param_len, hb.flags, g);
        // The inner header: copy `j`'s parameter `x` is `fps + j * ni + x`; its test copy 0's.
        let fps = b.params.len() as u32;
        for _ in 0..k {
            for x in 0..ni {
                let pt = b.params[(ib.param_start + x) as usize];
                b.params.push(pt);
            }
        }
        self.jam_params(b, h, fps, ni, ivx, 0);
        let fstart = b.insts.len() as u32;
        let cv = self.copy_unrolled(b, ib.start, ho);
        self.imap[ib.start as usize] = cv;
        self.args.truncate(0);
        let to_fb = b.edge(fb, &self.args);
        let to_fc = b.edge(fc, &self.args);
        let (eb, ec) = if b.edge_target(th.b) == u {
            (to_fb, to_fc)
        } else {
            (to_fc, to_fb)
        };
        let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: cv, b: eb, c: ec }, l0);
        self.vblock(b, fh, fstart, fps, (k * ni) as u16, ib.flags & ~BLOCK_EPI | BLOCK_NOVEC, g);
        // The inner body: each copy with its counter, its copy of the first chain and its parameters.
        let bstart = b.insts.len() as u32;
        self.jargs.truncate(0);
        for j in 0..k {
            self.jam_copy(b, j, k, h, fps, ni, ivx);
            self.vmap[qx as usize] = self.jq[j as usize];
            for i in ub.start..ub.start + ub.len - 1 {
                self.imap[i as usize] = self.copy_unrolled(b, i, ho);
            }
            let te = term(b, u).a;
            for x in 0..ni {
                self.jargs.push(self.um(b, ho, b.edge_arg(te, x)));
            }
        }
        for j in 1..k {
            self.jargs[(j * ni + ivx) as usize] = self.jargs[ivx as usize];
        }
        let back = b.edge(fh, &self.jargs);
        let _ = self.vi(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: back, b: 0, c: 0 }, l0);
        self.vblock(b, fb, bstart, b.params.len() as u32, 0, ub.flags, g);
        // The second chain's copies in order, the outer header's values passed from one to the next.
        let cstart = b.insts.len() as u32;
        for q in 0..np {
            self.vmap[q as usize] = VPARAM | lps + q;
        }
        for j in 0..k {
            self.jam_copy(b, j, k, h, fps, ni, ivx);
            self.jam_blocks(b, ho, na, nj, ex, false);
            let te = term(b, self.jblk[nj - 1]).a;
            self.args.truncate(0);
            for q in 0..np {
                self.args.push(self.um(b, ho, b.edge_arg(te, q)));
            }
            for q in 0..np {
                self.vmap[q as usize] = self.args[q as usize];
            }
        }
        let more = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_NE, a: self.vmap[qx as usize], b: iend, c: 0 }, l0);
        let again = b.edge(ua, &self.args);
        let out = b.edge(sp, &self.args);
        let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: more, b: again, c: out }, l0);
        self.vblock(b, fc, cstart, b.params.len() as u32, 0, b.blocks[self.jblk[nj - 1] as usize].flags, g);
        self.unroll_exit(b, ho, p, sp, g);
    }

    // Copies of chain blocks `jblk[from .. to]` of the loop of header `ho` for the copy at hand, in order:
    // each block's parameters the arguments of the edge into it (`e` for the first), its instructions
    // copied (`copy_unrolled`); with `keep`, each parameter's and instruction's value onto `jcopy`.
    fn jam_blocks(self: &mut Self, b: &mut Body, ho: u32, from: usize, to: usize, e: u32, keep: bool) {
        let mut pe = e;
        for x in from..to {
            let k = self.jblk[x];
            let bk = b.blocks[k as usize];
            for q in 0..bk.param_len as u32 {
                let v = self.um(b, ho, b.edge_arg(pe, q));
                self.pmap[(bk.param_start + q) as usize] = v;
                if keep {
                    self.jcopy.push(v);
                }
            }
            for i in bk.start..bk.start + bk.len - 1 {
                let v = self.copy_unrolled(b, i, ho);
                self.imap[i as usize] = v;
                if keep {
                    self.jcopy.push(v);
                }
            }
            pe = term(b, k).a;
        }
    }

    // The maps for copy `j` of the `k` of `jam`: the inner header's parameters (`fps`, `ni` per copy; the
    // counter `ivx` copy 0's) and the first chain's values (`jcopy`, as `jam_blocks` kept them).
    const fn jam_copy(self: &mut Self, b: &Body, j: u32, k: u32, h: u32, fps: u32, ni: u32, ivx: u32) {
        self.jam_params(b, h, fps, ni, ivx, j);
        let mut s = j as usize * self.jcopy.len() / k as usize;
        for x in 0..self.jna as usize {
            let bk = b.blocks[self.jblk[x] as usize];
            for q in 0..bk.param_len as u32 {
                self.pmap[(bk.param_start + q) as usize] = self.jcopy[s];
                s += 1;
            }
            for i in bk.start..bk.start + bk.len - 1 {
                self.imap[i as usize] = self.jcopy[s];
                s += 1;
            }
        }
    }

    // `pmap` of inner header `h`'s parameters for copy `j` of `jam`.
    const fn jam_params(self: &mut Self, b: &Body, h: u32, fps: u32, ni: u32, ivx: u32, j: u32) {
        let ps = b.blocks[h as usize].param_start;
        for x in 0..ni {
            self.pmap[(ps + x) as usize] = VPARAM | fps + if x == ivx {
                0u32
            } else {
                j * ni
            } + x;
        }
    }

    // Value `v` of loop `h` in the copy at hand (`unroll`, `linearize`): a header parameter's value
    // (`vmap`), another parameter's (`pmap`, NONE: itself), a body instruction's copy (`imap`), any other
    // as it is.
    const fn um(self: &Self, b: &Body, h: u32, v: Value) Value {
        let hb = b.blocks[h as usize];
        if v != VNONE && (v & VPARAM) != 0 {
            let x = v & ~VPARAM;
            if x >= hb.param_start && x < hb.param_start + hb.param_len as u32 {
                return self.vmap[(x - hb.param_start) as usize];
            }
        }
        return self.lin_map(v);
    }

    // Body instruction `t0` of loop `h` for the copy at hand (`um`): its values the copy's.
    fn unrolled(self: &Self, b: &mut Body, t0: Inst, h: u32) Inst {
        let mut t = t0;
        let f = op_form(t.op);
        if lv::operand_a(f) {
            t.a = self.um(b, h, t.a);
        }
        if lv::operand_b(f) {
            t.b = self.um(b, h, t.b);
        }
        if lv::operand_c(f) {
            t.c = self.um(b, h, t.c);
        }
        if f == F_VOP {
            let at = b.pool.len() as u32;
            for q in 0..t.b {
                let v = self.um(b, h, b.pool[(t.a + q) as usize]);
                b.pool.push(v);
            }
            t.a = at;
        }
        return t;
    }

    // ---- Lane counts ----

    // The lane masks whose set lanes each iteration of loop body `u` counts into header parameter `pv` (an
    // integer of at most 64 bits) through back edge argument `nx`, pushed to `ms`: `nx` is `pv` plus or
    // minus a `reduce_add` of a sum of masks (each lane all ones or 0, `lane_mask`: the count negated, the
    // form `lir::opt`'s `mask_count` gives a mask's count) through negations, sign extensions, truncations
    // and zero extensions of a value that is not negative. The masks hold at most 127 lanes together, so
    // the count and its negation are exact in every integer type. `pv` is read by the sum alone and each
    // value of the sum once: the sum goes with the count. The masks are vectors of VBYTES to `vmax` bytes.
    // (The masks' type, whether the count is taken from `pv`); type 0 when `nx` is no such sum.
    fn lane_count(self: &mut Self, b: &Body, u: u32, pv: Value, nx: Value, ms: &mut Vector<Value>) (u8, bool) {
        let ct = b.params[(pv & ~VPARAM) as usize];
        if !is_int(ct) || ct == T_I128 || !self.in_body(b, u, nx) {
            return (0u8, false);
        }
        let t = b.insts[nx as usize];
        if (t.op != O_ADD || t.a != pv && t.b != pv) && (t.op != O_SUB || t.a != pv) {
            return (0u8, false);
        }
        // The values from the sum's operand down to the `reduce_add`: at most 7.
        let mut chain: [Value; 7] = [VNONE; 7];
        let mut n: usize = 0;
        let mut v = ast::pick(t.a == pv, t.b, t.a);
        // The negations so far, and whether a zero extension came after an even or an odd count of them.
        let mut negs: u32 = (t.op == O_SUB) as u32;
        let mut zext: [bool; 2] = [false, false];
        // Each step takes one negation, extension or truncation: at most 6 (1 to 8 bytes and back).
        for _ in 0..6 {
            if !self.in_body(b, u, v) {
                break;
            }
            let x = b.insts[v as usize];
            if is_vec(x.ty) || x.op != O_NEG && x.op != O_SEXT && x.op != O_ZEXT && x.op != O_TRUNC {
                break;
            }
            chain[n] = v;
            n += 1;
            negs += (x.op == O_NEG) as u32;
            if x.op == O_ZEXT {
                zext[(negs & 1) as usize] = true;
            }
            v = x.a;
        }
        if !self.in_body(b, u, v) {
            return (0u8, false);
        }
        let r = b.insts[v as usize];
        // The `reduce_add` is the count negated: a zero extension reads it after an odd count of negations.
        if r.op != O_VOP || r.b != 1 || (r.aux & VOP_CODE) as u32 != core::OP_SIMD + core::SIMD_REDUCE_ADD as u32 || zext[(negs & 1) as usize] {
            return (0u8, false);
        }
        chain[n] = v;
        n += 1;
        let top = b.pool[r.a as usize];
        let vt = b.type_of(top);
        let nb = type_bytes(vt, 8);
        if !is_int(lane_type(vt)) || nb < VBYTES || nb > self.vmax || self.reads(b, u, pv) != 1 || self.reads(b, u, nx) != 1 {
            return (0u8, false);
        }
        for j in 0..n {
            if self.reads(b, u, chain[j]) != 1 {
                return (0u8, false);
            }
        }
        let at = ms.len();
        ms.push(top);
        let mut j = at;
        // Each step takes a sum of two apart or passes a mask: at most 127 masks.
        while j < ms.len() {
            let m = ms[j];
            if (ms.len() - at) as u32 * lanes(vt) > 127 {
                return (0u8, false);
            }
            if self.in_body(b, u, m) && b.insts[m as usize].op == O_ADD && self.reads(b, u, m) == 1 {
                ms[j] = b.insts[m as usize].a;
                ms.push(b.insts[m as usize].b);
            } else if lane_mask(b, m, 4) {
                j += 1;
            } else {
                return (0u8, false);
            }
        }
        return (vt, (negs & 1) == 0);
    }

    // Vector `s` of 8-byte lanes plus the lanes of `v` (as many bytes, narrower lanes) zero-extended and
    // summed in each 8 bytes, at location `l`: a widening sum (`O_VSUMW`) where the target computes it in
    // registers (`vsumw`), else `v`'s low and high halves each interleaved with zeros (`vziplo`, `vziphi`),
    // read as lanes twice as wide and added, until the lanes are 8 bytes.
    fn lanes_wide(self: &mut Self, b: &mut Body, s: Value, v: Value, l: u32) Value {
        let st = b.type_of(s);
        let mut t = b.type_of(v);
        if (self.vsumw & sumw_bit(type_bytes(lane_type(t), 8), 8)) != 0 {
            return self.vi(b, Inst { op: O_VSUMW, ty: st, aux: 0, a: s, b: v, c: VNONE }, l);
        }
        let mut x = v;
        // Each step doubles the lanes' width: at most 3.
        while t != st {
            let z = self.vsplat_const(b, t, 0, l);
            let lo = self.vi(b, Inst { op: O_VZIPLO, ty: t, aux: 0, a: x, b: z, c: VNONE }, l);
            let hi = self.vi(b, Inst { op: O_VZIPHI, ty: t, aux: 0, a: x, b: z, c: VNONE }, l);
            t = vec_type(int_type(2 * type_bytes(lane_type(t), 8)), lanes(t) / 2);
            let wl = self.vi(b, Inst { op: O_BITCAST, ty: t, aux: 0, a: lo, b: VNONE, c: VNONE }, l);
            let wh = self.vi(b, Inst { op: O_BITCAST, ty: t, aux: 0, a: hi, b: VNONE, c: VNONE }, l);
            x = self.vi(b, Inst { op: O_ADD, ty: t, aux: 0, a: wl, b: wh, c: 0 }, l);
        }
        return self.vi(b, Inst { op: O_ADD, ty: st, aux: 0, a: s, b: x, c: 0 }, l);
    }

    // Sum `c` plus the count that the `n` accumulators from parameter `acc` hold, or less it (`minus`), at
    // location `l`. Each lane holds its count negated. Lanes at least as wide as the sum wrap as it does:
    // the accumulators add as they are and reduce to the count negated. Narrower lanes hold at most their
    // greatest value (`lane_cap`): negated, they add as 8-byte lanes (`lanes_wide`) when the accumulator
    // is a vector of VBYTES to `vmax` bytes, else as lanes zero-extended to the sum's width.
    fn lanes_sum(self: &mut Self, b: &mut Body, c: Value, acc: Value, n: u32, minus: bool, l: u32) Value {
        let ct = b.type_of(c);
        let vt = b.type_of(acc);
        let vb = type_bytes(vt, 8);
        let wrap = type_bits(lane_type(vt), 8) >= type_bits(ct, 8);
        let by8 = !wrap && vb >= VBYTES && vb <= self.vmax;
        let st = if wrap {
            vt
        } else if by8 {
            vec_type(T_I64, vb / 8)
        } else {
            vec_type(ct, lanes(vt))
        };
        self.wide = self.wide || type_bytes(st, 8) > self.vmax;
        let mut s = VNONE;
        if by8 {
            s = self.vsplat_const(b, st, 0, l);
        }
        for j in 0..n {
            let mut x = acc + j;
            if !wrap {
                x = self.vi(b, Inst { op: O_NEG, ty: vt, aux: 0, a: x, b: VNONE, c: VNONE }, l);
            }
            if by8 {
                s = self.lanes_wide(b, s, x, l);
                continue;
            }
            if !wrap {
                x = self.vconv(b, Inst { op: O_ZEXT, ty: st, aux: 0, a: x, b: VNONE, c: VNONE }, l);
            }
            s = if s == VNONE {
                x
            } else {
                self.vi(b, Inst { op: O_ADD, ty: st, aux: 0, a: s, b: x, c: 0 }, l)
            };
        }
        let one = [s];
        let pl = b.pool_list(one[0..1]);
        let code = (core::OP_SIMD + core::SIMD_REDUCE_ADD as u32) as u16;
        let mut x = self.vi(b, Inst { op: O_VOP, ty: lane_type(st), aux: code, a: pl, b: 1, c: VNONE }, l);
        if lane_type(st) != ct {
            x = self.vi(b, Inst { op: O_TRUNC, ty: ct, aux: 0, a: x, b: VNONE, c: VNONE }, l);
        }
        return self.vi(b, Inst { op: ast::pick(wrap == minus, O_ADD, O_SUB), ty: ct, aux: 0, a: c, b: x, c: 0 }, l);
    }

    // The lesser of unsigned integer `v` and constant `k`, at location `l`.
    fn at_most(self: &mut Self, b: &mut Body, v: Value, k: u64, l: u32) Value {
        let ty = b.type_of(v);
        let kv = self.vconst(b, ty, k, l);
        let less = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_ULT, a: v, b: kv, c: 0 }, l);
        return self.vi(b, Inst { op: O_SELECT, ty: ty, aux: 0, a: less, b: v, c: kv }, l);
    }

    // Counted loop `h` (preheader `p`, body `u`) whose parameters sum the counts of lane masks' set lanes
    // (`lane_count`), with the counts in lane accumulators: a vector that adds each iteration's mask holds
    // per lane the count negated, exact while it adds no more masks than the lane's greatest value. The
    // preheader enters a guard of the header's parameters. While a step of the counter or more is left
    // (`(n - i0) & -step` when `i0 < n`: iterations the loop runs, with no counter past the bound), the guard
    // enters an inner counted loop of a copy of the body that runs them, an accumulator per mask from zero
    // in place of each sum; a block then adds the accumulators' lanes to the sums and enters the guard
    // again. Lanes narrower than their sum count at most their greatest value of iterations per entry (255
    // for bytes), and their lanes negated add as 8-byte lanes; lanes as wide as their sum wrap as it does
    // and add by one `reduce_add` (`lanes_sum`). Where every lane counts all the iterations the counter's
    // type holds, or all that an unsigned bound's greatest value allows (`top_of`), that block enters the
    // loop instead. The loop runs what the guard leaves (less than a step, and all that follows a counter
    // that wraps) and takes no transform again (`BLOCK_NOVEC`); its header jumps to its exit where nothing
    // is left: a `<` test, the counter's start and the bound multiples of the step. Not for a body that
    // leaves the loop or reads the header's test, a counter down, a step that is no power of 2, or more
    // masks than `vaccs` registers. Whether it did.
    fn count_lanes(self: &mut Self, b: &mut Body, ptr: u32, h: u32, p: u32, u: u32) bool {
        if !self.counted(b, h, u) || self.vexit || self.vrev {
            return false;
        }
        let hb = b.blocks[h as usize];
        let ub = b.blocks[u as usize];
        let np = hb.param_len as u32;
        let te = term(b, u).a;
        // The masks, and per sum (its parameter's index, its first mask, its masks' type, whether it takes
        // the count from the parameter).
        let mut ms = Vector::<Value>::new();
        let mut sums = Vector::<(u32, u32, u8, bool)>::new();
        for q in 0..np {
            let pv = VPARAM | hb.param_start + q;
            let at = ms.len();
            let (vt, minus) = if pv == self.viv {
                (0u8, false)
            } else {
                self.lane_count(b, u, pv, b.edge_arg(te, q), &mut ms)
            };
            if vt == 0 {
                ms.truncate(at);
            } else {
                sums.push((q, at as u32, vt, minus));
            }
        }
        if sums.len() == 0 {
            return false;
        }
        let qx = (self.viv & ~VPARAM) - hb.param_start;
        let qt = b.params[(self.viv & ~VPARAM) as usize];
        let step = self.step_of(b, h, u, self.viv, qx);
        if !step.is_power_of_two() || self.vaccs != 0 && ms.len() as u32 > self.vaccs || self.reads(b, u, term(b, h).a) != 0 {
            return false;
        }
        // The most iterations per entry of the inner loop, 0 for no bound: as many as each sum's
        // accumulators hold masks (`lane_cap`). No bound either where the counter's type holds no more
        // steps than that, or an unsigned bound's greatest value (`top_of`).
        let mut cap: u64 = 0;
        for r in 0..sums.len() {
            let (q, _, vt, _) = sums[r];
            cap = lane_cap(cap, vt, b.params[(hb.param_start + q) as usize]);
        }
        let top = mask_of(type_bits(qt, ptr));
        if cap >= top / step || !self.vsigned && top_of(b, self.vn, type_bits(qt, ptr), 4) <= cap * step {
            cap = 0;
        }
        let init = b.edge_arg(term(b, p).a, qx);
        let whole = step == 1 || mult_of(b, init, step, MULT_DEPTH) && mult_of(b, self.vn, step, MULT_DEPTH);
        let l0 = b.locs[hb.start as usize];
        let cond = ast::pick(self.vsigned, C_SLT, C_ULT);
        // The block numbers: guard, the inner loop's preheader, header and body, the sums' block, the
        // loop's new preheader.
        let g = b.blocks.len() as u32;
        let ip = g + 1;
        let ih = g + 2;
        let ib = g + 3;
        let fl = g + 4;
        let sp = g + 5;
        let gps = self.vblock_params(b, h);
        let gstart = b.insts.len() as u32;
        let i0 = VPARAM | gps + qx;
        let lt = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: cond, a: i0, b: self.vn, c: 0 }, l0);
        let d = self.vi(b, Inst { op: O_SUB, ty: qt, aux: 0, a: self.vn, b: i0, c: 0 }, l0);
        let z = self.vconst(b, qt, 0, l0);
        let mut trips = self.vi(b, Inst { op: O_SELECT, ty: qt, aux: 0, a: lt, b: d, c: z }, l0);
        if cap != 0 {
            trips = self.at_most(b, trips, cap * step, l0);
        }
        let mk = self.vconst(b, qt, ~(step - 1) & top, l0);
        let cnt = self.vi(b, Inst { op: O_AND, ty: qt, aux: 0, a: trips, b: mk, c: 0 }, l0);
        let iend = self.vi(b, Inst { op: O_ADD, ty: qt, aux: 0, a: i0, b: cnt, c: 0 }, l0);
        // Whether `cnt` is not 0, as the inner header's test of its first iteration, which this branch
        // then decides: `i0 + cnt` is at most the bound.
        let ok = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: cond, a: i0, b: iend, c: 0 }, l0);
        self.args.truncate(0);
        for q in 0..np {
            self.args.push(VPARAM | gps + q);
        }
        let none: []Value = [];
        let to_ip = b.edge(ip, none);
        let to_sp = b.edge(sp, &self.args);
        let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: ok, b: to_ip, c: to_sp }, l0);
        self.vblock(b, g, gstart, gps, hb.param_len, hb.flags, p);
        // The inner header's parameters: the header's but the sums, then an accumulator per mask.
        // `vmap`: per header parameter its value in the inner loop, a sum's the guard's.
        let pstart = b.insts.len() as u32;
        let ips = b.params.len() as u32;
        let mut nk: u32 = 0;
        let mut si: usize = 0;
        self.vmap.truncate(0);
        self.args.truncate(0);
        for q in 0..np {
            if si < sums.len() && sums[si].0 == q {
                self.vmap.push(VPARAM | gps + q);
                si += 1;
            } else {
                self.vmap.push(VPARAM | ips + nk);
                self.args.push(VPARAM | gps + q);
                nk += 1;
            }
        }
        for j in 0..ms.len() {
            let vt = b.type_of(ms[j]);
            self.args.push(self.vsplat_const(b, vt, 0, l0));
        }
        let to_ih = b.edge(ih, &self.args);
        let _ = self.vi(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: to_ih, b: 0, c: 0 }, l0);
        self.vblock(b, ip, pstart, ips, 0, hb.flags, g);
        for q in 0..np {
            if (self.vmap[q as usize] & ~VPARAM) >= ips {
                let pt = b.params[(hb.param_start + q) as usize];
                b.params.push(pt);
            }
        }
        for j in 0..ms.len() {
            let vt = b.type_of(ms[j]);
            b.params.push(vt);
        }
        let istart = b.insts.len() as u32;
        let more = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: cond, a: self.vmap[qx as usize], b: iend, c: 0 }, l0);
        let to_ib = b.edge(ib, none);
        let to_fl = b.edge(fl, none);
        let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: more, b: to_ib, c: to_fl }, l0);
        self.vblock(b, ih, istart, ips, (nk + ms.len() as u32) as u16, hb.flags, ip);
        // The inner body: the body's copy, then each accumulator plus its mask.
        let bstart = b.insts.len() as u32;
        fill(&mut self.imap, b.insts.len(), NONE);
        self.pmap.truncate(0);
        for i in ub.start..ub.start + ub.len - 1 {
            self.imap[i as usize] = self.copy_unrolled(b, i, h);
        }
        self.args.truncate(0);
        for q in 0..np {
            if (self.vmap[q as usize] & ~VPARAM) >= ips {
                self.args.push(self.um(b, h, b.edge_arg(te, q)));
            }
        }
        for j in 0..ms.len() {
            let m = self.um(b, h, ms[j]);
            let vt = b.type_of(m);
            let acc = VPARAM | ips + nk + j as u32;
            self.args.push(self.vi(b, Inst { op: O_ADD, ty: vt, aux: 0, a: acc, b: m, c: 0 }, l0));
        }
        let back = b.edge(ih, &self.args);
        let _ = self.vi(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: back, b: 0, c: 0 }, l0);
        self.vblock(b, ib, bstart, b.params.len() as u32, 0, ub.flags, ih);
        // The sums' block.
        let fstart = b.insts.len() as u32;
        self.args.truncate(0);
        si = 0;
        for q in 0..np {
            if si == sums.len() || sums[si].0 != q {
                self.args.push(self.vmap[q as usize]);
                continue;
            }
            let (_, at, _, minus) = sums[si];
            let end = if si + 1 < sums.len() {
                sums[si + 1].1
            } else {
                ms.len() as u32
            };
            si += 1;
            self.args.push(self.lanes_sum(b, VPARAM | gps + q, VPARAM | ips + nk + at, end - at, minus, l0));
        }
        let on = b.edge(ast::pick(cap != 0, g, sp), &self.args);
        let _ = self.vi(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: on, b: 0, c: 0 }, l0);
        self.vblock(b, fl, fstart, b.params.len() as u32, 0, hb.flags, ih);
        self.unroll_exit(b, h, p, sp, g);
        if whole && !self.vne {
            let th = term(b, h);
            let out = ast::pick(b.edge_target(th.b) == u, th.c, th.b);
            b.insts[(hb.start + hb.len - 1) as usize] = Inst { op: O_JMP, ty: T_NONE, aux: 0, a: out, b: 0, c: 0 };
        }
        return true;
    }

    // ---- If-conversion ----

    // Loop `h` (latch `u`, its blocks `lblocks`) whose body branches on `c` at the end of its first block,
    // the two sides joining at `u` (each through its edge, or a block without parameters that jumps there),
    // `u` jumping back: a new block of the body's instructions in order (the first block's, each side's,
    // a select on `c` for each parameter of `u` whose sides' values differ, then `u`'s) that jumps back to
    // `h`, which enters it; the loop's blocks `h` and it (preheader `p`). A side runs only what may run in
    // every iteration: pure instructions that cannot trap, loads of an element the loop reads or writes in
    // every iteration, and loads of an element of a slice at least as long as the bound of the header's
    // test (`side_counted`). The block, NONE when the loop is not of this shape; `unlinearize` takes it
    // back, `commit_linear` keeps it.
    fn linearize(self: &mut Self, b: &mut Body, h: u32, p: u32, u: u32) u32 {
        self.lkeep = false;
        self.lsplit = NONE;
        let th = term(b, h);
        if th.op != O_BR || u == h {
            let _ = self.no("its branches are not one test in its body", 0);
            return NONE;
        }
        let tu = term(b, u);
        let u_jmp = tu.op == O_JMP && b.edge_target(tu.a) == h;
        let u_ex = tu.op == O_BR && (tu.a & (VPARAM | VFLAG)) == 0 && tu.a != VNONE && (b.edge_target(tu.b) == h && !self.inl[b.edge_target(
            tu.c,
        ) as usize] || b.edge_target(tu.c) == h && !self.inl[b.edge_target(tu.b) as usize]);
        if !u_jmp && !u_ex {
            let _ = self.no("its branches are not one test in its body", 0);
            return NONE;
        }
        let ein = ast::pick(self.inl[b.edge_target(th.b) as usize], th.b, th.c);
        let e = b.edge_target(ein);
        let te = term(b, e);
        if u_ex {
            if e != u && e != h && b.edge_nargs(ein) == 0 {
                return self.linearize_dag(b, h, p, u, ein, e);
            }
            let _ = self.no("its branches are not one test in its body", 0);
            return NONE;
        }
        // A body of one block that stores through a select of two pointers (`split_store`): copied with
        // each such store as two, each pointer's under its lanes of the select's condition.
        let one = e == u && b.edge_nargs(ein) == 0 && self.lblocks.len() == 2;
        if e != u && e != h && b.edge_nargs(ein) == 0 && te.op == O_SWITCH {
            let sw = self.linearize_switch(b, h, p, u, ein, e, te);
            if sw != NONE {
                return sw;
            }
            self.lkeep = false;
            self.lsplit = NONE;
            return self.linearize_dag(b, h, p, u, ein, e);
        }
        if !one && (e == u || e == h || b.edge_nargs(ein) != 0 || te.op != O_BR) {
            if e != u && e != h && b.edge_nargs(ein) == 0 {
                return self.linearize_dag(b, h, p, u, ein, e);
            }
            let _ = self.no("its body has more than one branch, or exits early", 0);
            return NONE;
        }
        if !one && (!self.inl[b.edge_target(te.b) as usize] || !self.inl[b.edge_target(te.c) as usize]) {
            let ex0 = self.linearize_exit(b, h, u, ein, e, te);
            if ex0 != NONE {
                return ex0;
            }
            self.lkeep = false;
            self.lsplit = NONE;
            return self.linearize_dag(b, h, p, u, ein, e);
        }
        // Each side: its edge into `u` and its block (NONE: none).
        let (mut ex, mut ax) = if one {
            (NONE, NONE)
        } else {
            self.lin_side(b, te.b, e, u)
        };
        let (mut ey, mut ay) = if one {
            (NONE, NONE)
        } else {
            self.lin_side(b, te.c, e, u)
        };
        // A side that ends in a branch of its own, one edge into `u` and the other into a block that jumps
        // there (`lin_nest`; `u` without parameters): that block's stores take both conditions.
        let mut nw = NONE;
        let mut nc = VNONE;
        let mut npol = false;
        let mut ntrue = false;
        if !one && ex == NONE != (ey == NONE) && b.blocks[u as usize].param_len == 0 {
            let s = ast::pick(ex == NONE, te.b, te.c);
            let (a, w, c, pol) = self.lin_nest(b, s, e, u);
            if a != NONE {
                ntrue = ex == NONE;
                if ntrue {
                    ex = s;
                    ax = a;
                } else {
                    ey = s;
                    ay = a;
                }
                nw = w;
                nc = c;
                npol = pol;
            }
        }
        if !one && (ex == NONE || ey == NONE || ax != NONE && ax == ay) {
            let dag = self.linearize_dag(b, h, p, u, ein, e);
            if dag != NONE {
                return dag;
            }
            let _ = self.no("its branch's sides do not meet again at once", 0);
            return NONE;
        }
        let nl = ast::pick(one, 2, 3 + (ax != NONE) as usize + (ay != NONE) as usize + (nw != NONE) as usize);
        if self.lblocks.len() != nl {
            let dag = self.linearize_dag(b, h, p, u, ein, e);
            if dag != NONE {
                return dag;
            }
            let _ = self.no("its body has more than one branch, or exits early", 0);
            return NONE;
        }
        // The instructions: forms the vectorizer reads; on a side, what may run in every iteration. Kinds:
        // 0 the branch's block, 1 and 2 the sides, 3 `u`, 4 the nested block (after its side).
        let (order, kinds) = if nw != NONE && ntrue {
            ([e, ax, nw, ay, u], [0u8, 1, 4, 2, 3])
        } else if nw != NONE {
            ([e, ax, ay, nw, u], [0u8, 1, 2, 4, 3])
        } else if one {
            ([NONE, NONE, NONE, u, NONE], [0u8, 1, 2, 3, 3])
        } else {
            ([e, ax, ay, u, NONE], [0u8, 1, 2, 3, 3])
        };
        for k in 0..5usize {
            let blk = unsafe order[k];
            if blk == NONE {
                continue;
            }
            let bk = b.blocks[blk as usize];
            for i in bk.start..bk.start + bk.len - 1 {
                let t = b.insts[i as usize];
                if t.op == O_ASSUME {
                    continue;
                }
                let f = op_form(t.op);
                if !(f == F_IMM || f == F_UN || f == F_BIN || f == F_CMP || f == F_TRI || f == F_PTRADD || f == F_LOAD || f == F_STORE) {
                    let _ = self.no("an instruction it does not widen", t.op);
                    return NONE;
                }
                let kind = unsafe kinds[k];
                let side = kind == 1 || kind == 2 || kind == 4;
                let store = t.op == O_STORE && (t.aux & MEM_VOLATILE) == 0;
                if side && store && self.split_addr(b, t.a) != VNONE {
                    let _ = self.no("a conditional side stores through a select of two pointers", t.op);
                    return NONE;
                }
                if side && !store && !(t.op == O_LOAD && (t.aux & MEM_VOLATILE) == 0 && (self.every_iteration(
                    b,
                    e,
                    u,
                    t,
                ) || self.side_counted(b, h, p, t)) || t.op != O_LOAD && (cf_pure(b, t) || (t.op == O_ADDO || t.op == O_SUBO) && !self.flag_used(
                    b,
                    blk,
                    i,
                ))) {
                    let _ = self.no("a conditional side does what it may not do in every iteration", t.op);
                    return NONE;
                }
            }
        }
        // The tests of the header alone that `vplan` makes on the copy (`counted_by`), before the copy.
        if !self.header_counts(b, h) {
            return NONE;
        }
        self.lin_open(b, h, e, u, ein);
        let ub = b.blocks[u as usize];
        // Each side's last access a store of one address (TSVC s124): the second stores the select of the
        // two values, the first nothing (`last_store`).
        let (sx, sy) = if ax != NONE && ay != NONE && nw == NONE {
            (last_store(b, ax), last_store(b, ay))
        } else {
            (NONE, NONE)
        };
        let twin = sx != NONE && sy != NONE && same_address(b, b.insts[sx as usize].a, b.insts[sy as usize].a) && b.insts[sx as usize].c == b.insts[sy as usize].c && b.type_of(
            b.insts[sx as usize].b,
        ) == b.type_of(b.insts[sy as usize].b) && ((b.insts[sx as usize].aux | b.insts[sy as usize].aux) & MEM_VOLATILE) == 0;
        let start = b.insts.len() as u32;
        for k in 0..5usize {
            let blk = unsafe order[k];
            if blk == NONE {
                continue;
            }
            let kind = unsafe kinds[k];
            if kind == 3 && !one {
                // `u`'s parameters: the sides' values, a select where they differ.
                let c = self.um(b, h, te.a);
                for q in 0..ub.param_len as u32 {
                    let x = self.um(b, h, b.edge_arg(ex, q));
                    let y = self.um(b, h, b.edge_arg(ey, q));
                    let mut v = x;
                    if x != y {
                        let ty = b.params[(ub.param_start + q) as usize];
                        let l = b.locs[(ub.start + ub.len - 1) as usize];
                        v = self.cond_step(b, h, start, c, x, y, ty, l);
                        if v == VNONE {
                            v = self.vi(b, Inst { op: O_SELECT, ty: ty, aux: 0, a: c, b: x, c: y }, l);
                            self.lorig.push(NONE);
                        }
                    }
                    self.pmap[(ub.param_start + q) as usize] = v;
                }
            }
            let bk = b.blocks[blk as usize];
            for i in bk.start..bk.start + bk.len - 1 {
                let t0 = b.insts[i as usize];
                if t0.op == O_ASSUME && (kind == 1 || kind == 2 || kind == 4) {
                    continue;
                }
                // A select of two pointers from before the loop that only addresses of loads read: each
                // load from both pointers, a select of the two (`split_all`).
                let sp = if t0.op == O_LOAD && (t0.a & (VPARAM | VFLAG)) == 0 && b.insts[t0.a as usize].op == O_PTRADD {
                    self.split_base(b, b.insts[t0.a as usize].a)
                } else {
                    VNONE
                };
                let skip = if t0.op == O_SELECT {
                    self.split_base(b, i)
                } else if t0.op == O_PTRADD {
                    self.split_base(b, t0.a)
                } else {
                    VNONE
                };
                if skip != VNONE && self.split_all(b, h, p, skip, false) {
                    continue;
                }
                if sp != VNONE && self.split_all(b, h, p, sp, false) {
                    let st = b.insts[sp as usize];
                    let c = self.um(b, h, st.a);
                    let mut lv2: [Value; 2] = [VNONE, VNONE];
                    for z in 0usize..2 {
                        let mut ad = b.insts[t0.a as usize];
                        ad.a = ast::pick(z == 0, st.b, st.c);
                        ad.b = self.um(b, h, ad.b);
                        let pa = b.push_at(ad, i);
                        self.lorig.push(NONE);
                        let mut ld = t0;
                        ld.a = pa;
                        lv2[z] = b.push_at(ld, i);
                        self.lorig.push(self.base_access(b, ad.a, i));
                    }
                    let v = b.push_at(Inst { op: O_SELECT, ty: t0.ty, aux: 0, a: c, b: lv2[0], c: lv2[1] }, i);
                    self.imap[i as usize] = v;
                    self.lorig.push(NONE);
                    if !self.side_counted(b, h, p, t0) {
                        // Each side's lanes alone: the loop keeps its branch for the rest.
                        for z in 0usize..2 {
                            self.lcl.push(unsafe lv2[z]);
                            self.lclc.push(c);
                            self.lclw.push(z == 0);
                        }
                        self.lkeep = true;
                    }
                    continue;
                }
                if twin && i == sx {
                    continue;
                }
                let ss = if t0.op == O_STORE {
                    self.split_addr(b, t0.a)
                } else {
                    VNONE
                };
                if ss != VNONE && self.split_all(b, h, p, ss, false) {
                    // Each pointer's element, the lanes the select picks it in.
                    let st = b.insts[ss as usize];
                    let c = self.um(b, h, st.a);
                    for z in 0usize..2 {
                        let mut ad = b.insts[t0.a as usize];
                        ad.a = ast::pick(z == 0, st.b, st.c);
                        ad.b = self.um(b, h, ad.b);
                        let pa = b.push_at(ad, i);
                        self.lorig.push(NONE);
                        let mut sv = t0;
                        sv.a = pa;
                        sv.b = self.um(b, h, t0.b);
                        let v = b.push_at(sv, i);
                        self.imap[i as usize] = v;
                        self.lorig.push(self.base_access(b, ad.a, i));
                        self.lcs.push(v);
                        self.lcc.push(c);
                        self.lcw.push(z == 0);
                        self.lcc2.push(VNONE);
                        self.lcw2.push(false);
                    }
                    continue;
                }
                if twin && i == sy {
                    let ty = b.type_of(t0.b);
                    let c = self.um(b, h, te.a);
                    let x = self.um(b, h, b.insts[sx as usize].b);
                    let y = self.um(b, h, t0.b);
                    let sel = b.push_at(Inst { op: O_SELECT, ty: ty, aux: 0, a: c, b: x, c: y }, i);
                    self.lorig.push(NONE);
                    let mut t = self.unrolled(b, t0, h);
                    t.b = sel;
                    self.imap[i as usize] = b.push_at(t, i);
                    self.lorig.push(i);
                    continue;
                }
                let t = self.unrolled(b, t0, h);
                let v = b.push_at(t, i);
                self.imap[i as usize] = v;
                self.lorig.push(i);
                if (kind == 1 || kind == 2 || kind == 4) && t.op == O_STORE {
                    self.lcs.push(v);
                    self.lcc.push(self.um(b, h, te.a));
                    self.lcw.push(kind == 1 || kind == 4 && ntrue);
                    self.lcc2.push(ast::pick(kind == 4, self.um(b, h, nc), VNONE));
                    self.lcw2.push(npol);
                }
            }
        }
        return self.lin_jump_back(b, h, u, start, e, ein);
    }

    // `linearize` of a body whose branch (`te`, ending block `e`, which the header enters by `ein`) leaves
    // the loop on one side and enters latch `u` on the other (through a block or not): one block of `e`'s
    // instructions, the other side's and `u`'s (each one that may run in every iteration), then the
    // branch, out as before or back to the header with `u`'s arguments.
    fn linearize_exit(self: &mut Self, b: &mut Body, h: u32, u: u32, ein: u32, e: u32, te: Inst) u32 {
        let out_b = !self.inl[b.edge_target(te.b) as usize];
        if out_b == !self.inl[b.edge_target(te.c) as usize] {
            let _ = self.no("its body has more than one branch, or exits early", 0);
            return NONE;
        }
        let (es, xs) = if out_b {
            (te.b, te.c)
        } else {
            (te.c, te.b)
        };
        let (ex, ax) = self.lin_side(b, xs, e, u);
        if ex == NONE || self.lblocks.len() != 3 + (ax != NONE) as usize {
            let _ = self.no("its body has more than one branch, or exits early", 0);
            return NONE;
        }
        let order: [u32; 3] = [e, ax, u];
        for k in 0..3usize {
            let blk = unsafe order[k];
            if blk == NONE {
                continue;
            }
            let bk = b.blocks[blk as usize];
            for i in bk.start..bk.start + bk.len - 1 {
                let t = b.insts[i as usize];
                if t.op == O_ASSUME {
                    continue;
                }
                let f = op_form(t.op);
                let st = k != 0 && f == F_STORE && (t.aux & MEM_VOLATILE) == 0;
                if !(f == F_IMM || f == F_UN || f == F_BIN || f == F_CMP || f == F_TRI || f == F_PTRADD || f == F_LOAD || st) {
                    let _ = self.no("an instruction it does not widen", t.op);
                    return NONE;
                }
                if t.op == O_LOAD && (t.aux & MEM_VOLATILE) != 0 {
                    let _ = self.no("a conditional side does what it may not do in every iteration", t.op);
                    return NONE;
                }
                // Past the exit test: what the scalar loop may do only in an iteration that stays.
                if k != 0 && !(t.op == O_LOAD && self.every_iteration(b, e, e, t) || t.op != O_LOAD && !st && cf_pure(
                    b,
                    t,
                )) {
                    self.lkeep = true;
                }
            }
        }
        if !self.header_counts(b, h) {
            return NONE;
        }
        self.lin_open(b, h, e, u, ein);
        self.lsplit = b.blocks[e as usize].len - 1;
        let ub = b.blocks[u as usize];
        let start = b.insts.len() as u32;
        for k in 0..3usize {
            let blk = unsafe order[k];
            if blk == NONE {
                continue;
            }
            if k == 2 {
                for q in 0..ub.param_len as u32 {
                    self.pmap[(ub.param_start + q) as usize] = self.um(b, h, b.edge_arg(ex, q));
                }
            }
            let bk = b.blocks[blk as usize];
            for i in bk.start..bk.start + bk.len - 1 {
                let t = self.unrolled(b, b.insts[i as usize], h);
                let v = b.push_at(t, i);
                self.imap[i as usize] = v;
                self.lorig.push(i);
            }
        }
        // The exit edge's arguments, then the back edge's.
        self.args.truncate(0);
        for q in 0..b.edge_nargs(es) {
            self.args.push(self.um(b, h, b.edge_arg(es, q)));
        }
        let leave = b.edge(b.edge_target(es), &self.args);
        self.args.truncate(0);
        let tu = term(b, u).a;
        for q in 0..b.edge_nargs(tu) {
            self.args.push(self.um(b, h, b.edge_arg(tu, q)));
        }
        let back = b.edge(h, &self.args);
        let c = self.um(b, h, te.a);
        let l = b.locs[(ub.start + ub.len - 1) as usize];
        let _ = if out_b {
            self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: c, b: leave, c: back }, l)
        } else {
            self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: c, b: back, c: leave }, l)
        };
        self.lorig.push(NONE);
        return self.lin_close(b, h, start, ub.flags, e, ein);
    }

    // Whether value `v` in the linearized block (from `start`) is a boolean mask op (`VK_MASK` candidate).
    const fn dag_is_mask(b: &Body, start: u32, v: Value) bool {
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 || v < start {
            return false;
        }
        let op = b.insts[v as usize].op;
        return op == O_ICMP || op == O_FCMP || op == O_AND || op == O_OR || op == O_XOR;
    }

    // Emit `if c { x } else { y }` of type `ty` at `l` in the linearized block (from `start`), folding
    // boolean `T_I8` mask selects into `O_AND`/`O_OR`/`O_XOR` so short-circuit `&&`/`||` stay `VK_MASK`.
    fn dag_phi_select(self: &mut Self, b: &mut Body, start: u32, c: Value, x: Value, y: Value, ty: u8, l: u32) Value {
        if x == y {
            return x;
        }
        if ty == T_I8 && Self::dag_is_mask(b, start, c) {
            let x0 = is_const(b, x) && (raw_const(b, x) & 0xFF) == 0;
            let x1 = is_const(b, x) && (raw_const(b, x) & 0xFF) == 1;
            let y0 = is_const(b, y) && (raw_const(b, y) & 0xFF) == 0;
            let y1 = is_const(b, y) && (raw_const(b, y) & 0xFF) == 1;
            if x1 && y0 {
                return c;
            }
            if x0 && y1 {
                let one = self.vconst(b, T_I8, 1u64, l);
                self.lorig.push(NONE);
                let nc = self.vi(b, Inst { op: O_XOR, ty: T_I8, aux: 0, a: c, b: one, c: 0 }, l);
                self.lorig.push(NONE);
                return nc;
            }
            let xm = Self::dag_is_mask(b, start, x);
            let ym = Self::dag_is_mask(b, start, y);
            if y0 && xm {
                let r = self.vi(b, Inst { op: O_AND, ty: T_I8, aux: 0, a: c, b: x, c: 0 }, l);
                self.lorig.push(NONE);
                return r;
            }
            if x1 && ym {
                let r = self.vi(b, Inst { op: O_OR, ty: T_I8, aux: 0, a: c, b: y, c: 0 }, l);
                self.lorig.push(NONE);
                return r;
            }
            if x0 && ym {
                let one = self.vconst(b, T_I8, 1u64, l);
                self.lorig.push(NONE);
                let nc = self.vi(b, Inst { op: O_XOR, ty: T_I8, aux: 0, a: c, b: one, c: 0 }, l);
                self.lorig.push(NONE);
                let r = self.vi(b, Inst { op: O_AND, ty: T_I8, aux: 0, a: nc, b: y, c: 0 }, l);
                self.lorig.push(NONE);
                return r;
            }
            if y1 && xm {
                let one = self.vconst(b, T_I8, 1u64, l);
                self.lorig.push(NONE);
                let nc = self.vi(b, Inst { op: O_XOR, ty: T_I8, aux: 0, a: c, b: one, c: 0 }, l);
                self.lorig.push(NONE);
                let r = self.vi(b, Inst { op: O_OR, ty: T_I8, aux: 0, a: nc, b: x, c: 0 }, l);
                self.lorig.push(NONE);
                return r;
            }
            if xm && ym {
                let one = self.vconst(b, T_I8, 1u64, l);
                self.lorig.push(NONE);
                let nc = self.vi(b, Inst { op: O_XOR, ty: T_I8, aux: 0, a: c, b: one, c: 0 }, l);
                self.lorig.push(NONE);
                let a1 = self.vi(b, Inst { op: O_AND, ty: T_I8, aux: 0, a: c, b: x, c: 0 }, l);
                self.lorig.push(NONE);
                let a2 = self.vi(b, Inst { op: O_AND, ty: T_I8, aux: 0, a: nc, b: y, c: 0 }, l);
                self.lorig.push(NONE);
                let r = self.vi(b, Inst { op: O_OR, ty: T_I8, aux: 0, a: a1, b: a2, c: 0 }, l);
                self.lorig.push(NONE);
                return r;
            }
        }
        let v = self.vi(b, Inst { op: O_SELECT, ty: ty, aux: 0, a: c, b: x, c: y }, l);
        self.lorig.push(NONE);
        return v;
    }

    // General Karrenberg & Hack hierarchical predication for acyclic multi-branch / nested if-else /
    // switch / multi-exit DAGs inside counted loop `h` (preheader `p`, entry `e`, latch `u`, up to
    // `DAG_MAX` body blocks). Computes per-block execution masks in Kahn topological order, marks
    // cut-vertex blocks unconditional, converts SSA block parameters to `O_SELECT` chains (folding
    // short-circuit bool selects to `O_AND`/`O_OR`), coalesces full-coverage same-address stores at `u`,
    // and splits early-exit DAGs into a check-first prefix (before `lsplit`) + scalar-replay fallback
    // (`lkeep = true`).
    fn linearize_dag(self: &mut Self, b: &mut Body, h: u32, p: u32, u: u32, ein: u32, e: u32) u32 {
        let nb = self.lblocks.len() - 1;
        if nb < 2 || nb > DAG_MAX || e == u || e == h || b.edge_nargs(ein) != 0 {
            return NONE;
        }
        // Collect body blocks `blks[0..nb]` (all loop blocks except header `h`).
        let mut blks: [u32; DAG_MAX] = [NONE; DAG_MAX];
        let mut e_idx: usize = DAG_MAX;
        let mut u_idx: usize = DAG_MAX;
        let mut bi: usize = 0;
        for k in 0..self.lblocks.len() {
            let blk = self.lblocks[k];
            if blk == h {
                continue;
            }
            if bi >= DAG_MAX {
                return NONE;
            }
            blks[bi] = blk;
            if blk == e {
                e_idx = bi;
            }
            if blk == u {
                u_idx = bi;
            }
            bi += 1;
        }
        if bi != nb || e_idx >= nb || u_idx >= nb {
            return NONE;
        }
        // Check latch `u` terminator: either `O_JMP -> h` or `O_BR` (one edge to `h`, one outside).
        let tu = term(b, u);
        let u_ex = tu.op == O_BR;
        let mut u_back = NONE;
        let mut u_xedge = NONE;
        let mut u_xpol = false;
        if tu.op == O_JMP && b.edge_target(tu.a) == h {
            u_back = tu.a;
        } else if tu.op == O_BR && (tu.a & (VPARAM | VFLAG)) == 0 && tu.a != VNONE {
            let tb = b.edge_target(tu.b);
            let tc = b.edge_target(tu.c);
            if tb == h && !self.inl[tc as usize] {
                u_back = tu.b;
                u_xedge = tu.c;
                u_xpol = false;
            } else if tc == h && !self.inl[tb as usize] {
                u_back = tu.c;
                u_xedge = tu.b;
                u_xpol = true;
            } else {
                return NONE;
            }
        } else {
            return NONE;
        }
        // Build adjacency & in-degree over `blks[0..nb]`, validating terminators and edge counts.
        let mut indeg: [u32; DAG_MAX] = [0; DAG_MAX];
        let mut succ_bits: [u32; DAG_MAX] = [0; DAG_MAX];
        let mut direct_exit: [bool; DAG_MAX] = [false; DAG_MAX];
        let mut first_exit_tgt = NONE;
        let mut total_edges: usize = 0;
        if u_ex {
            direct_exit[u_idx] = true;
            first_exit_tgt = b.edge_target(u_xedge);
            total_edges += 1;
        }
        for k in 0..nb {
            if k == u_idx {
                continue;
            }
            let tk = term(b, blks[k]);
            let mut n_out: usize = 0;
            let mut outs: [u32; SWITCH_SIDES] = [NONE; SWITCH_SIDES];
            if tk.op == O_JMP {
                outs[0] = tk.a;
                n_out = 1;
            } else if tk.op == O_BR {
                if tk.a == VNONE || (tk.a & VFLAG) != 0 {
                    return NONE;
                }
                outs[0] = tk.b;
                outs[1] = tk.c;
                n_out = 2;
            } else if tk.op == O_SWITCH {
                let ns = tk.aux as usize + 1;
                if ns > SWITCH_SIDES || tk.a == VNONE || (tk.a & VFLAG) != 0 {
                    return NONE;
                }
                let st = b.type_of(tk.a);
                if !is_int(st) || st == T_I128 {
                    return NONE;
                }
                for j in 0..ns {
                    outs[j] = b.switch_edge(tk, j as u32);
                }
                n_out = ns;
            } else {
                return NONE;
            }
            total_edges += n_out;
            if total_edges > DAG_EDGES {
                return NONE;
            }
            for j in 0..n_out {
                let tgt = b.edge_target(outs[j]);
                if tgt == h {
                    return NONE;
                }
                if !self.inl[tgt as usize] {
                    direct_exit[k] = true;
                    if first_exit_tgt == NONE {
                        first_exit_tgt = tgt;
                    }
                    continue;
                }
                let mut di: usize = DAG_MAX;
                for m in 0..nb {
                    if blks[m] == tgt {
                        di = m;
                    }
                }
                if di >= nb || di == k || di == e_idx {
                    return NONE;
                }
                if (succ_bits[k] & 1u32 << di as u32) == 0 {
                    succ_bits[k] |= 1u32 << di as u32;
                    indeg[di] += 1;
                }
            }
        }
        if indeg[e_idx] != 0 {
            return NONE;
        }
        // Kahn topological sort over `0..nb`.
        let mut topo: [usize; DAG_MAX] = [0; DAG_MAX];
        let mut placed: [bool; DAG_MAX] = [false; DAG_MAX];
        let mut rem = indeg;
        let mut tlen: usize = 0;
        for _ in 0..DAG_MAX {
            if tlen == nb {
                break;
            }
            let mut pick: usize = DAG_MAX;
            for k in 0..nb {
                if !placed[k] && rem[k] == 0 {
                    pick = k;
                    break;
                }
            }
            if pick >= nb {
                return NONE;
            }
            placed[pick] = true;
            topo[tlen] = pick;
            tlen += 1;
            for d in 0..nb {
                if (succ_bits[pick] & 1u32 << d as u32) != 0 {
                    rem[d] -= 1;
                }
            }
        }
        if tlen != nb || topo[0] != e_idx || topo[nb - 1] != u_idx {
            return NONE;
        }
        // Propagate `can_exit` backwards in topological order: Prefix = blocks that can reach an early exit.
        let mut can_exit: [bool; DAG_MAX] = direct_exit;
        let mut ri = nb;
        while ri > 0 {
            ri -= 1;
            let k = topo[ri];
            if !can_exit[k] {
                for d in 0..nb {
                    if (succ_bits[k] & 1u32 << d as u32) != 0 && can_exit[d] {
                        can_exit[k] = true;
                    }
                }
            }
        }
        let has_exit = can_exit[e_idx];
        // Cut-vertex test: block `k` is unconditional (executes on every non-exiting path from `e` to `u`)
        // iff `u` is unreachable from `e` via in-body edges when `k` is skipped.
        let mut uncond: [bool; DAG_MAX] = [false; DAG_MAX];
        for k in 0..nb {
            if k == e_idx || k == u_idx {
                uncond[k] = true;
                continue;
            }
            let mut reach: u32 = 1u32 << e_idx as u32;
            for ti in 0..nb {
                let s = topo[ti];
                if s != k && (reach & 1u32 << s as u32) != 0 {
                    reach |= succ_bits[s] & ~(1u32 << k as u32);
                }
            }
            uncond[k] = (reach & 1u32 << u_idx as u32) == 0;
        }
        // Validate every instruction before modifying `b`.
        let ev_u = ast::pick(has_exit, e, u);
        for k in 0..nb {
            let blk = blks[k];
            let bk = b.blocks[blk as usize];
            let is_side = !uncond[k];
            for i in bk.start..bk.start + bk.len - 1 {
                let t = b.insts[i as usize];
                if t.op == O_ASSUME {
                    continue;
                }
                let f = op_form(t.op);
                if !(f == F_IMM || f == F_UN || f == F_BIN || f == F_CMP || f == F_TRI || f == F_PTRADD || f == F_LOAD || f == F_STORE) {
                    return NONE;
                }
                if (t.op == O_LOAD || t.op == O_STORE) && (t.aux & MEM_VOLATILE) != 0 {
                    return NONE;
                }
                if can_exit[k] && t.op == O_STORE {
                    return NONE;
                }
                if is_side {
                    if t.op == O_STORE {
                        if self.split_addr(b, t.a) != VNONE {
                            return NONE;
                        }
                    } else if t.op == O_LOAD {
                        if !(self.every_iteration(b, e, ev_u, t) || self.side_counted(b, h, p, t)) {
                            return NONE;
                        }
                    } else if !(cf_pure(b, t) || (t.op == O_ADDO || t.op == O_SUBO) && !self.flag_used(b, blk, i)) {
                        return NONE;
                    }
                }
            }
        }
        if !self.header_counts(b, h) {
            return NONE;
        }
        // Check full-coverage store coalescing at `u` when there are no early exits: every incoming edge
        // to `u` comes from a distinct conditional predecessor ending in `O_JMP -> u` whose `last_store`
        // writes the same address and type.
        let mut coal_st: [u32; DAG_MAX] = [NONE; DAG_MAX];
        let mut coal_ok = !has_exit;
        let mut coal_ref = NONE;
        let mut coal_n: usize = 0;
        if coal_ok {
            for k in 0..nb {
                if k == u_idx || (succ_bits[k] & 1u32 << u_idx as u32) == 0 {
                    continue;
                }
                let tk = term(b, blks[k]);
                let st = last_store(b, blks[k]);
                if uncond[k] || tk.op != O_JMP || st == NONE || (b.insts[st as usize].aux & MEM_VOLATILE) != 0 {
                    coal_ok = false;
                    break;
                }
                if coal_ref == NONE {
                    coal_ref = st;
                } else {
                    let s0 = b.insts[coal_ref as usize];
                    let s1 = b.insts[st as usize];
                    if !same_address(b, s0.a, s1.a) || s0.c != s1.c || b.type_of(s0.b) != b.type_of(s1.b) {
                        coal_ok = false;
                        break;
                    }
                }
                coal_st[k] = st;
                coal_n += 1;
            }
            if coal_n < 2 {
                coal_ok = false;
            }
        }
        // Emission order: Prefix (`can_exit`) in topo order, then Suffix (`!can_exit`) in topo order.
        let mut emit_ord: [usize; DAG_MAX] = [0; DAG_MAX];
        let mut n_pre: usize = 0;
        if has_exit {
            for ti in 0..nb {
                if can_exit[topo[ti]] {
                    emit_ord[n_pre] = topo[ti];
                    n_pre += 1;
                }
            }
        }
        let mut n_ord = n_pre;
        for ti in 0..nb {
            if !has_exit || !can_exit[topo[ti]] {
                emit_ord[n_ord] = topo[ti];
                n_ord += 1;
            }
        }
        self.lin_open(b, h, e, u, ein);
        let start = b.insts.len() as u32;
        let mut bmask: [Value; DAG_MAX] = [VNONE; DAG_MAX];
        // Recorded outgoing edges: `ed_src`, `ed_dst` (body index, or `DAG_MAX` for early exit),
        // `ed_edge` (LIR edge pool index), `ed_mask` (mask value, or `VNONE` when unconditional).
        let mut ed_src: [usize; DAG_EDGES] = [0; DAG_EDGES];
        let mut ed_dst: [usize; DAG_EDGES] = [DAG_MAX; DAG_EDGES];
        let mut ed_edge: [u32; DAG_EDGES] = [NONE; DAG_EDGES];
        let mut ed_mask: [Value; DAG_EDGES] = [VNONE; DAG_EDGES];
        let mut n_ed: usize = 0;
        let mut exit_mask = VNONE;
        for oi in 0..n_ord {
            // Right after emitting all Prefix blocks, combine all early-exit edge masks and set `lsplit`.
            if has_exit && oi == n_pre && n_pre != n_ord {
                let l_ex = b.locs[(b.blocks[e as usize].start + b.blocks[e as usize].len - 1) as usize];
                for ej in 0..n_ed {
                    if ed_dst[ej] == DAG_MAX {
                        let em = ed_mask[ej];
                        if exit_mask == VNONE {
                            exit_mask = em;
                        } else if em != VNONE {
                            exit_mask = self.vi(b, Inst { op: O_OR, ty: T_I8, aux: 0, a: exit_mask, b: em, c: 0 }, l_ex);
                            self.lorig.push(NONE);
                        }
                    }
                }
                self.lsplit = b.insts.len() as u32 - start;
                self.lkeep = true;
            }
            let k = emit_ord[oi];
            let blk = blks[k];
            let bk = b.blocks[blk as usize];
            let l_blk = b.locs[(bk.start + bk.len - 1) as usize];
            // Compute block mask `bmask[k]` and convert block parameters `q` into `O_SELECT` chains.
            if k != e_idx {
                let mut inc: [usize; DAG_EDGES] = [0; DAG_EDGES];
                let mut n_inc: usize = 0;
                for ej in 0..n_ed {
                    if ed_dst[ej] == k {
                        inc[n_inc] = ej;
                        n_inc += 1;
                    }
                }
                if uncond[k] {
                    bmask[k] = VNONE;
                } else {
                    let mut bm = VNONE;
                    for j in 0..n_inc {
                        let em = ed_mask[inc[j]];
                        if em == VNONE {
                            bm = VNONE;
                            break;
                        }
                        if bm == VNONE {
                            bm = em;
                        } else {
                            bm = self.vi(b, Inst { op: O_OR, ty: T_I8, aux: 0, a: bm, b: em, c: 0 }, l_blk);
                            self.lorig.push(NONE);
                        }
                    }
                    bmask[k] = bm;
                }
                for q in 0..bk.param_len as u32 {
                    let ty = b.params[(bk.param_start + q) as usize];
                    let mut acc = self.um(b, h, b.edge_arg(ed_edge[inc[n_inc - 1]], q));
                    let mut j = n_inc - 1;
                    while j > 0 {
                        j -= 1;
                        let vj = self.um(b, h, b.edge_arg(ed_edge[inc[j]], q));
                        let mj = ed_mask[inc[j]];
                        if vj != acc && mj != VNONE {
                            let mut v = VNONE;
                            if n_inc == 2 && k == u_idx {
                                v = self.cond_step(b, h, start, mj, vj, acc, ty, l_blk);
                            }
                            if v == VNONE {
                                v = self.dag_phi_select(b, start, mj, vj, acc, ty, l_blk);
                            }
                            acc = v;
                        }
                    }
                    self.pmap[(bk.param_start + q) as usize] = acc;
                }
                // Coalesced unconditional store at `u`.
                if k == u_idx && coal_ok {
                    let ref_t = b.insts[coal_ref as usize];
                    let vty = b.type_of(ref_t.b);
                    let mut sv = self.um(b, h, b.insts[coal_st[ed_src[inc[n_inc - 1]]] as usize].b);
                    let mut j = n_inc - 1;
                    while j > 0 {
                        j -= 1;
                        let vj = self.um(b, h, b.insts[coal_st[ed_src[inc[j]]] as usize].b);
                        let mj = ed_mask[inc[j]];
                        if vj != sv && mj != VNONE {
                            sv = self.dag_phi_select(b, start, mj, vj, sv, vty, l_blk);
                        }
                    }
                    let mut st_inst = self.unrolled(b, ref_t, h);
                    st_inst.b = sv;
                    let _ = b.push_at(st_inst, coal_ref);
                    self.lorig.push(coal_ref);
                }
            }
            // Emit instructions of block `blk`.
            for i in bk.start..bk.start + bk.len - 1 {
                if coal_ok && coal_st[k] == i {
                    continue;
                }
                let t0 = b.insts[i as usize];
                let t = self.unrolled(b, t0, h);
                let v = b.push_at(t, i);
                self.imap[i as usize] = v;
                self.lorig.push(i);
                if !uncond[k] && t.op == O_STORE {
                    self.lcs.push(v);
                    self.lcc.push(bmask[k]);
                    self.lcw.push(true);
                    self.lcc2.push(VNONE);
                    self.lcw2.push(false);
                }
            }
            // Record outgoing edge masks.
            if k == u_idx {
                if u_ex {
                    let cm = self.um(b, h, tu.a);
                    let em = if u_xpol {
                        cm
                    } else {
                        let one = self.vconst(b, T_I8, 1u64, l_blk);
                        self.lorig.push(NONE);
                        let nc = self.vi(b, Inst { op: O_XOR, ty: T_I8, aux: 0, a: cm, b: one, c: 0 }, l_blk);
                        self.lorig.push(NONE);
                        nc
                    };
                    ed_src[n_ed] = k;
                    ed_dst[n_ed] = DAG_MAX;
                    ed_edge[n_ed] = u_xedge;
                    ed_mask[n_ed] = em;
                    n_ed += 1;
                }
                continue;
            }
            let tk = term(b, blk);
            if tk.op == O_JMP {
                let tgt = b.edge_target(tk.a);
                let mut di: usize = DAG_MAX;
                if self.inl[tgt as usize] {
                    for m in 0..nb {
                        if blks[m] == tgt {
                            di = m;
                        }
                    }
                }
                ed_src[n_ed] = k;
                ed_dst[n_ed] = di;
                ed_edge[n_ed] = tk.a;
                ed_mask[n_ed] = bmask[k];
                n_ed += 1;
            } else if tk.op == O_BR {
                let cm = self.um(b, h, tk.a);
                let et = if bmask[k] == VNONE {
                    cm
                } else {
                    let m = self.vi(b, Inst { op: O_AND, ty: T_I8, aux: 0, a: bmask[k], b: cm, c: 0 }, l_blk);
                    self.lorig.push(NONE);
                    m
                };
                let one = self.vconst(b, T_I8, 1u64, l_blk);
                self.lorig.push(NONE);
                let nc = self.vi(b, Inst { op: O_XOR, ty: T_I8, aux: 0, a: cm, b: one, c: 0 }, l_blk);
                self.lorig.push(NONE);
                let ef = if bmask[k] == VNONE {
                    nc
                } else {
                    let m = self.vi(b, Inst { op: O_AND, ty: T_I8, aux: 0, a: bmask[k], b: nc, c: 0 }, l_blk);
                    self.lorig.push(NONE);
                    m
                };
                let pair_e: [u32; 2] = [tk.b, tk.c];
                let pair_m: [Value; 2] = [et, ef];
                for z in 0..2usize {
                    let tgt = b.edge_target(pair_e[z]);
                    let mut di: usize = DAG_MAX;
                    if self.inl[tgt as usize] {
                        for m in 0..nb {
                            if blks[m] == tgt {
                                di = m;
                            }
                        }
                    }
                    ed_src[n_ed] = k;
                    ed_dst[n_ed] = di;
                    ed_edge[n_ed] = pair_e[z];
                    ed_mask[n_ed] = pair_m[z];
                    n_ed += 1;
                }
            } else if tk.op == O_SWITCH {
                let vm = self.um(b, h, tk.a);
                let vt = b.type_of(tk.a);
                let ns = tk.aux as usize + 1;
                let mut any_c = VNONE;
                for z in 0..ns {
                    let ez = b.switch_edge(tk, z as u32);
                    let mut cz = VNONE;
                    if z + 1 < ns {
                        let kc = self.vi(b, iconst_of(vt, b.words[(tk.b + z as u32) as usize]), l_blk);
                        self.lorig.push(NONE);
                        cz = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_EQ, a: vm, b: kc, c: 0 }, l_blk);
                        self.lorig.push(NONE);
                        if any_c == VNONE {
                            any_c = cz;
                        } else {
                            any_c = self.vi(b, Inst { op: O_OR, ty: T_I8, aux: 0, a: any_c, b: cz, c: 0 }, l_blk);
                            self.lorig.push(NONE);
                        }
                    } else if any_c != VNONE {
                        let one = self.vconst(b, T_I8, 1u64, l_blk);
                        self.lorig.push(NONE);
                        cz = self.vi(b, Inst { op: O_XOR, ty: T_I8, aux: 0, a: any_c, b: one, c: 0 }, l_blk);
                        self.lorig.push(NONE);
                    }
                    let em = if cz == VNONE {
                        bmask[k]
                    } else if bmask[k] == VNONE {
                        cz
                    } else {
                        let m = self.vi(b, Inst { op: O_AND, ty: T_I8, aux: 0, a: bmask[k], b: cz, c: 0 }, l_blk);
                        self.lorig.push(NONE);
                        m
                    };
                    let tgt = b.edge_target(ez);
                    let mut di: usize = DAG_MAX;
                    if self.inl[tgt as usize] {
                        for m in 0..nb {
                            if blks[m] == tgt {
                                di = m;
                            }
                        }
                    }
                    ed_src[n_ed] = k;
                    ed_dst[n_ed] = di;
                    ed_edge[n_ed] = ez;
                    ed_mask[n_ed] = em;
                    n_ed += 1;
                }
            }
        }
        if !has_exit {
            return self.lin_jump_back(b, h, u, start, e, ein);
        }
        // If `u` itself was in Prefix (`n_pre == n_ord`), combine exit masks right before terminator.
        let ub = b.blocks[u as usize];
        let l_u = b.locs[(ub.start + ub.len - 1) as usize];
        if n_pre == n_ord {
            for ej in 0..n_ed {
                if ed_dst[ej] == DAG_MAX {
                    let em = ed_mask[ej];
                    if exit_mask == VNONE {
                        exit_mask = em;
                    } else if em != VNONE {
                        exit_mask = self.vi(b, Inst { op: O_OR, ty: T_I8, aux: 0, a: exit_mask, b: em, c: 0 }, l_u);
                        self.lorig.push(NONE);
                    }
                }
            }
            self.lsplit = b.insts.len() as u32 - start;
            self.lkeep = true;
        }
        if exit_mask == VNONE || first_exit_tgt == NONE {
            self.unlinearize(b);
            return NONE;
        }
        let empty: []Value = [];
        let leave = b.edge(first_exit_tgt, empty);
        self.args.truncate(0);
        for q in 0..b.edge_nargs(u_back) {
            self.args.push(self.um(b, h, b.edge_arg(u_back, q)));
        }
        let back = b.edge(h, &self.args);
        let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: exit_mask, b: leave, c: back }, l_u);
        self.lorig.push(NONE);
        return self.lin_close(b, h, start, ub.flags, e, ein);
    }

    // The start of a block `linearize` makes of loop `h` (first body block `e`, which the header enters by
    // `ein`; latch `u`): what `unlinearize` restores, no stores of a side, the old blocks, the maps of the
    // copy's values.
    fn lin_open(self: &mut Self, b: &Body, h: u32, e: u32, u: u32, ein: u32) {
        // Saved for `unlinearize`.
        self.lsave = [b.insts.len() as u32, b.params.len() as u32, b.pool.len() as u32, b.blocks.len() as u32, e, u];
        self.lcs.truncate(0);
        self.lcc.truncate(0);
        self.lcw.truncate(0);
        self.lcc2.truncate(0);
        self.lcw2.truncate(0);
        self.lcl.truncate(0);
        self.lclc.truncate(0);
        self.lclw.truncate(0);
        self.ledge = ein;
        self.lold.truncate(0);
        for k in 0..self.lblocks.len() {
            self.lold.push(self.lblocks[k]);
        }
        let hb = b.blocks[h as usize];
        self.vmap.truncate(0);
        for q in 0..hb.param_len as u32 {
            self.vmap.push(VPARAM | hb.param_start + q);
        }
        fill(&mut self.imap, b.insts.len(), NONE);
        fill(&mut self.pmap, b.params.len(), NONE);
        self.lorig.truncate(0);
    }

    // The end of `lin_open`'s block, its instructions from `start` (flags `fl`, after block `e`): the header
    // enters it by `ein`, and the loop is the header and it. The block.
    fn lin_close(self: &mut Self, b: &mut Body, h: u32, start: u32, fl: u16, e: u32, ein: u32) u32 {
        let nb = b.blocks.len() as u32;
        self.vblock(b, nb, start, b.params.len() as u32, 0, fl, e);
        b.pool[ein as usize] = nb;
        for k in 0..self.lold.len() {
            self.inl[self.lold[k] as usize] = false;
        }
        self.inl[h as usize] = true;
        self.inl[nb as usize] = true;
        self.lblocks.truncate(0);
        self.lblocks.push(h);
        self.lblocks.push(nb);
        self.latch = nb;
        return nb;
    }

    // `linearize` of a body whose first block `e` (which the header enters by `ein`) ends in switch `te`,
    // each of whose edges enters latch `u` through a block of its own (`lin_side`) whose last access is a
    // store of one place in every block (TSVC s442): one block of `e`'s instructions, each block's but
    // that store, then the stored value and each of `u`'s arguments as a chain of selects on the cases'
    // comparisons in the switch's order (the first that holds picks; none, the default's), one store of
    // the place, then `u`'s instructions. What the blocks do besides runs in every iteration
    // (`linearize`'s sides).
    fn linearize_switch(self: &mut Self, b: &mut Body, h: u32, p: u32, u: u32, ein: u32, e: u32, te: Inst) u32 {
        let n = te.aux as usize + 1;
        if n > SWITCH_SIDES || self.lblocks.len() != 3 + n {
            let _ = self.no("its body has more than one branch, or exits early", 0);
            return NONE;
        }
        // Each case's edge into `u`, block and store; the default's last.
        let mut ex: [u32; SWITCH_SIDES] = [NONE; SWITCH_SIDES];
        let mut ax: [u32; SWITCH_SIDES] = [NONE; SWITCH_SIDES];
        let mut sx: [u32; SWITCH_SIDES] = [NONE; SWITCH_SIDES];
        for k in 0..n {
            let (x, a) = self.lin_side(b, b.switch_edge(te, k as u32), e, u);
            let mut seen = false;
            for j in 0..k {
                seen = seen || unsafe ax[j] == a;
            }
            if x == NONE || a == NONE || seen {
                let _ = self.no("its branch's sides do not meet again at once", 0);
                return NONE;
            }
            let st = last_store(b, a);
            let s0 = ast::pick(k == 0, st, sx[0]);
            if st == NONE || (b.insts[st as usize].aux & MEM_VOLATILE) != 0 || !same_address(
                b,
                b.insts[s0 as usize].a,
                b.insts[st as usize].a,
            ) || b.insts[s0 as usize].c != b.insts[st as usize].c || b.type_of(b.insts[s0 as usize].b) != b.type_of(
                b.insts[st as usize].b,
            ) {
                let _ = self.no("a switch's cases do not store one place", O_SWITCH);
                return NONE;
            }
            unsafe ex[k] = x;
            unsafe ax[k] = a;
            unsafe sx[k] = st;
        }
        // The instructions: forms the vectorizer reads; in a case, what may run in every iteration.
        for k in 0..n + 2 {
            let blk = if k == 0 {
                e
            } else if k == n + 1 {
                u
            } else {
                unsafe ax[k - 1]
            };
            let bk = b.blocks[blk as usize];
            for i in bk.start..bk.start + bk.len - 1 {
                let t = b.insts[i as usize];
                if t.op == O_ASSUME {
                    continue;
                }
                let f = op_form(t.op);
                if !(f == F_IMM || f == F_UN || f == F_BIN || f == F_CMP || f == F_TRI || f == F_PTRADD || f == F_LOAD || f == F_STORE) {
                    let _ = self.no("an instruction it does not widen", t.op);
                    return NONE;
                }
                if k == 0 || k == n + 1 || i == unsafe sx[k - 1] {
                    continue;
                }
                if !(t.op == O_LOAD && (t.aux & MEM_VOLATILE) == 0 && (self.every_iteration(b, e, u, t) || self.side_counted(
                    b,
                    h,
                    p,
                    t,
                )) || t.op != O_LOAD && t.op != O_STORE && cf_pure(b, t)) {
                    let _ = self.no("a conditional side does what it may not do in every iteration", t.op);
                    return NONE;
                }
            }
        }
        if !self.header_counts(b, h) {
            return NONE;
        }
        self.lin_open(b, h, e, u, ein);
        let ub = b.blocks[u as usize];
        let start = b.insts.len() as u32;
        let l = b.locs[(b.blocks[e as usize].start + b.blocks[e as usize].len - 1) as usize];
        for k in 0..n + 1 {
            let blk = if k == 0 {
                e
            } else {
                unsafe ax[k - 1]
            };
            let bk = b.blocks[blk as usize];
            for i in bk.start..bk.start + bk.len - 1 {
                if k != 0 && i == unsafe sx[k - 1] {
                    continue;
                }
                let t = self.unrolled(b, b.insts[i as usize], h);
                self.imap[i as usize] = b.push_at(t, i);
                self.lorig.push(i);
            }
        }
        // Each case's comparison, in order.
        let v = self.um(b, h, te.a);
        let vt = b.type_of(te.a);
        let mut eq: [Value; SWITCH_SIDES] = [VNONE; SWITCH_SIDES];
        for k in 0..n - 1 {
            let c = self.vi(b, iconst_of(vt, b.words[(te.b + k as u32) as usize]), l);
            self.lorig.push(NONE);
            unsafe eq[k] = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_EQ, a: v, b: c, c: 0 }, l);
            self.lorig.push(NONE);
        }
        // The stored value, then `u`'s arguments: the default's, under each case's from the last.
        for q in 0..ub.param_len as u32 + 1 {
            let ty = if q == 0 {
                b.type_of(b.insts[sx[0] as usize].b)
            } else {
                b.params[(ub.param_start + q - 1) as usize]
            };
            let mut x = VNONE;
            for z in 0..n {
                let k = n - 1 - z;
                let y = if q == 0 {
                    self.um(b, h, b.insts[(unsafe sx[k]) as usize].b)
                } else {
                    self.um(b, h, b.edge_arg(unsafe ex[k], q - 1))
                };
                x = if x == VNONE || x == y {
                    y
                } else {
                    let w = self.vi(b, Inst { op: O_SELECT, ty: ty, aux: 0, a: unsafe eq[k], b: y, c: x }, l);
                    self.lorig.push(NONE);
                    w
                };
            }
            if q == 0 {
                let i = sx[0];
                let mut t = self.unrolled(b, b.insts[i as usize], h);
                t.b = x;
                self.imap[i as usize] = b.push_at(t, i);
                self.lorig.push(i);
            } else {
                self.pmap[(ub.param_start + q - 1) as usize] = x;
            }
        }
        for i in ub.start..ub.start + ub.len - 1 {
            let t = self.unrolled(b, b.insts[i as usize], h);
            self.imap[i as usize] = b.push_at(t, i);
            self.lorig.push(i);
        }
        return self.lin_jump_back(b, h, u, start, e, ein);
    }

    fn lin_jump_back(self: &mut Self, b: &mut Body, h: u32, u: u32, start: u32, e: u32, ein: u32) u32 {
        let ub = b.blocks[u as usize];
        self.args.truncate(0);
        let tu = term(b, u).a;
        for q in 0..b.edge_nargs(tu) {
            self.args.push(self.um(b, h, b.edge_arg(tu, q)));
        }
        let back = b.edge(h, &self.args);
        let _ = self.vi(
            b,
            Inst { op: O_JMP, ty: T_NONE, aux: 0, a: back, b: 0, c: 0 },
            b.locs[(ub.start + ub.len - 1) as usize],
        );
        self.lorig.push(NONE);
        return self.lin_close(b, h, start, ub.flags, e, ein);
    }

    // Branch edge `s` out of block `e` toward `u` (`linearize`) into a block `a` of no parameters that ends in
    // a branch on `c` whose one edge enters `u` and whose other enters a block `w` of no parameters that
    // jumps to `u` (no edge passes arguments): `(a, w, c, whether w runs when c holds)`, `a` NONE when not.
    const fn lin_nest(self: &Self, b: &Body, s: u32, e: u32, u: u32) (u32, u32, Value, bool) {
        let a = b.edge_target(s);
        let none = (NONE, NONE, VNONE, false);
        if a == u || a == e || !self.inl[a as usize] || b.blocks[a as usize].param_len != 0 || b.edge_nargs(s) != 0 {
            return none;
        }
        let t = term(b, a);
        if t.op != O_BR {
            return none;
        }
        for z in 0..2u32 {
            let (we, se) = if z == 0 {
                (t.b, t.c)
            } else {
                (t.c, t.b)
            };
            let w = b.edge_target(we);
            if b.edge_target(se) != u || b.edge_nargs(se) != 0 || b.edge_nargs(we) != 0 || w == a || w == e || w == u || !self.inl[w as usize] || b.blocks[w as usize].param_len != 0 {
                continue;
            }
            let tw = term(b, w);
            if tw.op == O_JMP && b.edge_target(tw.a) == u && b.edge_nargs(tw.a) == 0 {
                return (a, w, t.a, z == 0);
            }
        }
        return none;
    }

    // Branch edge `s` out of block `e` toward `u` (`linearize`): the edge into `u` and the block between
    // (NONE: none), or (NONE, NONE) when neither the edge enters `u` nor a block of the loop without
    // parameters that only jumps to `u`.
    const fn lin_side(self: &Self, b: &Body, s: u32, e: u32, u: u32) (u32, u32) {
        let a = b.edge_target(s);
        if a == u {
            return (s, NONE);
        }
        let t = term(b, a);
        if a == e || !self.inl[a as usize] || b.blocks[a as usize].param_len != 0 || b.edge_nargs(s) != 0 || t.op != O_JMP || b.edge_target(
            t.a,
        ) != u {
            return (NONE, NONE);
        }
        return (t.a, a);
    }

    // Whether `idx` (`iconst.i8 1` in body `u`) is read only as an operand of `O_XOR` on `T_I8` (boolean
    // mask inversion `m ^ 1`, lowered to unary `O_NOT` without affecting lane width `vmin`).
    const fn mask_not_const(self: &Self, b: &Body, u: u32, idx: u32) bool {
        let _ = self;
        let ub = b.blocks[u as usize];
        let mut used = false;
        for i in ub.start..ub.start + ub.len {
            let t = b.insts[i as usize];
            let f = op_form(t.op);
            let hit = lv::operand_a(f) && t.a == idx || lv::operand_b(f) && t.b == idx || lv::operand_c(f) && t.c == idx;
            if hit {
                if t.op != O_XOR || t.ty != T_I8 || i == ub.start + ub.len - 1 {
                    return false;
                }
                used = true;
            }
            if f == F_CALL || f == F_CALLIND {
                for q in 0..t.aux as u32 {
                    if b.pool[(t.c + q) as usize] == idx {
                        return false;
                    }
                }
            } else if f == F_VOP || f == F_ASM {
                for q in 0..t.b {
                    if b.pool[(t.a + q) as usize] == idx {
                        return false;
                    }
                }
            } else if f == F_JMP || f == F_BR || f == F_SWITCH {
                let mut edges: [u32; 2] = [NONE, NONE];
                let ne = if f == F_JMP {
                    edges[0] = t.a;
                    1usize
                } else if f == F_BR {
                    edges[0] = t.b;
                    edges[1] = t.c;
                    2usize
                } else {
                    0usize
                };
                for z in 0..ne {
                    let e = edges[z];
                    for q in 0..b.edge_nargs(e) {
                        if b.edge_arg(e, q) == idx {
                            return false;
                        }
                    }
                }
                if f == F_SWITCH {
                    for z in 0..t.aux as u32 + 1 {
                        let e = b.switch_edge(t, z);
                        for q in 0..b.edge_nargs(e) {
                            if b.edge_arg(e, q) == idx {
                                return false;
                            }
                        }
                    }
                }
            }
        }
        return used;
    }

    // Whether the overflow flag (`idx | VFLAG`) of instruction `idx` is read anywhere in block `u`.
    const fn flag_used(self: &Self, b: &Body, u: u32, idx: u32) bool {
        let fv = idx | VFLAG;
        let ub = b.blocks[u as usize];
        for i in ub.start..ub.start + ub.len {
            let t = b.insts[i as usize];
            let f = op_form(t.op);
            if lv::operand_a(f) && t.a == fv || lv::operand_b(f) && t.b == fv || lv::operand_c(f) && t.c == fv {
                return true;
            }
            if f == F_JMP || f == F_BR || f == F_SWITCH {
                for j in 0..edge_count(t) {
                    let e = edge_of(b, t, j);
                    for q in 0..b.edge_nargs(e) {
                        if b.edge_arg(e, q) == fv {
                            return true;
                        }
                    }
                }
            }
        }
        return false;
    }

    // Whether load `t` reads element `q` of a slice at least as long as `n` (`counted_slice`), or an
    // in-bounds element of a fixed-size stack slot, header `h`'s test keeping `0 <= q < n` in the loop:
    // every iteration that runs the body may safely speculate it.
    fn side_counted(self: &mut Self, b: &Body, h: u32, p: u32, t: Inst) bool {
        let th = term(b, h);
        if th.op != O_BR || (th.a & (VPARAM | VFLAG)) != 0 || th.a == VNONE || (t.a & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let c = b.insts[th.a as usize];
        let taken = self.inl[b.edge_target(th.b) as usize];
        if c.op != O_ICMP || taken == self.inl[b.edge_target(th.c) as usize] {
            return false;
        }
        let hb = b.blocks[h as usize];
        let pa = (c.a & VPARAM) != 0 && (c.a & ~VPARAM) >= hb.param_start && (c.a & ~VPARAM) < hb.param_start + hb.param_len as u32;
        let ne = taken && c.aux == C_NE || !taken && c.aux == C_EQ;
        let (q, n, signed) = if ne {
            (ast::pick(pa, c.a, c.b), ast::pick(pa, c.b, c.a), false)
        } else if taken && (c.aux == C_ULT || c.aux == C_SLT) || !taken && (c.aux == C_UGE || c.aux == C_SGE) {
            (c.a, c.b, c.aux == C_SLT || c.aux == C_SGE)
        } else if taken && (c.aux == C_UGT || c.aux == C_SGT) || !taken && (c.aux == C_ULE || c.aux == C_SLE) {
            (c.b, c.a, c.aux == C_SGT || c.aux == C_SLE)
        } else {
            (VNONE, VNONE, false)
        };
        if q == VNONE || (q & VPARAM) == 0 || (q & ~VPARAM) < hb.param_start || (q & ~VPARAM) >= hb.param_start + hb.param_len as u32 || self.defined_in(
            n,
        ) {
            return false;
        }
        let qt = b.params[(q & ~VPARAM) as usize];
        let qbits = type_bits(qt, self.vptr);
        let init = b.edge_arg(term(b, p).a, (q & ~VPARAM) - hb.param_start);
        if signed && top_of(b, init, qbits, 4) > type_max(qbits, true) {
            return false;
        }
        if ne && (!is_const(b, init) || raw_const(b, init) != 0) {
            return false;
        }
        let a = b.insts[t.a as usize];
        if a.op != O_PTRADD {
            return false;
        }
        let idx_ok = a.b == q || (a.b & (VPARAM | VFLAG)) == 0 && a.b != VNONE && (b.insts[a.b as usize].op == O_ZEXT || signed && b.insts[a.b as usize].op == O_SEXT) && b.insts[a.b as usize].a == q;
        if !idx_ok {
            return false;
        }
        // Fixed-size stack slot `O_SLOTADDR` whose size bounds `(n_top - 1) * scale + off + eb`.
        if (a.a & (VPARAM | VFLAG)) == 0 && a.a != VNONE && b.insts[a.a as usize].op == O_SLOTADDR {
            let slot_sz = b.slots[b.insts[a.a as usize].a as usize].size as i64;
            let off = (a.c as i32) as i64 + (t.c as i32) as i64;
            let sc = scale_of(a) as i64;
            let eb = type_bytes(t.ty, self.vptr) as i64;
            let n_top = top_of(b, n, qbits, 4);
            if off >= 0 && sc > 0 && n_top > 0 && n_top <= 0x100000 && (n_top as i64 - 1) * sc + off + eb <= slot_sz {
                return true;
            }
        }
        self.vn = n;
        self.vpre = p;
        if !self.defined_in(a.a) {
            return self.counted_slice(b, t, self.vptr);
        }
        // Through a select of two pointers from before the loop: each (`split_base`).
        let sel = self.split_base(b, a.a);
        if sel == VNONE {
            return false;
        }
        let st = b.insts[sel as usize];
        let mut ax = a;
        ax.a = st.b;
        let mut ay = a;
        ay.a = st.c;
        return self.counted_at(b, ax, t, self.vptr) && self.counted_at(b, ay, t, self.vptr);
    }

    // The `split_base` select of address `a`, `select c, x, y` + i * size, VNONE when none.
    const fn split_addr(self: &Self, b: &Body, a: Value) Value {
        if a == VNONE || (a & (VPARAM | VFLAG)) != 0 || b.insts[a as usize].op != O_PTRADD {
            return VNONE;
        }
        return self.split_base(b, b.insts[a as usize].a);
    }

    // Whether the one block `u` of loop `h` (preheader `p`) stores or loads through a select of two pointers
    // that `linearize` splits (`split_all`; `opt` makes one of a branch whose sides store or load each one's
    // element).
    fn split_store(self: &mut Self, b: &Body, h: u32, p: u32, u: u32) bool {
        if self.lblocks.len() != 2 || u == h {
            return false;
        }
        let ub = b.blocks[u as usize];
        for i in ub.start..ub.start + ub.len {
            let t = b.insts[i as usize];
            if t.op != O_STORE && t.op != O_LOAD {
                continue;
            }
            let v = self.split_addr(b, t.a);
            if v != VNONE && self.split_all(b, h, p, v, false) {
                return true;
            }
        }
        return false;
    }

    // `v` when it is a select of the loop, `select c, x, y`, of two pointers from before the loop, else
    // VNONE: a load through `v + i * size` reads `x + i * size` or `y + i * size`.
    const fn split_base(self: &Self, b: &Body, v: Value) Value {
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 || !self.defined_in(v) {
            return VNONE;
        }
        let s = b.insts[v as usize];
        return ast::pick(s.op == O_SELECT && s.ty == T_PTR && !self.defined_in(s.b) && !self.defined_in(s.c), v, VNONE);
    }

    // Whether the loop `h` (preheader `p`) reads `split_base` select `v` (`addr`: an address of it, `v + i *
    // size`) only in addresses of loads (in loads) and of stores (of other values): `linearize` copies
    // neither the select nor its addresses, but loads from both pointers (each side's alone where it may
    // not read the other's element, `side_counted`: `lcl`), and stores to each the lanes the select picks
    // it in.
    fn split_all(self: &mut Self, b: &Body, h: u32, p: u32, v: Value, addr: bool) bool {
        for k in 0..self.lblocks.len() {
            let bk = b.blocks[self.lblocks[k] as usize];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                self.outside_uses(b, t);
                if !self.uses.contains(&v) {
                    continue;
                }
                let ok = if addr {
                    t.op == O_LOAD && t.a == v && (t.aux & MEM_VOLATILE) == 0 || t.op == O_STORE && t.a == v && t.b != v && (t.aux & MEM_VOLATILE) == 0
                } else {
                    t.op == O_PTRADD && t.a == v && t.b != v && self.split_all(b, h, p, i, true)
                };
                if !ok {
                    return false;
                }
            }
        }
        return true;
    }

    // Whether the loop (body blocks `e` then `u`) reads or writes in every iteration the element load `t`
    // reads: an access in `e` or `u` through the same address and offset, of the same size.
    const fn every_iteration(self: &Self, b: &Body, e: u32, u: u32, t: Inst) bool {
        let n = type_bytes(t.ty, 8);
        let blks: [u32; 2] = [e, u];
        for blk in blks {
            let bk = b.blocks[blk as usize];
            for i in bk.start..bk.start + bk.len - 1 {
                let s = b.insts[i as usize];
                let sz = if s.op == O_LOAD {
                    type_bytes(s.ty, 8)
                } else if s.op == O_STORE {
                    type_bytes(b.type_of(s.b), 8)
                } else {
                    0u32
                };
                let s_off = (s.c as i32) as i64;
                let t_off = (t.c as i32) as i64;
                if sz != 0 && s_off <= t_off && t_off + n as i64 <= s_off + sz as i64 && same_address(b, s.a, t.a) {
                    return true;
                }
            }
        }
        return false;
    }

    // Keep `linearize`'s block: the old latch `u` traps, so it no longer enters the header.
    fn commit_linear(self: &mut Self, b: &mut Body, u: u32) {
        let ub = b.blocks[u as usize];
        b.insts[(ub.start + ub.len - 1) as usize] = Inst {
            op: O_UNREACHABLE,
            ty: T_NONE,
            aux: 0,
            a: VNONE,
            b: VNONE,
            c: VNONE,
        };
        // A block outside the loop that reads a value of the old body (an early exit's target, which the
        // exit's block dominated) reads its copy in the new block, which now dominates it.
        let nb = self.lsave[3];
        for k in 0..nb {
            if self.lold.contains(&k) {
                continue;
            }
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len {
                let mut t = b.insts[i as usize];
                let f = op_form(t.op);
                if lv::operand_a(f) {
                    t.a = self.lin_map(t.a);
                }
                if lv::operand_b(f) {
                    t.b = self.lin_map(t.b);
                }
                if lv::operand_c(f) {
                    t.c = self.lin_map(t.c);
                }
                b.insts[i as usize] = t;
                if f == F_CALL || f == F_CALLIND {
                    for q in 0..t.aux as u32 {
                        b.pool[(t.c + q) as usize] = self.lin_map(b.pool[(t.c + q) as usize]);
                    }
                } else if f == F_VOP || f == F_ASM {
                    for q in 0..t.b {
                        b.pool[(t.a + q) as usize] = self.lin_map(b.pool[(t.a + q) as usize]);
                    }
                } else if f == F_JMP || f == F_BR || f == F_SWITCH {
                    b.succ_edges(t, &mut self.edges);
                    for x in 0..self.edges.len() {
                        let e = self.edges[x];
                        for q in 0..b.edge_nargs(e) {
                            b.pool[(e + 2 + q) as usize] = self.lin_map(b.edge_arg(e, q));
                        }
                    }
                }
            }
        }
        self.lsave = [0, 0, 0, 0, 0, 0];
    }

    // Value `v` of the old body as `linearize` copied it into the new block (`imap`, `pmap`); any other
    // value as it is.
    const fn lin_map(self: &Self, v: Value) Value {
        if v == VNONE {
            return v;
        }
        if (v & VPARAM) != 0 {
            let x = v & ~VPARAM;
            return if x as usize < self.pmap.len() && self.pmap[x as usize] != NONE {
                self.pmap[x as usize]
            } else {
                v
            };
        }
        let x = v & ~VFLAG;
        if x as usize >= self.imap.len() || self.imap[x as usize] == NONE {
            return v;
        }
        return self.imap[x as usize] | v & VFLAG;
    }

    // Take back `linearize`: the header enters the branch's body again, the new block and its values go.
    fn unlinearize(self: &mut Self, b: &mut Body) {
        let nb = self.lsave[3];
        b.pool[self.ledge as usize] = self.lsave[4];
        self.latch = self.lsave[5];
        b.insts.truncate(self.lsave[0] as usize);
        b.locs.truncate(self.lsave[0] as usize);
        if b.inl.len() != 0 {
            b.inl.truncate(self.lsave[0] as usize);
        }
        b.params.truncate(self.lsave[1] as usize);
        b.pool.truncate(self.lsave[2] as usize);
        b.blocks.truncate(nb as usize);
        if b.counts.len() > nb as usize {
            b.counts.truncate(nb as usize);
        }
        self.owner.truncate(self.lsave[0] as usize);
        self.powner.truncate(self.lsave[1] as usize);
        self.inl.truncate(nb as usize);
        self.proxy.truncate(nb as usize);
        self.lblocks.truncate(0);
        for k in 0..self.lold.len() {
            self.inl[self.lold[k] as usize] = true;
            self.lblocks.push(self.lold[k]);
        }
        self.lorig.truncate(0);
        self.lcs.truncate(0);
        self.lcl.truncate(0);
        self.lkeep = false;
        self.lsplit = NONE;
        self.lsave = [0, 0, 0, 0, 0, 0];
    }

    // An access of the loop's blocks before `linearize` (`lold`) through pointer `x` (its address `x`, or `x`
    // plus an offset or index) inlined from where instruction `o` was (`Body.inl`, so in the scopes `o` is
    // in): its alias class and object an access through `x` from `o` has. NONE when none.
    const fn base_access(self: &Self, b: &Body, x: Value, o: u32) u32 {
        let site = if b.inl.len() == 0 {
            0u32
        } else {
            b.inl[o as usize]
        };
        for k in 0..self.lold.len() {
            let bk = b.blocks[self.lold[k] as usize];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op != O_LOAD && t.op != O_STORE || (t.aux & MEM_VOLATILE) != 0 || b.inl.len() != 0 && b.inl[i as usize] != site {
                    continue;
                }
                if t.a == x || (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && b.insts[t.a as usize].op == O_PTRADD && b.insts[t.a as usize].a == x {
                    return i;
                }
            }
        }
        return NONE;
    }

    // An instruction's original for the alias classes: itself, or for one `linearize` made its source.
    const fn orig(self: &Self, i: u32) u32 {
        let base = self.lsave[0];
        return if base != 0 && i >= base && (i - base) as usize < self.lorig.len() && self.lorig[(i - base) as usize] != NONE {
            self.lorig[(i - base) as usize]
        } else {
            i
        };
    }

    // New parameters of header `h`'s types; the first one's number.
    fn vblock_params(self: &mut Self, b: &mut Body, h: u32) u32 {
        let hb = b.blocks[h as usize];
        let ps = b.params.len() as u32;
        for q in 0..hb.param_len as u32 {
            let pt = b.params[(hb.param_start + q) as usize];
            b.params.push(pt);
        }
        return ps;
    }

    // Instruction `t` at the end of the instructions, location `l`: its value.
    fn vi(self: &mut Self, b: &mut Body, t: Inst, l: u32) Value {
        let v = b.insts.len() as u32;
        b.insts.push(t);
        b.locs.push(l);
        if b.inl.len() != 0 {
            b.inl.push(0);
        }
        return v;
    }

    // The join of `x` (when `c`) and `y`, integers of type `ty`, at location `l` of a linearized copy whose
    // instructions start at `start`: when one is a parameter `a` of header `h` and the other `a op d` (an
    // `add`, `or`, `xor`, or `sub` of `d` from `a`) that no other instruction of the copy reads, the step
    // `a op select(c, d, 0)` (arms swapped when `a` is `x`), a reduction the vectorizer widens (a
    // conditional sum, as `lir::opt`'s `select_step` makes); `a op d` becomes the 0. Else VNONE.
    fn cond_step(self: &mut Self, b: &mut Body, h: u32, start: u32, c: Value, x: Value, y: Value, ty: u8, l: u32) Value {
        if !is_int(ty) || ty == T_I128 || ty == T_PTR {
            return VNONE;
        }
        let hb = b.blocks[h as usize];
        for side in 0..2u32 {
            let (s, a) = if side == 0 {
                (x, y)
            } else {
                (y, x)
            };
            let pi = a & ~VPARAM;
            if (a & VPARAM) == 0 || a == VNONE || pi < hb.param_start || pi >= hb.param_start + hb.param_len as u32 || (s & (VPARAM | VFLAG)) != 0 || s == VNONE {
                continue;
            }
            let o = b.insts[s as usize];
            if o.op != O_ADD && o.op != O_OR && o.op != O_XOR && o.op != O_SUB || o.ty != ty {
                continue;
            }
            let d = if o.a == a {
                o.b
            } else if o.b == a && o.op != O_SUB {
                o.a
            } else {
                VNONE
            };
            if d == VNONE || s < start || self.read_in(b, start, s) {
                continue;
            }
            b.insts[s as usize] = Inst { op: O_ICONST, ty: ty, aux: 0, a: 0, b: 0, c: VNONE };
            self.lorig[(s - start) as usize] = NONE;
            let z = s;
            let sel = if side == 0 {
                Inst { op: O_SELECT, ty: ty, aux: 0, a: c, b: d, c: z }
            } else {
                Inst { op: O_SELECT, ty: ty, aux: 0, a: c, b: z, c: d }
            };
            let sv = self.vi(b, sel, l);
            self.lorig.push(NONE);
            let r = self.vi(b, Inst { op: o.op, ty: ty, aux: 0, a: a, b: sv, c: 0 }, l);
            self.lorig.push(NONE);
            return r;
        }
        return VNONE;
    }

    // Whether an instruction of `b` from `start` on reads value `v`.
    fn read_in(self: &Self, b: &Body, start: u32, v: Value) bool {
        let mut us = Vector::<Value>::new();
        for i in start..b.insts.len() as u32 {
            lv::uses(b, b.insts[i as usize], &mut us);
            for q in 0..us.len() {
                if us[q] == v {
                    return true;
                }
            }
        }
        return false;
    }

    // Loop `h` (preheader `p`, body `u`), `for q in 0..n` over elements of `S` bytes at `base + q * S`, whose
    // body updates each of `k` fields alike: a load at `+ j * e`, the same operations with the same other
    // operands (from outside the loop), a store back, the fields covering the element (`k * e == S`): one
    // loop over `n * k` fields of `e` bytes, the field at 0's update kept, the others' gone (dead constants).
    // The counter runs to `n * k`, made in a block the preheader enters (LLVM's loop rerolling). Whether it
    // did.
    fn reroll(self: &mut Self, b: &mut Body, ptr: u32, h: u32, p: u32, u: u32) bool {
        let hb = b.blocks[h as usize];
        let ub = b.blocks[u as usize];
        let th = term(b, h);
        let tp = term(b, p);
        let tu = term(b, u);
        if u == h || hb.len != 2 || hb.param_len != 1 || th.op != O_BR || th.a != hb.start || tp.op != O_JMP || b.edge_target(
            tp.a,
        ) != h || tu.op != O_JMP || b.edge_target(tu.a) != h || ub.len < 7 {
            return false;
        }
        let q = VPARAM | hb.param_start;
        let c = b.insts[th.a as usize];
        let stay_b = b.edge_target(th.b) == u;
        if !(stay_b && c.aux == C_ULT || !stay_b && b.edge_target(th.c) == u && c.aux == C_UGE) || c.a != q || self.defined_in(
            c.b,
        ) || !is_const(b, b.edge_arg(tp.a, 0)) || raw_const(b, b.edge_arg(tp.a, 0)) != 0 {
            return false;
        }
        // The address, first; the step and the jump, last.
        let pa = b.insts[ub.start as usize];
        let st = b.insts[(ub.start + ub.len - 2) as usize];
        let nx = b.edge_arg(tu.a, 0);
        if pa.op != O_PTRADD || pa.b != q || pa.c != 0 || self.defined_in(pa.a) || nx != ub.start + ub.len - 2 || st.op != O_ADD || st.a != q || !is_const(
            b,
            st.b,
        ) || raw_const(b, st.b) != 1 {
            return false;
        }
        let pv = ub.start;
        // The groups: a load, operations each on the value before and an outside operand, a store.
        let first = ub.start + 1;
        let end = ub.start + ub.len - 2;
        let mut glen: u32 = 0;
        while first + glen < end && b.insts[(first + glen) as usize].op != O_STORE {
            glen += 1;
        }
        glen += 1;
        let n = end - first;
        if glen < 2 || n % glen != 0 || n / glen < 2 {
            return false;
        }
        let k = n / glen;
        let l0 = b.insts[first as usize];
        let e = type_bytes(l0.ty, ptr);
        if l0.op != O_LOAD || e == 0 || k * e != scale_of(pa) || (l0.aux & MEM_VOLATILE) != 0 {
            return false;
        }
        let mut seen: u64 = 0;
        let mut zero = NONE;
        for g in 0..k {
            let g0 = first + g * glen;
            let l = b.insts[g0 as usize];
            let s = b.insts[(g0 + glen - 1) as usize];
            let off = (l.c as i32) as i64;
            if l.op != O_LOAD || l.a != pv || l.ty != l0.ty || l.aux != l0.aux || off < 0 || off % e as i64 != 0 || off / e as i64 >= k as i64 {
                return false;
            }
            let bit = 1u64 << (off / e as i64) as u64;
            if (seen & bit) != 0 || s.op != O_STORE || s.a != pv || s.c != l.c || s.b != g0 + glen - 2 || s.aux != b.insts[(first + glen - 1) as usize].aux {
                return false;
            }
            seen |= bit;
            if off == 0 {
                zero = g0;
            }
            for j in 1..glen - 1 {
                // The same binary operation as the first group's, on the value before and the same operand
                // from outside the loop, on the same side.
                let x = b.insts[(g0 + j) as usize];
                let x0 = b.insts[(first + j) as usize];
                let bin_op = x.op >= O_ADD && x.op <= O_ASHR || x.op >= O_FADD && x.op <= O_FDIV;
                let left = x.a == g0 + j - 1 && x0.a == first + j - 1 && x.b == x0.b && !self.defined_in(x.b);
                let right = x.b == g0 + j - 1 && x0.b == first + j - 1 && x.a == x0.a && !self.defined_in(x.a);
                if !bin_op || x.op != x0.op || x.ty != x0.ty || x.aux != x0.aux || !left && !right {
                    return false;
                }
            }
        }
        if zero == NONE || k >= 64 {
            return false;
        }
        // The other groups go: their values are constants nothing reads.
        for g in 0..k {
            let g0 = first + g * glen;
            if g0 == zero {
                continue;
            }
            for j in 0..glen {
                b.insts[(g0 + j) as usize] = Inst { op: O_ICONST, ty: T_I8, aux: 0, a: 0, b: 0, c: VNONE };
            }
        }
        b.insts[pv as usize].aux = e as u16;
        // The block that makes `n * k` and enters the header.
        let nb = b.blocks.len() as u32;
        let start = b.insts.len() as u32;
        let pi = b.blocks[p as usize].start + b.blocks[p as usize].len - 1;
        let nt = b.type_of(c.b);
        let kv = b.push_at(iconst_of(nt, k), pi);
        let nk = b.push_at(bin(O_MUL, nt, c.b, kv), pi);
        let init = [b.edge_arg(tp.a, 0)];
        let he = b.edge(h, init[0..1]);
        let _ = b.push_at(Inst { op: O_JMP, ty: T_NONE, aux: 0, a: he, b: 0, c: 0 }, pi);
        let pf = b.blocks[p as usize].flags;
        self.vblock(b, nb, start, b.params.len() as u32, 0, pf, p);
        let none: [Value; 0] = [];
        let pe = b.edge(nb, none[0..0]);
        b.insts[pi as usize].a = pe;
        b.insts[th.a as usize].b = nk;
        return true;
    }

    // The integer constant `v` of type `ty`.
    fn vconst(self: &mut Self, b: &mut Body, ty: u8, v: u64, l: u32) Value {
        return self.vi(b, Inst { op: O_ICONST, ty: ty, aux: 0, a: v as u32, b: (v >> 32) as u32, c: VNONE }, l);
    }

    // Conditions `x` and `y` (i8, 0 or 1) both; `y` alone when `x` is VNONE.
    fn both(self: &mut Self, b: &mut Body, x: Value, y: Value, l: u32) Value {
        if x == VNONE {
            return y;
        }
        return self.vi(b, Inst { op: O_AND, ty: T_I8, aux: 0, a: x, b: y, c: 0 }, l);
    }

    // Block `k`: the instructions from `start` on, `np` parameters from `ps`, flags `fl`, dominated as
    // `dom` is; the tables follow it.
    fn vblock(self: &mut Self, b: &mut Body, k: u32, start: u32, ps: u32, np: u16, fl: u16, dom: u32) {
        assert(b.blocks.len() as u32 == k, "loops: a vector block out of order");
        let n = b.insts.len() as u32 - start;
        b.blocks.push(Block { start: start, len: n, param_start: ps, param_len: np, flags: fl });
        if b.counts.len() + 1 == b.blocks.len() {
            let vc = if (fl & (BLOCK_RARE | BLOCK_UNLIKELY)) != 0 {
                0u64
            } else if dom as usize < b.counts.len() {
                b.counts[dom as usize]
            } else {
                0u64
            };
            b.counts.push(vc);
        }
        for _ in 0..n {
            self.owner.push(k);
        }
        for _ in 0..np {
            self.powner.push(k);
        }
        self.inl.push(false);
        self.proxy.push(self.proxy[dom as usize]);
    }

    // The range of access `i` over the loop's iterations from `i0`: its first byte and the byte past its
    // last, through the same base, index and offset as the access.
    fn vrange(self: &mut Self, b: &mut Body, i: u32, i0: Value, l: u32) (Value, Value) {
        let t = b.insts[i as usize];
        if t.op == O_LOAD && !self.defined_in(t.a) {
            // An invariant load (`vchecks`): its bytes.
            let lo = self.vi(b, Inst { op: O_PTRADD, ty: T_PTR, aux: 0, a: t.a, b: VNONE, c: t.c }, l);
            let n = (((t.c as i32) as i64 + type_bytes(t.ty, self.vptr) as i64) as i32) as u32;
            let hi = self.vi(b, Inst { op: O_PTRADD, ty: T_PTR, aux: 0, a: t.a, b: VNONE, c: n }, l);
            return (lo, hi);
        }
        let a = b.insts[t.a as usize];
        let base = self.invp_base(a.a);
        let off = (((a.c as i32) as i64 + (t.c as i32) as i64) as i32) as u32;
        if self.kind(b, self.latch, t.a) == VK_RADDR {
            // Reversed access `base + (k - i) * scale + off` over `i in [i0, vn)`:
            // covers `[base + (k - (vn - 1)) * scale + off, base + (k - i0) * scale + off + scale)`.
            let k = b.insts[a.b as usize].a;
            let qt = b.type_of(k);
            let one = self.vconst(b, qt, 1, l);
            let vn1 = self.vi(b, Inst { op: O_SUB, ty: qt, aux: 0, a: self.vn, b: one, c: 0 }, l);
            let ix_lo = self.vi(b, Inst { op: O_SUB, ty: qt, aux: 0, a: k, b: vn1, c: 0 }, l);
            let ix_hi = self.vi(b, Inst { op: O_SUB, ty: qt, aux: 0, a: k, b: i0, c: 0 }, l);
            let o1 = (((off as i32) as i64 + scale_of(a) as i64) as i32) as u32;
            let lo = self.vi(b, Inst { op: O_PTRADD, ty: T_PTR, aux: a.aux & PTR_SCALE, a: base, b: ix_lo, c: off }, l);
            let hi = self.vi(b, Inst { op: O_PTRADD, ty: T_PTR, aux: a.aux & PTR_SCALE, a: base, b: ix_hi, c: o1 }, l);
            return (lo, hi);
        }
        if self.kind(b, self.latch, t.a) == VK_MADDR {
            // Modulo access `base + (i % K) * scale + off`: covers `[base + off, base + K * scale + off)`.
            let k = mod_k(b, b.insts[a.b as usize]) as u64;
            let lo = self.vi(b, Inst { op: O_PTRADD, ty: T_PTR, aux: 0, a: base, b: VNONE, c: off }, l);
            let kv = self.vconst(b, b.type_of(a.b), k, l);
            let hi = self.vi(b, Inst { op: O_PTRADD, ty: T_PTR, aux: a.aux & PTR_SCALE, a: base, b: kv, c: off }, l);
            return (lo, hi);
        }
        let ext_op = if (a.b & (VPARAM | VFLAG)) == 0 && a.b != VNONE && b.insts[a.b as usize].op == O_SEXT {
            O_SEXT
        } else {
            O_ZEXT
        };
        let i0x = if b.type_of(i0) != self.vblkt {
            self.vi(b, Inst { op: ext_op, ty: self.vblkt, aux: 0, a: i0, b: VNONE, c: VNONE }, l)
        } else {
            i0
        };
        if self.vrev {
            // The counter's values `i0` down to 1 (`a.b == vstep` reads `i - 1`: `0` up to `i0 - 1`).
            let o1 = if a.b == self.vstep && self.vstep != VNONE {
                off
            } else {
                (((off as i32) as i64 + scale_of(a) as i64) as i32) as u32
            };
            let mut ix0 = i0x;
            if self.kind(b, self.latch, a.b) == VK_XIV {
                let e = b.insts[a.b as usize];
                if b.type_of(ix0) != e.ty {
                    ix0 = self.vi(b, Inst { op: e.op, ty: e.ty, aux: 0, a: ix0, b: VNONE, c: VNONE }, l);
                }
            }
            let lo = self.vi(b, Inst { op: O_PTRADD, ty: T_PTR, aux: 0, a: base, b: VNONE, c: o1 }, l);
            let hi = self.vi(b, Inst { op: O_PTRADD, ty: T_PTR, aux: a.aux & PTR_SCALE, a: base, b: ix0, c: o1 }, l);
            return (lo, hi);
        }
        let mut vnx = if b.type_of(self.vn) != self.vblkt {
            self.vi(b, Inst { op: ext_op, ty: self.vblkt, aux: 0, a: self.vn, b: VNONE, c: VNONE }, l)
        } else {
            self.vn
        };
        let mut ix0 = i0x;
        if self.kind(b, self.latch, a.b) == VK_XIV {
            let e = b.insts[a.b as usize];
            if b.type_of(ix0) != e.ty {
                ix0 = self.vi(b, Inst { op: e.op, ty: e.ty, aux: 0, a: ix0, b: VNONE, c: VNONE }, l);
            }
            if b.type_of(vnx) != e.ty {
                vnx = self.vi(b, Inst { op: e.op, ty: e.ty, aux: 0, a: vnx, b: VNONE, c: VNONE }, l);
            }
        }
        let lo = self.vi(b, Inst { op: O_PTRADD, ty: T_PTR, aux: a.aux & PTR_SCALE, a: base, b: ix0, c: off }, l);
        let hi = self.vi(b, Inst { op: O_PTRADD, ty: T_PTR, aux: a.aux & PTR_SCALE, a: base, b: vnx, c: off }, l);
        return (lo, hi);
    }

    // Hoisted value of a `VK_INVP` pointer load, or `v` unchanged.
    const fn invp_base(self: &Self, v: Value) Value {
        for k in 0..self.vinvp.len() {
            if self.vinvp[k].0 == v {
                return self.vinvp[k].1;
            }
        }
        return v;
    }

    // Copy `c` of strided store `i` of body `u` (`store_groups`): at the group's last store, its stores' lane
    // vectors (`n`, by offset) interleaved into `n` vectors (zips of zips: for 4, the pairs 0 and 2, 1 and 3,
    // then the pairs of those), stored one after the other from the group's lowest offset. The other stores
    // of the group store nothing: the plan keeps every access of their place apart from the loop's others.
    fn store_group(self: &mut Self, b: &mut Body, u: u32, c: u32, i: u32) {
        let t = b.insts[i as usize];
        let ty = b.type_of(t.b);
        let eb = type_bytes(ty, 8);
        let step = self.stride(b, t.a);
        let n = step / eb;
        let mut lo = (t.c as i32) as i64;
        let mut last = i;
        for y in 0..self.vacc.len() {
            let o = b.insts[self.vacc[y] as usize];
            if o.op == O_STORE && o.a == t.a {
                lo = lo.min(o.c as i32);
                last = last.max(self.vacc[y]);
            }
        }
        if last != i {
            return;
        }
        let mut parts = Vector::<Value>::with_capacity(n as usize);
        parts.resize_default(n as usize);
        for y in 0..self.vacc.len() {
            let o = b.insts[self.vacc[y] as usize];
            if o.op == O_STORE && o.a == t.a {
                parts[(((o.c as i32) as i64 - lo) / eb as i64) as usize] = self.vval(b, u, c, o.b);
            }
        }
        let vt = vec_type(ty, self.vlanes);
        let l = b.locs[i as usize];
        let mut r: u32 = ast::pick(n == 3, 1u32, n);
        if n == 3 {
            // The three parts interleaved: vector k holds lanes `k * lanes` on of the interleaving (`vperm3`).
            let src = parts.clone();
            for k in 0..3u32 {
                parts[k as usize] = self.vperm(b, vt, &src, k, true, l);
            }
        }
        // Pairs of one operation each of the even and the odd elements of two pairs of vectors: the
        // operations of the vectors, their lanes alternating (`alternate`).
        if n == 2 && self.alternate(b, &mut parts, l) {
            r = 1;
        }
        // Each round zips part k with part k + n/2 of the parts in order: twice for 4, once for 2.
        while r > 1 {
            let mut next = Vector::<Value>::with_capacity(n as usize);
            next.resize_default(n as usize);
            let hf = n / 2;
            for k in 0..hf {
                next[(2 * k) as usize] = self.vi(
                    b,
                    Inst { op: O_VZIPLO, ty: vt, aux: 0, a: parts[k as usize], b: parts[(k + hf) as usize], c: VNONE },
                    l,
                );
                next[(2 * k + 1) as usize] = self.vi(
                    b,
                    Inst { op: O_VZIPHI, ty: vt, aux: 0, a: parts[k as usize], b: parts[(k + hf) as usize], c: VNONE },
                    l,
                );
            }
            parts = next;
            r /= 2;
        }
        let a = self.vval(b, u, c, t.a);
        // Counting down, copy `c`'s elements are the `vnc - 1 - c`th lanes' from the lowest.
        let base = lo + (ast::pick(self.vrev, self.vnc - 1 - c, c) * self.vlanes * step) as i64;
        for k in 0..n {
            let off = ((base + (k * self.vlanes * eb) as i64) as i32) as u32;
            let _ = self.vi(b, Inst { op: O_STORE, ty: T_NONE, aux: t.aux, a: a, b: parts[k as usize], c: off }, l);
        }
    }

    // The vector loop's early exit test, ending block `vl` (from `lstart`; its parameters from `vps`, the
    // counter `vi`): when a lane of any copy would leave, the exit block `vx` hands this iteration's lanes to
    // the loop (the counter and the accumulators as this iteration found them); else latch block `lb`,
    // which starts at the returned instruction. Before the instructions past the test (`lsplit`), which run
    // only when no lane leaves.
    fn vexit_test(
        self: &mut Self,
        b: &mut Body,
        ub: Block,
        nv: u32,
        vps: u32,
        vi: Value,
        vx: u32,
        lb: u32,
        lstart: u32,
        fl: u16,
        vp: u32,
        l0: u32,
    ) u32 {
        let nred = self.vred.len() as u32;
        let vl = lb - 1;
        let x = self.vxc - ub.start;
        let mut m = self.vmap[x as usize];
        let mt = b.type_of(m);
        for c in 1..nv {
            m = self.vi(
                b,
                Inst {
                    op: ast::pick(self.vxs, O_AND, O_OR),
                    ty: mt,
                    aux: 0,
                    a: m,
                    b: self.vmap[(c * ub.len + x) as usize],
                    c: 0,
                },
                l0,
            );
        }
        // While the condition holds in every lane (`vxs`), or in none.
        let lt2 = lane_type(mt);
        let rc = (core::OP_SIMD + ast::pick(self.vxs, core::SIMD_REDUCE_AND, core::SIMD_REDUCE_OR) as u32) as u16;
        let one = [m];
        let at = b.pool_list(one[0..1]);
        let r = self.vi(b, Inst { op: O_VOP, ty: lt2, aux: rc, a: at, b: 1, c: VNONE }, l0);
        let want = self.vconst(b, lt2, ast::pick(self.vxs, mask_of(type_bits(lt2, 8)), 0u64), l0);
        let stay = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_EQ, a: r, b: want, c: 0 }, l0);
        self.args.truncate(0);
        self.args.push(vi);
        for r2 in 0..nred {
            for c in 0..nv {
                self.args.push(VPARAM | vps + 1 + r2 * nv + c);
            }
        }
        let leave = b.edge(vx, &self.args);
        let none2: []Value = [];
        let on = b.edge(lb, none2);
        // With nothing carried but the counter and no effect in the body, the iterations before the first
        // lane that leaves need not run again (`first_lane`), but for at most as many lanes as the lane
        // type counts. A loop counting down runs its vectors' iterations again from the top: its lanes'
        // order is not the iterations'.
        let quiet = nred == 0 && !self.vone && !self.vrev && nv * self.vlanes <= 1u32 << type_bits(lt2, 8).min(16) && !self.body_writes(
            b,
            ub,
        );
        self.vxbr = ast::pick(quiet, b.insts.len() as u32, NONE);
        let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: stay, b: on, c: leave }, l0);
        let ls = b.insts.len() as u32;
        self.vblock(b, vl, lstart, vps, (1 + nred * nv) as u16, fl & ~BLOCK_EPI | BLOCK_NOVEC, vp);
        return ls;
    }

    // Whether an instruction of body `ub` (but its terminator) may write memory.
    const fn body_writes(self: &Self, b: &Body, ub: Block) bool {
        let _ = self;
        for i in ub.start..ub.start + ub.len - 1 {
            if writes_memory(b.insts[i as usize]) {
                return true;
            }
        }
        return false;
    }

    // The block the vector loop `vl`'s early exit enters (`vxbr`): the first lane of the `nv` copies of body
    // `ub` whose condition leaves, the least lane index where it does, else all ones (each copy's indexes
    // `vlanes` past the one before); the exit block `vx` takes counter `vi` plus that index, so the loop
    // runs the iteration that leaves alone. Flags `fl`.
    fn first_lane(self: &mut Self, b: &mut Body, ub: Block, nv: u32, vi: Value, vx: u32, vl: u32, fl: u16, l0: u32) {
        let fx = b.blocks.len() as u32;
        let start = b.insts.len() as u32;
        let x = self.vxc - ub.start;
        let mt = b.type_of(self.vmap[x as usize]);
        let lt = lane_type(mt);
        let lb = type_bits(lt, 8);
        let past = self.vsplat_const(b, mt, ~0u64, l0);
        let nw = (self.vlanes * lb + 63) / 64;
        let mut acc = VNONE;
        for c in 0..nv {
            let w = b.words.len() as u32;
            b.words.resize_default(b.words.len() + nw as usize);
            for j in 0..self.vlanes {
                let bit = (j * lb) as u64;
                let at = (w as u64 + bit / 64) as usize;
                b.words[at] = b.words[at] | (c * self.vlanes + j) as u64 << bit % 64;
            }
            let ix = self.vi(b, Inst { op: O_WCONST, ty: mt, aux: 0, a: w, b: nw, c: VNONE }, l0);
            let m = self.vmap[(c * ub.len + x) as usize];
            let (y, z) = if self.vxs {
                (past, ix)
            } else {
                (ix, past)
            };
            let s = self.vi(b, Inst { op: O_VSEL, ty: mt, aux: 0, a: m, b: y, c: z }, l0);
            acc = if acc == VNONE {
                s
            } else {
                self.vbeat(b, C_ULT, s, acc, l0)
            };
        }
        let one = [acc];
        let at = b.pool_list(one[0..1]);
        let code = (core::OP_SIMD + core::SIMD_REDUCE_MIN as u32) as u16;
        let r = self.vi(b, Inst { op: O_VOP, ty: lt, aux: code, a: at, b: 1, c: VNONE }, l0);
        let qt = b.type_of(vi);
        let qb = type_bits(qt, 8);
        let j = if lb == qb {
            r
        } else {
            self.vi(b, Inst { op: ast::pick(lb < qb, O_ZEXT, O_TRUNC), ty: qt, aux: 0, a: r, b: VNONE, c: VNONE }, l0)
        };
        let k = self.vi(b, Inst { op: O_ADD, ty: qt, aux: 0, a: vi, b: j, c: 0 }, l0);
        let args = [k];
        let to_vx = b.edge(vx, args[0..1]);
        let _ = self.vi(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: to_vx, b: 0, c: 0 }, l0);
        self.vblock(b, fx, start, b.params.len() as u32, 0, fl, vl);
        let none: []Value = [];
        let e = b.edge(fx, none);
        b.insts.index_mut(self.vxbr as usize).c = e;
        self.vxbr = NONE;
    }

    // Copy `c` of gathered load or scattered store `t` of body `u`, lane by lane in order: each lane's
    // index out of the index vector, its address, then a scalar load into its lane (the first a splat), or
    // the value's lane stored.
    fn vgather(self: &mut Self, b: &mut Body, u: u32, c: u32, t: Inst, l: u32) Value {
        let ga = b.insts[t.a as usize];
        let iv = self.vval(b, u, c, ga.b);
        let it = b.type_of(ga.b);
        let xv = if t.op == O_STORE {
            self.vval(b, u, c, t.b)
        } else {
            VNONE
        };
        let st = if t.op == O_STORE {
            b.type_of(t.b)
        } else {
            t.ty
        };
        let vt = vec_type(st, self.vlanes);
        let mut v = VNONE;
        for k in 0..self.vlanes {
            let ik = self.vi(b, Inst { op: O_VEXTRACT, ty: it, aux: k as u16, a: iv, b: VNONE, c: VNONE }, l);
            let ak = self.vi(b, Inst { op: O_PTRADD, ty: T_PTR, aux: ga.aux & PTR_SCALE, a: ga.a, b: ik, c: ga.c }, l);
            if t.op == O_STORE {
                let xk = self.vi(b, Inst { op: O_VEXTRACT, ty: st, aux: k as u16, a: xv, b: VNONE, c: VNONE }, l);
                let _ = self.vi(b, Inst { op: O_STORE, ty: T_NONE, aux: t.aux, a: ak, b: xk, c: t.c }, l);
                continue;
            }
            let xk = self.vi(b, Inst { op: O_LOAD, ty: t.ty, aux: t.aux, a: ak, b: VNONE, c: t.c }, l);
            v = if k == 0 {
                self.vi(b, Inst { op: O_SPLAT, ty: vt, aux: 0, a: xk, b: VNONE, c: VNONE }, l)
            } else {
                self.vi(b, Inst { op: O_VINSERT, ty: vt, aux: k as u16, a: v, b: xk, c: VNONE }, l)
            };
        }
        return v;
    }

    // Copy `c` of truncation `t` of the counter, in the vector loop whose counter is `vi`: the truncated
    // counter in every lane plus the lane's iteration, `c * vlanes` up.
    // Lanes `x` of 64-bit integers (type `vt`) times constant `k`, of 32-bit lanes' products: with `x`'s words
    // `h:w` and `k`'s `kh:kw`, the low word of `w * kw` and above it the sum of its high word and the low
    // words of `h * kw` and `w * kh`. As 32-bit lanes, a product and a high product by `kw` and a product by
    // `kh`; the sum above the low words is a shift left by 32 of the 64-bit lanes, which drops each odd
    // lane's word.
    fn mul_by_halves(self: &mut Self, b: &mut Body, vt: u8, x: Value, k: u64, l: u32) Value {
        let wt = vec_type(T_I32, 2 * lanes(vt));
        let xw = self.vi(b, Inst { op: O_BITCAST, ty: wt, aux: 0, a: x, b: VNONE, c: VNONE }, l);
        let kw = self.vsplat_const(b, wt, k & 0xFFFFFFFF, l);
        let sh = self.vsplat_const(b, vt, 32, l);
        let mut hi = VNONE;
        let mut lo = VNONE;
        if (k & 0xFFFFFFFF) != 0 {
            let p = self.vi(b, Inst { op: O_MUL, ty: wt, aux: 0, a: xw, b: kw, c: 0 }, l);
            lo = self.vi(b, Inst { op: O_BITCAST, ty: vt, aux: 0, a: p, b: VNONE, c: VNONE }, l);
            hi = self.vi(b, Inst { op: O_MULHU, ty: wt, aux: 0, a: xw, b: kw, c: VNONE }, l);
        }
        if k >> 32 != 0 {
            let kh = self.vsplat_const(b, wt, k >> 32, l);
            let q = self.vi(b, Inst { op: O_MUL, ty: wt, aux: 0, a: xw, b: kh, c: 0 }, l);
            hi = if hi == VNONE {
                q
            } else {
                self.vi(b, Inst { op: O_ADD, ty: wt, aux: 0, a: hi, b: q, c: 0 }, l)
            };
        }
        let h64 = self.vi(b, Inst { op: O_BITCAST, ty: vt, aux: 0, a: hi, b: VNONE, c: VNONE }, l);
        let up = self.vi(b, Inst { op: O_SHL, ty: vt, aux: 0, a: h64, b: sh, c: 0 }, l);
        if lo == VNONE {
            return up;
        }
        return self.vi(b, Inst { op: O_ADD, ty: vt, aux: 0, a: lo, b: up, c: 0 }, l);
    }

    fn vector_ind(self: &mut Self, b: &mut Body, t: Inst, vi: Value, c: u32, l: u32) Value {
        let s = self.vi(b, Inst { op: O_TRUNC, ty: t.ty, aux: 0, a: vi, b: VNONE, c: VNONE }, l);
        let r = self.vector_ctr(b, t.ty, s, c, l);
        if t.a != self.vstep {
            return r;
        }
        let st = b.insts[self.vstep as usize];
        let k = self.vsplat_const(b, self.lane_ty(t.ty), raw_const(b, st.b), l);
        return self.vi(b, Inst { op: st.op, ty: self.lane_ty(t.ty), aux: 0, a: r, b: k, c: VNONE }, l);
    }

    // Copy `c` of counter `s` of type `ty` (the vector loop's, or its truncation): `s` in every lane plus
    // the lane's iteration, `c * vlanes` up, times the counter's step.
    fn vector_ctr(self: &mut Self, b: &mut Body, ty: u8, s: Value, c: u32, l: u32) Value {
        // Counting down, the lanes hold the elements in order: copy c's lowest is `vlanes * (c + 1) - 1` below.
        if self.vrev {
            let d = self.vconst(b, ty, self.vlanes * (c + 1) - 1, l);
            let lo = self.vi(b, Inst { op: O_SUB, ty: ty, aux: 0, a: s, b: d, c: 0 }, l);
            return self.vector_ramp(b, ty, lo, 0, 1, l);
        }
        return self.vector_ramp(b, ty, s, c, self.vqk, l);
    }

    // The value of an induction of type `ty` from `p0` by `k` per iteration at counter `q` of type `qt`
    // (from `i0`, by the counter's step): `p0 + (q - i0) / step * k`, the iterations counted at the
    // counter's width, which wraps as the induction's sum does. Induction `r`'s step: `k` its constant,
    // or the value `vivs[r]` (`p0 - ..` when `vivn[r]`).
    fn ind_at(self: &mut Self, b: &mut Body, qt: u8, ty: u8, p0: Value, r: usize, q: Value, i0: Value, l: u32) Value {
        let k = self.vivk[r];
        let mut d = self.vi(b, Inst { op: O_SUB, ty: qt, aux: 0, a: q, b: i0, c: 0 }, l);
        if self.vqk > 1 {
            if self.vqk.is_power_of_two() {
                let sh = self.vconst(b, qt, self.vqk.trailing_zeros() as u64, l);
                d = self.vi(b, Inst { op: O_LSHR, ty: qt, aux: 0, a: d, b: sh, c: 0 }, l);
            } else {
                let kv = self.vconst(b, qt, self.vqk, l);
                d = self.vi(b, Inst { op: O_UDIV, ty: qt, aux: 0, a: d, b: kv, c: 0 }, l);
            }
        }
        let (qb, tb) = (type_bytes(qt, 8), type_bytes(ty, 8));
        if qb != tb {
            d = self.vi(
                b,
                Inst { op: ast::pick(qb > tb, O_TRUNC, O_ZEXT), ty: ty, aux: 0, a: d, b: VNONE, c: VNONE },
                l,
            );
        }
        let kc = if self.vivs[r] == VNONE {
            self.vconst(b, ty, k & mask_of(type_bits(ty, 8)), l)
        } else {
            self.vivs[r]
        };
        let m = self.vi(b, Inst { op: O_MUL, ty: ty, aux: 0, a: d, b: kc, c: 0 }, l);
        let op = ast::pick(self.vivs[r] != VNONE && self.vivn[r], O_SUB, O_ADD);
        return self.vi(b, Inst { op: op, ty: ty, aux: 0, a: p0, b: m, c: 0 }, l);
    }

    // Copy `c` of induction `r` of type `ty`, `s` at the vector's first iteration, stepping by the value
    // `vivs[r]` (down when `vivn[r]`): `s` plus copy `c`'s first iteration times the step in every lane,
    // plus per bit `x` of the lane index the step shifted by `x` in the lanes with that bit (an `and` with a
    // constant mask: no vector multiply).
    fn vector_ramp_by(self: &mut Self, b: &mut Body, ty: u8, s: Value, c: u32, r: usize, l: u32) Value {
        let vt = vec_type(ty, self.vlanes);
        let op = ast::pick(self.vivn[r], O_SUB, O_ADD);
        let k = self.vivs[r];
        let mut s0 = s;
        if c != 0 {
            let cc = self.vconst(b, ty, c * self.vlanes, l);
            let m = self.vi(b, Inst { op: O_MUL, ty: ty, aux: 0, a: k, b: cc, c: 0 }, l);
            s0 = self.vi(b, Inst { op: op, ty: ty, aux: 0, a: s, b: m, c: 0 }, l);
        }
        let mut acc = self.vi(b, Inst { op: O_SPLAT, ty: vt, aux: 0, a: s0, b: VNONE, c: VNONE }, l);
        let lb = type_bits(ty, 8);
        let nw = (self.vlanes * lb + 63) / 64;
        let mut x: u32 = 0;
        while 1u32 << x < self.vlanes {
            let sh = self.vconst(b, ty, x, l);
            let kx = self.vi(b, Inst { op: O_SHL, ty: ty, aux: 0, a: k, b: sh, c: 0 }, l);
            let ks = self.vi(b, Inst { op: O_SPLAT, ty: vt, aux: 0, a: kx, b: VNONE, c: VNONE }, l);
            let w = b.words.len() as u32;
            b.words.resize_default(b.words.len() + nw as usize);
            let mask = mask_of(lb);
            for j in 0..self.vlanes {
                if (j >> x & 1) != 0 {
                    pack_lane(b, w, j, lb, mask);
                }
            }
            let m = self.vi(b, Inst { op: O_WCONST, ty: vt, aux: 0, a: w, b: nw, c: VNONE }, l);
            let part = self.vi(b, Inst { op: O_AND, ty: vt, aux: 0, a: ks, b: m, c: VNONE }, l);
            acc = self.vi(b, Inst { op: op, ty: vt, aux: 0, a: acc, b: part, c: VNONE }, l);
            x += 1;
        }
        return acc;
    }

    // Copy `c` of a value `s` of type `ty` that steps by `k` per iteration: `s` in every lane plus the lane's
    // iteration, `c * vlanes` up, times `k`.
    fn vector_ramp(self: &mut Self, b: &mut Body, ty: u8, s: Value, c: u32, k: u64, l: u32) Value {
        let vt = vec_type(ty, self.vlanes);
        let sv = self.vi(b, Inst { op: O_SPLAT, ty: vt, aux: 0, a: s, b: VNONE, c: VNONE }, l);
        let ks = self.ramp_const(b, ty, c, k, l);
        return self.vi(b, Inst { op: O_ADD, ty: vt, aux: 0, a: sv, b: ks, c: VNONE }, l);
    }

    // The constant lanes of copy `c` of a ramp of `ty` by `k` (`vector_ramp`): lane `j` holds
    // `(c * vlanes + j) * k`.
    fn ramp_const(self: &mut Self, b: &mut Body, ty: u8, c: u32, k: u64, l: u32) Value {
        let vt = vec_type(ty, self.vlanes);
        let lb = type_bits(ty, 8);
        let nw = (self.vlanes * lb + 63) / 64;
        let w = b.words.len() as u32;
        b.words.resize_default(b.words.len() + nw as usize);
        let mask = mask_of(lb);
        for j in 0..self.vlanes {
            pack_lane(b, w, j, lb, ((c * self.vlanes + j) as u64).wrapping_mul(k) & mask);
        }
        return self.vi(b, Inst { op: O_WCONST, ty: vt, aux: 0, a: w, b: nw, c: VNONE }, l);
    }

    // Vector conversion `t` as steps the targets have (`vconv_ok`): an integer to 4 or 8 times its width or
    // a quarter or an eighth through twice or half its width at a time; a narrower integer to a float extended to the float's width (by its
    // sign, or zeros for `uitofp`), then converted as signed, which the extended value fits.
    fn vconv(self: &mut Self, b: &mut Body, t: Inst, l: u32) Value {
        let ft = b.type_of(t.a);
        let fl = lane_type(ft);
        let tl = lane_type(t.ty);
        let fb = type_bytes(fl, 8);
        let tb = type_bytes(tl, 8);
        let n = lanes(t.ty);
        let mut v = t.a;
        // A float to a narrower integer: to the integer of its width (saturating, NaN 0), clamped to the
        // narrow one's range by lane minimum and maximum (`vbeat`), then cut; f32 to an 8-byte integer through
        // f64, which holds it exactly.
        if (t.op == O_FPTOSI || t.op == O_FPTOUI) && tb < fb {
            let sg = t.op == O_FPTOSI;
            let it = vec_type(int_type(fb), n);
            let mut y = self.vi(b, Inst { op: t.op, ty: it, aux: t.aux, a: v, b: VNONE, c: VNONE }, l);
            let bits = 8 * tb;
            let hi = ast::pick(sg, (1u64 << (bits - 1) as u64) - 1, (1u64 << bits as u64) - 1);
            let hv = self.vsplat_const(b, it, hi, l);
            if sg {
                let lo = self.vsplat_const(b, it, 0u64.wrapping_sub(1u64 << (bits - 1) as u64), l);
                y = self.vbeat(b, C_SGT, y, lo, l);
            }
            y = self.vbeat(b, ast::pick(sg, C_SLT, C_ULT), y, hv, l);
            return self.vconv(b, Inst { op: O_TRUNC, ty: t.ty, aux: 0, a: y, b: VNONE, c: VNONE }, l);
        }
        if (t.op == O_FPTOSI || t.op == O_FPTOUI) && tb > fb {
            v = self.vi(b, Inst { op: O_FPEXT, ty: vec_type(T_F64, n), aux: 0, a: v, b: VNONE, c: VNONE }, l);
            return self.vi(b, Inst { op: t.op, ty: t.ty, aux: t.aux, a: v, b: VNONE, c: VNONE }, l);
        }
        if (t.op == O_SITOFP || t.op == O_UITOFP) && fb < tb {
            let it = int_type(tb);
            let e = Inst {
                op: ast::pick(t.op == O_SITOFP, O_SEXT, O_ZEXT),
                ty: vec_type(it, n),
                aux: 0,
                a: v,
                b: VNONE,
                c: VNONE,
            };
            v = self.vconv(b, e, l);
            return self.vi(b, Inst { op: O_SITOFP, ty: t.ty, aux: t.aux, a: v, b: VNONE, c: VNONE }, l);
        }
        // Twice or half the width per step (at most two before the last).
        let mut w = fb;
        while (t.op == O_SEXT || t.op == O_ZEXT) && 2 * w < tb || t.op == O_TRUNC && w > 2 * tb {
            w = ast::pick(t.op == O_TRUNC, w / 2, w * 2);
            v = self.vi(b, Inst { op: t.op, ty: vec_type(int_type(w), n), aux: 0, a: v, b: VNONE, c: VNONE }, l);
        }
        return self.vi(b, Inst { op: t.op, ty: t.ty, aux: t.aux, a: v, b: VNONE, c: VNONE }, l);
    }

    // Mask `m` as one of type `want`: itself, or its lanes extended or truncated to the other width (every
    // lane all ones or 0 either way), in the steps the targets have (`vconv`).
    fn vmask(self: &mut Self, b: &mut Body, m: Value, want: u8, l: u32) Value {
        let mt = b.type_of(m);
        if mt == want {
            return m;
        }
        let op = ast::pick(type_bytes(lane_type(want), 8) > type_bytes(lane_type(mt), 8), O_SEXT, O_TRUNC);
        return self.vconv(b, Inst { op: op, ty: want, aux: 0, a: m, b: VNONE, c: VNONE }, l);
    }

    // The lanes of vector `x` where `x REL m` holds (`vrel`), else those of `m`: a min or max step.
    fn vbeat(self: &mut Self, b: &mut Body, rel: u16, x: Value, m: Value, l: u32) Value {
        let vt = b.type_of(x);
        let mk = self.vi(b, Inst { op: O_VCMP, ty: mask_type(vt), aux: rel, a: x, b: m, c: 0 }, l);
        return self.vi(b, Inst { op: O_VSEL, ty: vt, aux: 0, a: mk, b: x, c: m }, l);
    }

    // The splat of value `v` of body `u` when the loop does not define it (a constant as a wide constant,
    // else `splat`), recorded in `vinv`/`vspl` once.
    fn vsplat(self: &mut Self, b: &mut Body, u: u32, v: Value, l: u32) {
        if v == VNONE || self.in_body(b, u, v) || self.vinv.contains(&v) || self.vone && v == self.viv || self.vivp.contains(
            &v,
        ) || self.vfop.contains(&v) {
            return;
        }
        if self.vone {
            self.vinv.push(v);
            self.vspl.push(v);
            return;
        }
        let ty = b.type_of(v);
        let vt = vec_type(ty, self.vlanes);
        let mut sv = VNONE;
        if (v & (VPARAM | VFLAG)) == 0 && (b.insts[v as usize].op == O_ICONST || b.insts[v as usize].op == O_FCONST) {
            let t = b.insts[v as usize];
            sv = self.vsplat_const(b, vt, t.a as u64 | t.b as u64 << 32, l);
        } else {
            sv = self.vi(b, Inst { op: O_SPLAT, ty: vt, aux: 0, a: v, b: VNONE, c: VNONE }, l);
        }
        self.vinv.push(v);
        self.vspl.push(sv);
    }

    // The type of a copy of a value of scalar type `t`: its vector, or itself for scalar copies.
    const fn lane_ty(self: &Self, t: u8) u8 {
        return if self.vone {
            t
        } else {
            vec_type(t, self.vlanes)
        };
    }

    // C's `round` of float vector `x` of type `vt`, halfway away from zero (`ROUND_AWAY`): the truncation of
    // `x` plus the largest float below 0.5 with `x`'s sign, which carries exactly the fractions of at least
    // one half to the next integer.
    fn vround_away(self: &mut Self, b: &mut Body, vt: u8, x: Value, l: u32) Value {
        // One instruction where the backend has it (`Package.vround_away`).
        if self.vrnda {
            let at = b.pool_list([x][0..1]);
            return self.vi(
                b,
                Inst { op: O_VOP, ty: vt, aux: lane_code(core::SIMD_ROUND_EVEN) | VOP_NUM, a: at, b: 1, c: VNONE },
                l,
            );
        }
        let d = lane_type(vt) == T_F64;
        let it = vec_type(ast::pick(d, T_I64, T_I32), lanes(vt));
        let (half, sign) = if d {
            (0x3FDFFFFFFFFFFFFFu64, 1u64 << 63)
        } else {
            (0x3EFFFFFFu64, 1u64 << 31)
        };
        let xi = self.vi(b, Inst { op: O_BITCAST, ty: it, aux: 0, a: x, b: VNONE, c: VNONE }, l);
        let sm = self.vsplat_const(b, it, sign, l);
        let s = self.vi(b, Inst { op: O_AND, ty: it, aux: 0, a: xi, b: sm, c: VNONE }, l);
        let hb = self.vsplat_const(b, it, half, l);
        let o = self.vi(b, Inst { op: O_OR, ty: it, aux: 0, a: s, b: hb, c: VNONE }, l);
        let c = self.vi(b, Inst { op: O_BITCAST, ty: vt, aux: 0, a: o, b: VNONE, c: VNONE }, l);
        let a = self.vi(b, Inst { op: O_FADD, ty: vt, aux: 0, a: x, b: c, c: VNONE }, l);
        let at = b.pool_list([a][0..1]);
        return self.vi(b, Inst { op: O_VOP, ty: vt, aux: lane_code(core::SIMD_TRUNC), a: at, b: 1, c: VNONE }, l);
    }

    // The set bits of each lane of vector `x` (type `vt`) by shifts, masks and adds (the bit-parallel count):
    // per byte in 64-bit lanes (no byte shifts), then each lane's bytes added by shifts of the lane. About 9
    // instructions a vector, which beats a scalar count of each byte or of a target without one.
    fn swar_count(self: &mut Self, b: &mut Body, vt: u8, x: Value, l: u32) Value {
        let wt = vec_type(T_I64, type_bytes(vt, 8) / 8);
        let mut v = self.vi(b, Inst { op: O_BITCAST, ty: wt, aux: 0, a: x, b: VNONE, c: VNONE }, l);
        // v - (v >> 1 & 0x55..); (v & 0x33..) + (v >> 2 & 0x33..); (v + (v >> 4)) & 0x0F..
        let steps: [(u64, u64); 3] = [(1, 0x5555555555555555), (2, 0x3333333333333333), (4, 0x0F0F0F0F0F0F0F0F)];
        for q in 0..3 {
            let (s, m) = unsafe steps[q];
            let ks = self.vsplat_const(b, wt, s, l);
            let km = self.vsplat_const(b, wt, m, l);
            let sh = self.vi(b, Inst { op: O_LSHR, ty: wt, aux: 0, a: v, b: ks, c: 0 }, l);
            if q == 0 {
                let a = self.vi(b, Inst { op: O_AND, ty: wt, aux: 0, a: sh, b: km, c: 0 }, l);
                v = self.vi(b, Inst { op: O_SUB, ty: wt, aux: 0, a: v, b: a, c: 0 }, l);
            } else if q == 1 {
                let a = self.vi(b, Inst { op: O_AND, ty: wt, aux: 0, a: v, b: km, c: 0 }, l);
                let c = self.vi(b, Inst { op: O_AND, ty: wt, aux: 0, a: sh, b: km, c: 0 }, l);
                v = self.vi(b, Inst { op: O_ADD, ty: wt, aux: 0, a: a, b: c, c: 0 }, l);
            } else {
                let a = self.vi(b, Inst { op: O_ADD, ty: wt, aux: 0, a: v, b: sh, c: 0 }, l);
                v = self.vi(b, Inst { op: O_AND, ty: wt, aux: 0, a: a, b: km, c: 0 }, l);
            }
        }
        v = self.vi(b, Inst { op: O_BITCAST, ty: vt, aux: 0, a: v, b: VNONE, c: VNONE }, l);
        return self.byte_sums(b, vt, v, l);
    }

    // The instructions of a vector count of `eb`-byte lanes the target does not compute (`vbits`), vectors of
    // `nb` bytes: of the bytes (6 by the table, `nibble_count`; 9 bit-parallel, `swar_count`), then the bytes'
    // sum (`byte_sums`).
    const fn count_cost(self: &Self, eb: u32, nb: u32) u32 {
        let tbl = self.by_table(nb);
        let bytes = ast::pick(tbl, 6u32, 9u32);
        if eb == 1 {
            return bytes;
        }
        if tbl && (self.vsumw & sumw_bit(1, eb)) != 0 {
            return bytes + 1;
        }
        return bytes + 2 * eb.trailing_zeros() as u32 + 1;
    }

    // Whether a count of the set bits of vectors of `nb` bytes is by a table of the 16 nibbles' counts
    // (`nibble_count`): where the target looks up bytes in registers (`vtbl`), of 16 bytes or more, which
    // hold the table.
    const fn by_table(self: &Self, nb: u32) bool {
        return self.vtbl && nb >= 16;
    }

    // The set bits of each lane of `x` (vector type `vt` of 16 bytes or more, `by_table`): each byte's two
    // nibbles' counts looked up in a table of the 16 nibbles' (a byte shuffle, `vtbl`) and added, then the
    // bytes of a lane summed (`byte_sums`). The high nibbles through 16-bit lanes shifted, as no target
    // shifts bytes in one instruction; each index below 16.
    fn nibble_count(self: &mut Self, b: &mut Body, vt: u8, x: Value, l: u32) Value {
        let nb = type_bytes(vt, 8);
        let bt = vec_type(T_I8, nb);
        let ht = vec_type(T_I16, nb / 2);
        let y = if vt == bt {
            x
        } else {
            self.vi(b, Inst { op: O_BITCAST, ty: bt, aux: 0, a: x, b: VNONE, c: VNONE }, l)
        };
        // The counts of nibbles 0 to 15, one byte each, in every 16 bytes.
        let w = b.words.len() as u32;
        for k in 0..nb / 8 {
            b.words.push(ast::pick(k % 2 == 0, 0x0302020102010100u64, 0x0403030203020201u64));
        }
        let tbl = self.vi(b, Inst { op: O_WCONST, ty: bt, aux: 0, a: w, b: nb / 8, c: VNONE }, l);
        let k15 = self.vsplat_const(b, bt, 0x0F, l);
        let k4 = self.vsplat_const(b, ht, 4, l);
        let lo = self.vi(b, Inst { op: O_AND, ty: bt, aux: 0, a: y, b: k15, c: 0 }, l);
        let yh = self.vi(b, Inst { op: O_BITCAST, ty: ht, aux: 0, a: y, b: VNONE, c: VNONE }, l);
        let sh = self.vi(b, Inst { op: O_LSHR, ty: ht, aux: 0, a: yh, b: k4, c: 0 }, l);
        let shb = self.vi(b, Inst { op: O_BITCAST, ty: bt, aux: 0, a: sh, b: VNONE, c: VNONE }, l);
        let hi = self.vi(b, Inst { op: O_AND, ty: bt, aux: 0, a: shb, b: k15, c: 0 }, l);
        let code = (core::OP_SIMD + core::SIMD_SWIZZLE_ZERO as u32) as u16;
        let ol = [tbl, lo];
        let al = b.pool_list(ol[0..2]);
        let cl = self.vi(b, Inst { op: O_VOP, ty: bt, aux: code, a: al, b: 2, c: VNONE }, l);
        let oh = [tbl, hi];
        let ah = b.pool_list(oh[0..2]);
        let ch = self.vi(b, Inst { op: O_VOP, ty: bt, aux: code, a: ah, b: 2, c: VNONE }, l);
        let cs = self.vi(b, Inst { op: O_ADD, ty: bt, aux: 0, a: cl, b: ch, c: 0 }, l);
        if vt == bt {
            return cs;
        }
        let eb = type_bytes(lane_type(vt), 8);
        if (self.vsumw & sumw_bit(1, eb)) != 0 {
            // A widening sum of the bytes into lanes of 0.
            let z = self.vsplat_const(b, vt, 0, l);
            return self.vi(b, Inst { op: O_VSUMW, ty: vt, aux: 0, a: z, b: cs, c: VNONE }, l);
        }
        let v = self.vi(b, Inst { op: O_BITCAST, ty: vt, aux: 0, a: cs, b: VNONE, c: VNONE }, l);
        return self.byte_sums(b, vt, v, l);
    }

    // Whether the two parts of a store group of 2 (`parts`: its even and its odd elements) are `x0 op0 y0`
    // and `x1 op1 y1`, `x0` and `x1` the even and the odd elements of one pair of vectors (`vunzip` of two
    // loads, the same accesses in both), `y0` and `y1` of another: then the parts become the stored vectors,
    // the operations of each pair's vectors, lane by lane: `op0` the even lanes', `op1` the odd lanes'
    // (a choice of the two by a constant mask, `vsel`; one operation where they are the same). The
    // operations: integer and float sums, differences, products and bitwise ones, which trap in no lane.
    fn alternate(self: &mut Self, b: &mut Body, parts: &mut Vector<Value>, l: u32) bool {
        let p0 = parts[0];
        let p1 = parts[1];
        if (p0 & (VPARAM | VFLAG)) != 0 || (p1 & (VPARAM | VFLAG)) != 0 || p0 == VNONE || p1 == VNONE {
            return false;
        }
        let t0 = b.insts[p0 as usize];
        let t1 = b.insts[p1 as usize];
        if !lane_wise(t0.op) || !lane_wise(t1.op) || t0.ty != t1.ty || !is_vec(t0.ty) {
            return false;
        }
        // The pairs of vectors whose even (odd) elements each operand holds.
        let (xa, xb) = unzipped(b, t0.a, 0);
        let (ya, yb) = unzipped(b, t0.b, 0);
        let (ua, ub) = unzipped(b, t1.a, 1);
        let (va, vb) = unzipped(b, t1.b, 1);
        if xa == VNONE || ya == VNONE || !same_access(b, xa, ua) || !same_access(b, xb, ub) || !same_access(b, ya, va) || !same_access(
            b,
            yb,
            vb,
        ) {
            return false;
        }
        let mt = mask_type(t0.ty);
        let mb = type_bytes(mt, 8);
        let lb = type_bits(lane_type(mt), 8);
        // Each word of the mask: all ones in the even lanes (of 8-byte lanes, every other word).
        let mut m = mask_of(lb);
        let mut w = 2 * lb;
        while w < 64 {
            m |= m << w as u64;
            w *= 2;
        }
        let ins = [(xa, ya), (xb, yb)];
        for k in 0..2usize {
            let (x, y) = unsafe ins[k];
            let e = self.vi(b, Inst { op: t0.op, ty: t0.ty, aux: t0.aux, a: x, b: y, c: t0.c }, l);
            if t0.op == t1.op {
                parts[k] = e;
                continue;
            }
            let o = self.vi(b, Inst { op: t1.op, ty: t0.ty, aux: t1.aux, a: x, b: y, c: t1.c }, l);
            let wa = b.words.len() as u32;
            let nw = (mb + 7) / 8;
            for q in 0..nw {
                b.words.push(
                    if lb == 64 && q % 2 == 1 {
                        0
                    } else {
                        m & mask_of(8 * mb.min(8))
                    },
                );
            }
            let mk = self.vi(b, Inst { op: O_WCONST, ty: mt, aux: 0, a: wa, b: nw, c: VNONE }, l);
            parts[k] = self.vi(b, Inst { op: O_VSEL, ty: t0.ty, aux: 0, a: mk, b: e, c: o }, l);
        }
        return true;
    }

    // The leading zeros of each lane of `x` (vector type `vt`): every bit below the top one set (`x | x >> 1`,
    // then by 2, 4, .. half the width), whose count the width less is the count of zeros (the width for 0).
    fn smear_clz(self: &mut Self, b: &mut Body, vt: u8, x: Value, l: u32) Value {
        let bits = type_bits(lane_type(vt), 8);
        let mut v = x;
        let mut s: u32 = 1;
        while s < bits {
            let ks = self.vsplat_const(b, vt, s, l);
            let sh = self.vi(b, Inst { op: O_LSHR, ty: vt, aux: 0, a: v, b: ks, c: 0 }, l);
            v = self.vi(b, Inst { op: O_OR, ty: vt, aux: 0, a: v, b: sh, c: 0 }, l);
            s *= 2;
        }
        let one = [v];
        let at = b.pool_list(one[0..1]);
        let code = (core::OP_SIMD + core::SIMD_POPCNT as u32) as u16;
        let n = self.vi(b, Inst { op: O_VOP, ty: vt, aux: code, a: at, b: 1, c: VNONE }, l);
        let w = self.vsplat_const(b, vt, bits, l);
        return self.vi(b, Inst { op: O_SUB, ty: vt, aux: 0, a: w, b: n, c: 0 }, l);
    }

    // The sum of the bytes of each lane of `v` (vector type `vt`, each byte at most 8): by 8, 16, 32 bits,
    // the sum in the low byte.
    fn byte_sums(self: &mut Self, b: &mut Body, vt: u8, v0: Value, l: u32) Value {
        let eb = type_bytes(lane_type(vt), 8);
        let mut v = v0;
        let mut s: u64 = 8;
        while s < 8 * eb as u64 {
            let ks = self.vsplat_const(b, vt, s, l);
            let sh = self.vi(b, Inst { op: O_LSHR, ty: vt, aux: 0, a: v, b: ks, c: 0 }, l);
            v = self.vi(b, Inst { op: O_ADD, ty: vt, aux: 0, a: v, b: sh, c: 0 }, l);
            s *= 2;
        }
        if eb > 1 {
            let km = self.vsplat_const(b, vt, 0xFF, l);
            v = self.vi(b, Inst { op: O_AND, ty: vt, aux: 0, a: v, b: km, c: 0 }, l);
        }
        return v;
    }

    // Vector type `vt` with every lane the low bits of `x`, as a wide constant (scalar copies: `x` as a
    // constant of the scalar type `vt`).
    fn vsplat_const(self: &mut Self, b: &mut Body, vt: u8, x: u64, l: u32) Value {
        if !is_vec(vt) {
            let op = ast::pick(is_float(vt), O_FCONST, O_ICONST);
            let v = x & if type_bits(vt, 8) >= 64 {
                ~0u64
            } else {
                (1u64 << type_bits(vt, 8) as u64) - 1
            };
            return self.vi(b, Inst { op: op, ty: vt, aux: 0, a: v as u32, b: (v >> 32) as u32, c: VNONE }, l);
        }
        let (w, nw) = splat_words(b, vt, x);
        return self.vi(b, Inst { op: O_WCONST, ty: vt, aux: 0, a: w, b: nw, c: VNONE }, l);
    }

    // The identity of reduction operation `op` on lanes of type `ty`: its bits.
    const fn identity(self: &Self, b: &Body, op: u8, ty: u8) u64 {
        let _ = b;
        if op == O_AND {
            return 0xFFFFFFFFFFFFFFFF;
        }
        if op == O_FADD {
            // -0.0: x + -0.0 is x for every x, -0.0 included.
            return ast::pick(ty == T_F32, 0x80000000u64, 0x8000000000000000u64);
        }
        if op == O_MUL {
            return 1;
        }
        if op == O_FMUL {
            return ast::pick(ty == T_F32, 0x3F800000u64, 0x3FF0000000000000u64);
        }
        return 0;
    }

    // Value `v` of body `u` in interleaved copy `c` of the vector loop: a lane value's copy, else its
    // splat.
    fn vval(self: &Self, b: &Body, u: u32, c: u32, v: Value) Value {
        if self.vone && v == self.viv {
            return self.vqc[c as usize];
        }
        if self.vctr && v == self.viv {
            return self.vctrv[c as usize];
        }
        if v == self.vstep && v != VNONE && !self.vone {
            return self.vstepv[c as usize];
        }
        for r in 0..self.vivp.len() {
            if self.vivp[r] == v {
                return self.vivv[r * self.vnc as usize + c as usize];
            }
        }
        for r in 0..self.vfop.len() {
            if self.vfop[r] == v {
                return self.vfov[r * self.vnc as usize + c as usize];
            }
        }
        if self.in_body(b, u, v) {
            let ub = b.blocks[u as usize];
            return self.vmap[(c * ub.len + v - ub.start) as usize];
        }
        for k in 0..self.vinv.len() {
            if self.vinv[k] == v {
                return self.vspl[k];
            }
        }
        // Scalar copies read a value from before the loop as it is.
        if self.vone && !self.defined_in(v) {
            return v;
        }
        assert(false, "loops: a vector operand without a splat");
        return VNONE;
    }

    // Whether the plan's scalar copies of body `u` have reductions, each an integer product by a value from
    // before the loop (`vpowers`).
    const fn all_powers(self: &Self, b: &Body, u: u32) bool {
        if !self.vone || self.vred.len() == 0 {
            return false;
        }
        for r in 0..self.vred.len() {
            let t = b.insts[self.vrup[r] as usize];
            let o = ast::pick(t.a == self.vred[r], t.b, t.a);
            if t.op != O_MUL || self.defined_in(o) || self.in_body(b, u, o) {
                return false;
            }
        }
        return true;
    }

    // Scalar copies (`nv` of body `u`): per reduction (`vpow`), when it is an integer product by a value
    // from before the loop, that value to the power `nv`, computed here (squares for a power of 2), which
    // one accumulator takes per iteration of the copies, as LLVM's reassociation of the unrolled product
    // does; VNONE for the others. Exact: integer products wrap and commute.
    fn vpowers(self: &mut Self, b: &mut Body, u: u32, nv: u32, l: u32) {
        self.vpow.truncate(0);
        for r in 0..self.vred.len() {
            let t = b.insts[self.vrup[r] as usize];
            let o = ast::pick(t.a == self.vred[r], t.b, t.a);
            if !self.vone || t.op != O_MUL || self.defined_in(o) || self.in_body(b, u, o) || nv < 2 {
                self.vpow.push(VNONE);
                continue;
            }
            let mut p = o;
            if (nv & nv - 1) == 0 {
                for _ in 0..nv.trailing_zeros() {
                    p = self.vi(b, Inst { op: O_MUL, ty: t.ty, aux: 0, a: p, b: p, c: VNONE }, l);
                }
            } else {
                for _ in 1..nv {
                    p = self.vi(b, Inst { op: O_MUL, ty: t.ty, aux: 0, a: p, b: o, c: VNONE }, l);
                }
            }
            self.vpow.push(p);
        }
    }

    // The index in `lcs` of store `i`, NONE when it stores in every iteration.
    // Copy `c` of comparison `v` of lane values as an integer mask of the lanes (`mask_int`), a bit per
    // lane where it holds (`when`), else where it does not.
    fn int_mask(self: &mut Self, b: &mut Body, u: u32, c: u32, v: Value, when: bool, l: u32) Value {
        let ci = b.insts[v as usize];
        let mt = mask_int(self.vlanes);
        let code = cmp_code(ci);
        let m = if code != NONE16 {
            let ops = [self.vval(b, u, c, ci.a), self.vval(b, u, c, ci.b)];
            let at2 = b.pool_list(ops[0..2]);
            self.vi(b, Inst { op: O_VOP, ty: mt, aux: code, a: at2, b: 2, c: VNONE }, l)
        } else {
            let mv = self.vval(b, u, c, v);
            let z = self.vsplat_const(b, b.type_of(mv), 0u64, l);
            let ops = [mv, z];
            let at2 = b.pool_list(ops[0..2]);
            let lt_s = (core::OP_SIMD + core::SIMD_CMP_LT as u32) as u16 | VOP_SIGNED;
            self.vi(b, Inst { op: O_VOP, ty: mt, aux: lt_s, a: at2, b: 2, c: VNONE }, l)
        };
        if when {
            return m;
        }
        let full = self.vconst(b, mt, mask_of(self.vlanes), l);
        return self.vi(b, Inst { op: O_XOR, ty: mt, aux: 0, a: m, b: full, c: 0 }, l);
    }

    // The `O_VOP` code of float reduction `r`'s lanes (`vfr`): C's (`lane_code`), or a minimumNumber's
    // (`num_red`, its update a select) as the target computes it (`vminnum`): SIMD_MIN or SIMD_MAX, or C's
    // of lanes that hold no signaling NaN.
    const fn red_code(self: &Self, b: &Body, r: u32) u16 {
        let f = self.vfr[r as usize];
        if b.insts[self.vrup[r as usize] as usize].op == O_SELECT && (f == core::SIMD_MIN || f == core::SIMD_MAX) && self.vminnum == VMIN_EXACT {
            return (core::OP_SIMD + f as u32) as u16;
        }
        return lane_code(f);
    }

    // The index in `lcl` of load `i`, NONE when it loads in every iteration.
    const fn side_load(self: &Self, i: u32) u32 {
        for x in 0..self.lcl.len() {
            if self.lcl[x] == i {
                return x as u32;
            }
        }
        return NONE;
    }

    const fn cond_store(self: &Self, i: u32) u32 {
        for x in 0..self.lcs.len() {
            if self.lcs[x] == i {
                return x as u32;
            }
        }
        return NONE;
    }

    // The reduction whose update is instruction `i`.
    fn red_of(self: &Self, i: u32) u32 {
        for r in 0..self.vrup.len() {
            if self.vrup[r] == i {
                return r as u32;
            }
        }
        assert(false, "loops: no reduction for the update");
        return 0;
    }

    // For header parameter `pv` of body `u` whose back edge passes select `a`: a min or max reduction when the
    // select takes a lane value `x` or `pv` on a comparison of the two that only it reads (an integer one,
    // or an ordered float one that takes `x` when it holds, with no signed zeros in `fmath`: the lanes keep
    // their own extreme, which reorders the comparisons of equal values). The condition under which `x`
    // replaces `pv` (`vrel`), NONE16 when it is not one.
    fn minmax(self: &mut Self, b: &Body, ptr: u32, fmath: u8, u: u32, pv: Value, a: u32) u16 {
        let s = b.insts[a as usize];
        let ty = s.ty;
        if !(is_int(ty) && ty != T_I128 || is_float(ty) && (fmath & FM_NSZ) != 0) || !self.lane_size(ty, ptr) || !self.in_body(
            b,
            u,
            s.a,
        ) {
            return NONE16;
        }
        let c = b.insts[s.a as usize];
        let x = ast::pick(s.b == pv, s.c, s.b);
        if s.b != pv && s.c != pv || x == pv || c.op != O_ICMP && c.op != O_FCMP || !(c.a == x && c.b == pv || c.a == pv && c.b == x) {
            return NONE16;
        }
        if self.reads(b, u, pv) != 2 || self.reads(b, u, a) != 1 || self.reads(b, u, s.a) != 1 {
            return NONE16;
        }
        // The condition as `x REL pv` when the select takes `x`.
        let mut rel = c.aux;
        if c.a == pv && c.op == O_FCMP && rel >= C_OLT && rel <= C_OGE {
            // `<` and `>`, `<=` and `>=`.
            rel ^= 2;
        } else if c.a == pv {
            rel = mirror(rel);
        }
        if s.b == pv {
            // The negation of an ordered comparison holds on a NaN, unless the build has none: then `<` and
            // `>=`, `<=` and `>`.
            if c.op != O_FCMP {
                rel = opposite(rel);
            } else if (fmath & FM_FINITE) != 0 && rel >= C_OLT && rel <= C_OGE {
                rel = C_OLT + C_OGE - rel;
            } else {
                return NONE16;
            }
        }
        let less = rel == C_SLT || rel == C_SLE || rel == C_ULT || rel == C_ULE || rel == C_OLT || rel == C_OLE;
        let more = rel == C_SGT || rel == C_SGE || rel == C_UGT || rel == C_UGE || rel == C_OGT || rel == C_OGE;
        if !less && !more {
            return NONE16;
        }
        // Strict: an equal value replaces nothing.
        return if rel == C_SLE {
            C_SLT
        } else if rel == C_ULE {
            C_ULT
        } else if rel == C_OLE {
            C_OLT
        } else if rel == C_SGE {
            C_SGT
        } else if rel == C_UGE {
            C_UGT
        } else if rel == C_OGE {
            C_OGT
        } else {
            rel
        };
    }

    // For header parameter `pv` of body `u` whose back edge passes `a`: the lane operation (`vfn`: SIMD_MIN,
    // SIMD_MAX) when `a` is a call of C `fmin` or `fmax` of `pv` and another value of its type, which only it
    // reads, as `pv`; 0 when not.
    fn call_red(self: &mut Self, b: &Body, ptr: u32, u: u32, pv: Value, a: u32) u8 {
        let t = b.insts[a as usize];
        if t.op != O_CALL || t.a as usize >= self.vfn.len() || t.aux != 2 || !is_float(t.ty) || !self.lane_size(
            t.ty,
            ptr,
        ) {
            return 0;
        }
        let f = self.vfn[t.a as usize];
        let x = b.pool[t.c as usize];
        let y = b.pool[t.c as usize + 1];
        if f != core::SIMD_MIN && f != core::SIMD_MAX || x == pv == (y == pv) || b.type_of(x) != t.ty || b.type_of(y) != t.ty || self.reads(
            b,
            u,
            pv,
        ) != 1 || self.reads(b, u, a) != 1 {
            return 0;
        }
        return f;
    }

    // For header parameter `pv` of body `u` whose back edge passes select `a`: SIMD_MAXIMUM when `a` is
    // std's `f32::maximum` (or f64) of `pv` and a value `x`, SIMD_MINIMUM when `minimum`, 0 otherwise:
    // `r = y != y ? q : x != x ? q : x == y ? (and of the bits of x and y) : x > y ? x : y` with `q = x + y`
    // (`or` and `<` for the minimum), the operands in either order. Each of its parts but the sum only the
    // next one reads, the sum the two selects, `pv` only the parts, which become VK_RCMP.
    fn ieee_red(self: &mut Self, b: &Body, ptr: u32, u: u32, pv: Value, a: u32) u8 {
        let t = b.insts[a as usize];
        if !self.vfloat || !is_float(t.ty) || !self.lane_size(t.ty, ptr) || !self.in_body(b, u, t.a) || !self.in_body(
            b,
            u,
            t.b,
        ) || !self.in_body(b, u, t.c) {
            return 0;
        }
        let q = b.insts[t.b as usize];
        let r = b.insts[t.c as usize];
        if q.op != O_FADD || r.op != O_SELECT || r.b != t.b || !self.in_body(b, u, r.a) || !self.in_body(b, u, r.c) {
            return 0;
        }
        let (x, y) = (q.a, q.b);
        let c2 = b.insts[t.a as usize];
        let c1 = b.insts[r.a as usize];
        let k = b.insts[r.c as usize];
        let nan = c2.op == O_FCMP && c2.aux == C_UNE && c2.a == c2.b && c1.op == O_FCMP && c1.aux == C_UNE && c1.a == c1.b;
        if !nan || !(c1.a == x && c2.a == y || c1.a == y && c2.a == x) || x == y || !(x == pv || y == pv) || k.op != O_SELECT || !self.in_body(
            b,
            u,
            k.a,
        ) || !self.in_body(b, u, k.b) || !self.in_body(b, u, k.c) {
            return 0;
        }
        let ce = b.insts[k.a as usize];
        let e = b.insts[k.b as usize];
        let m = b.insts[k.c as usize];
        if ce.op != O_FCMP || ce.aux != C_OEQ || !of_pair(ce, x, y) || e.op != O_BITCAST || !self.in_body(b, u, e.a) || m.op != O_SELECT || !of_pair(
            m,
            x,
            y,
        ) || !self.in_body(b, u, m.a) {
            return 0;
        }
        let w = b.insts[e.a as usize];
        let cg = b.insts[m.a as usize];
        if w.op != O_AND && w.op != O_OR || !self.in_body(b, u, w.a) || !self.in_body(b, u, w.b) || cg.op != O_FCMP || cg.aux != C_OGT && cg.aux != C_OLT || !of_pair(
            cg,
            x,
            y,
        ) {
            return 0;
        }
        let (wa, wb) = (b.insts[w.a as usize], b.insts[w.b as usize]);
        if wa.op != O_BITCAST || wb.op != O_BITCAST || !(wa.a == x && wb.a == y || wa.a == y && wb.a == x) {
            return 0;
        }
        // `x > y ? x : y` is the maximum, as `x < y ? y : x`; of equal values the maximum is the `and` of
        // the bits (+0.0 above -0.0).
        let max = cg.aux == C_OGT == (m.b == cg.a);
        if max != (w.op == O_AND) {
            return 0;
        }
        let parts = [t.a, t.b, t.c, r.a, r.c, k.a, k.b, k.c, e.a, w.a, w.b, m.a];
        for j in 0usize..12 {
            if self.reads(b, u, parts[j]) != ast::pick(j == 1, 2u32, 1) {
                return 0;
            }
        }
        // `pv` in the sum, the comparisons (twice in its own), the select, the bit cast.
        if self.reads(b, u, pv) != 7 || self.reads(b, u, a) != 1 {
            return 0;
        }
        let ub = b.blocks[u as usize];
        for j in 0usize..12 {
            self.vk[(parts[j] - ub.start) as usize] = VK_RCMP;
        }
        return ast::pick(max, core::SIMD_MAXIMUM, core::SIMD_MINIMUM);
    }

    // For header parameter `pv` of body `u` whose back edge passes select `a`: SIMD_MIN when `a` is the
    // minimumNumber of `pv` and a lane value `x` that a loop writes as `x < pv || x == pv && x is negative`
    // (`x.is_sign_negative()`), SIMD_MAX for `x > pv || x == pv && x is not negative`; 0 otherwise. As
    // `select(x < pv, x, select(x == pv, select(sign test, x or pv, pv or x), pv))`, the comparisons'
    // operands in either order, the sign test any form `sign_test` reads. A NaN `x` takes nothing and an equal
    // zero of the other sign the negative one (the positive one): the lanes' own extremes then combine in
    // any order (SIMD_MIN of IEEE 754-2019 minimumNumber, -0 below +0). Each part only the next one reads
    // (the sign test the other extreme's too); they become VK_RCMP.
    fn num_red(self: &mut Self, b: &Body, ptr: u32, u: u32, pv: Value, a: u32) u8 {
        let t = b.insts[a as usize];
        let x = t.b;
        if self.vminnum == 0 || !self.vfloat || !is_float(t.ty) || !self.lane_size(t.ty, ptr) || x == pv || !self.in_body(
            b,
            u,
            t.a,
        ) || !self.in_body(b, u, t.c) {
            return 0;
        }
        let c1 = b.insts[t.a as usize];
        let s2 = b.insts[t.c as usize];
        if c1.op != O_FCMP || !of_pair(c1, x, pv) || s2.op != O_SELECT || s2.c != pv || !self.in_body(b, u, s2.a) || !self.in_body(
            b,
            u,
            s2.b,
        ) {
            return 0;
        }
        // `x < pv` or `x > pv`.
        let rel = ast::pick(
            c1.a == x,
            c1.aux,
            ast::pick(c1.aux == C_OLT, C_OGT, ast::pick(c1.aux == C_OGT, C_OLT, 0u16)),
        );
        let c2 = b.insts[s2.a as usize];
        let s3 = b.insts[s2.b as usize];
        if rel != C_OLT && rel != C_OGT || c2.op != O_FCMP || c2.aux != C_OEQ || !of_pair(c2, x, pv) || s3.op != O_SELECT || !of_pair(
            s3,
            x,
            pv,
        ) || !self.in_body(b, u, s3.a) {
            return 0;
        }
        // The sign test: whether it holds when `x` is negative.
        let (sx, neg) = sign_test(b, s3.a);
        if sx != x {
            return 0;
        }
        // The minimum takes `x` on a negative zero, the maximum on a positive one.
        let min = rel == C_OLT;
        if neg == min != (s3.b == x) {
            return 0;
        }
        let parts = [t.a, t.c, s2.a, s2.b];
        for j in 0usize..4 {
            if self.reads(b, u, parts[j]) != 1 {
                return 0;
            }
        }
        // `pv` in the two comparisons and the two selects.
        if self.reads(b, u, pv) != 4 || self.reads(b, u, a) != 1 || !self.in_body(b, u, s3.a) {
            return 0;
        }
        let ub = b.blocks[u as usize];
        for j in 0usize..4 {
            self.vk[(parts[j] - ub.start) as usize] = VK_RCMP;
        }
        // The sign test the other extreme's chain may share stays a lane mask then.
        if self.reads(b, u, s3.a) == 1 {
            self.vk[(s3.a - ub.start) as usize] = VK_RCMP;
        }
        return ast::pick(min, core::SIMD_MIN, core::SIMD_MAX);
    }

    // The modulo accumulators the vector loop of body `u`, `nv` copies, carries in its parameters (`vcar`):
    // the accesses through a VK_MADDR address whose copies cover all `K` lanes from a multiple of `K` (each
    // copy reads and writes the same elements every iteration), through a slot's address that only accesses
    // and offsets read (`slot_private`: nothing else reaches its bytes), all of one type at one offset, and
    // the slot accessed no other way in the body. None with an early exit, an overlapping last iteration,
    // counting down or scalar copies.
    fn carry(self: &mut Self, b: &Body, u: u32, nv: u32) {
        self.vcar.truncate(0);
        if self.vone || self.vexit || self.vtail || self.vrev || self.vmodk != self.vlanes * nv {
            return;
        }
        let ub = b.blocks[u as usize];
        let mut bases = Vector::<Value>::new();
        for i in ub.start..ub.start + ub.len - 1 {
            let t = b.insts[i as usize];
            if t.op != O_LOAD && t.op != O_STORE || (t.a & (VPARAM | VFLAG)) != 0 || t.a == VNONE {
                continue;
            }
            let root = slot_root(b, t.a);
            if root == VNONE {
                continue;
            }
            let ty = if t.op == O_LOAD {
                t.ty
            } else {
                b.type_of(t.b)
            };
            let a = b.insts[t.a as usize];
            let whole = self.kind(b, u, t.a) == VK_MADDR && a.a == root && mod_k(b, b.insts[a.b as usize]) == self.vlanes * nv && scale_of(
                a,
            ) == type_bytes(ty, 8) && (t.aux & MEM_VOLATILE) == 0;
            let g = self.car_of(t.a, t.c);
            if !whole || g == NONE && bases.contains(&root) || g != NONE && self.car_ty(b, u, t.a) != ty {
                self.vcar.truncate(0);
                return;
            }
            if g == NONE {
                if !slot_private(b, root) {
                    self.vcar.truncate(0);
                    return;
                }
                bases.push(root);
                self.vcar.push((t.a, t.c, t.aux));
            }
        }
    }

    // The carried accumulator (`vcar`) of address `a` at offset `off`, NONE when none.
    const fn car_of(self: &Self, a: Value, off: u32) u32 {
        for g in 0..self.vcar.len() {
            if self.vcar[g].0 == a && self.vcar[g].1 == off {
                return g as u32;
            }
        }
        return NONE;
    }

    // The type of the first access of body `u` through address `a`.
    const fn car_ty(self: &Self, b: &Body, u: u32, a: Value) u8 {
        let ub = b.blocks[u as usize];
        for i in ub.start..ub.start + ub.len - 1 {
            let t = b.insts[i as usize];
            if t.op == O_LOAD && t.a == a {
                return t.ty;
            }
            if t.op == O_STORE && t.a == a {
                return b.type_of(t.b);
            }
        }
        return T_NONE;
    }

    // A carried accumulator's slot address and element type, from its address `a` in body `u`.
    const fn car_at(self: &Self, b: &Body, u: u32, a: Value) (Value, u8) {
        return (b.insts[a as usize].a, self.car_ty(b, u, a));
    }

    // The argument of call reduction update `i` (`call_red`, or the operand of the sum of `ieee_red`'s)
    // that is not its accumulator.
    const fn call_other(self: &Self, b: &Body, i: u32) Value {
        let t = b.insts[i as usize];
        if t.op == O_SELECT && is_op(b, t.b, O_FADD) {
            let q = b.insts[t.b as usize];
            return ast::pick(self.vred.contains(&q.a), q.b, q.a);
        }
        // `num_red`'s: the value its first select takes.
        if t.op == O_SELECT {
            return t.b;
        }
        let x = b.pool[t.c as usize];
        return if self.vred.contains(&x) {
            b.pool[t.c as usize + 1]
        } else {
            x
        };
    }

    // For header parameter `pv` of body `u` whose back edge passes select `a`: the update the select takes on
    // one side, `pv` on the other, when that update is an integer or reassociated float reduction's
    // operation (`vplan`) of `pv` and another value that only the select reads, on a condition of the body;
    // VNONE when not. `s = if c { s + x } else { s }` sums `x` where `c` holds: `s + select(c, x, 0)`.
    fn cond_red(self: &mut Self, b: &Body, ptr: u32, fmath: u8, u: u32, pv: Value, a: u32) Value {
        let s = b.insts[a as usize];
        let w = ast::pick(s.b == pv, s.c, s.b);
        if !self.in_body(b, u, s.a) || s.b == pv == (s.c == pv) || !self.in_body(b, u, w) {
            return VNONE;
        }
        let t = b.insts[w as usize];
        let ty = s.ty;
        let int_op = t.op == O_ADD || t.op == O_SUB && t.a == pv || t.op == O_AND || t.op == O_OR || t.op == O_XOR || t.op == O_MUL && type_bytes(
            ty,
            ptr,
        ) < 8;
        let f_op = (t.op == O_FADD || t.op == O_FMUL) && (fmath & FM_ASSOC) != 0;
        if !(is_int(ty) && ty != T_I128 && int_op || is_float(ty) && f_op) || t.ty != ty || t.a == pv == (t.b == pv) || self.reads(
            b,
            u,
            pv,
        ) != 2 || self.reads(b, u, w) != 1 || self.reads(b, u, a) != 1 || !self.lane_size(ty, ptr) {
            return VNONE;
        }
        return w;
    }

    // For header parameter `pv` (the `k`th of loop body `u`'s header, preheader `p`) whose back edge passes
    // select `a`: O_OR for `pv ? pv : x`, O_AND for `pv ? x : pv`, when `pv` is a flag that starts at 0 or 1
    // and `x` a comparison of the body, which only the select reads besides; 0 when not.
    fn bool_red(self: &mut Self, b: &Body, ptr: u32, p: u32, u: u32, k: u32, pv: Value, a: u32) u8 {
        let s = b.insts[a as usize];
        let x = ast::pick(s.b == pv, s.c, s.b);
        if s.ty != T_I8 || s.a != pv || s.b == pv == (s.c == pv) || !self.in_body(b, u, x) || self.reads(b, u, pv) != 2 || self.reads(
            b,
            u,
            a,
        ) != 1 || !self.lane_size(T_I8, ptr) {
            return 0;
        }
        let op = b.insts[x as usize].op;
        let init = b.edge_arg(term(b, p).a, k);
        if op != O_ICMP && op != O_FCMP && op != O_AND && op != O_OR && op != O_XOR || !is_const(b, init) || (raw_const(
            b,
            init,
        ) & 0xFF) > 1 {
            return 0;
        }
        return ast::pick(s.b == pv, O_OR, O_AND);
    }

    // Whether header parameter `pv` of body `u` whose back edge passes select `a` is a last-match carried
    // select (`if c { acc = x }`): unsigned counting-up loop without early exit, `pv` read by `a` alone,
    // `a` selecting between `pv` and `x` on an in-body mask `c`. Recorded in `vlmp`/`vlma`/`vlminv`.
    fn last_match(self: &mut Self, b: &Body, ptr: u32, u: u32, pv: Value, a: u32) bool {
        let s = b.insts[a as usize];
        let ty = s.ty;
        if self.vrev || self.vexit || self.vsigned || s.b == pv == (s.c == pv) || !self.in_body(b, u, s.a) {
            return false;
        }
        if !(is_int(ty) && ty != T_I128 || is_float(ty)) || !self.lane_size(ty, ptr) || !self.lane_size(
            b.type_of(self.viv),
            ptr,
        ) {
            return false;
        }
        if self.reads(b, u, pv) != 1 || self.reads(b, u, a) != 1 {
            return false;
        }
        self.vlmp.push(pv);
        self.vlma.push(a);
        self.vlminv.push(s.b == pv);
        return true;
    }

    // The comparison flag reduction update `i` (`bool_red`) takes.
    const fn bool_other(self: &Self, b: &Body, i: u32) Value {
        let t = b.insts[i as usize];
        return ast::pick(t.b == t.a, t.c, t.b);
    }

    // The operand of conditional reduction update `i` (`cond_red`) that is not its accumulator.
    fn cond_other(self: &Self, b: &Body, i: u32) Value {
        let w = b.insts[self.vcw[self.red_of(i) as usize] as usize];
        return ast::pick(w.a == self.vred[self.red_of(i) as usize], w.b, w.a);
    }

    // The operation of reduction `r`: its update's, or for a conditional one (`cond_red`) the update's the
    // select takes; an integer difference's lanes, which hold the sums taken away less, add.
    const fn red_op(self: &Self, b: &Body, r: u32) u8 {
        if self.vbo[r as usize] != 0 {
            return self.vbo[r as usize];
        }
        let w = self.vcw[r as usize];
        let op = b.insts[ast::pick(w == VNONE, self.vrup[r as usize], w) as usize].op;
        return ast::pick(op == O_SUB, O_ADD, op);
    }

    // The reduction of header parameter `pv`.
    // Whether header parameter `pv`, whose next value is select `a`, is one of a pair (`vam`, `vak`,
    // `vapr`, recorded here): a value that takes `x` where `x REL value` (strict; of floats an ordered
    // comparison, which a NaN fails) and an index that takes the counter (of its type) on the same
    // condition, each read by its select alone (the value by the comparison too), the comparison by the two
    // selects. Of a loop counting up through its header without an early exit.
    fn arg_pair(self: &mut Self, b: &Body, ptr: u32, p: u32, u: u32, hb: Block, e: u32, pv: Value, a: u32) bool {
        let s = b.insts[a as usize];
        if self.vrev || self.vexit || !self.in_body(b, u, s.a) {
            return false;
        }
        let c = b.insts[s.a as usize];
        if c.op != O_ICMP && c.op != O_FCMP {
            return false;
        }
        let inv = s.b == pv;
        if inv && (c.op != O_ICMP || s.c == pv) || !inv && s.c != pv {
            return false;
        }
        let mut pm = VNONE;
        let mut pk = VNONE;
        let mut am = VNONE;
        let mut ak = VNONE;
        for j in 0..hb.param_len as u32 {
            let pj = VPARAM | hb.param_start + j;
            let aj = b.edge_arg(e, j);
            if !self.in_body(b, u, aj) {
                continue;
            }
            let sj = b.insts[aj as usize];
            if sj.op != O_SELECT || sj.a != s.a {
                continue;
            }
            let (old_v, new_v) = ast::pick(inv, (sj.b, sj.c), (sj.c, sj.b));
            if old_v != pj {
                continue;
            }
            if new_v == self.viv && b.params[(pj & ~VPARAM) as usize] == b.type_of(self.viv) {
                pk = pj;
                ak = aj;
            } else if c.a == new_v && c.b == pj || c.a == pj && c.b == new_v {
                pm = pj;
                am = aj;
            }
        }
        if pm == VNONE || pk == VNONE || pm != pv && pk != pv {
            return false;
        }
        let ty = b.params[(pm & ~VPARAM) as usize];
        let mut rel = c.aux;
        if inv {
            rel = opposite(rel);
        }
        if c.a == pm && c.op == O_FCMP {
            if rel < C_OLT || rel > C_OGE {
                return false;
            }
            rel ^= 2;
        } else if c.a == pm {
            rel = mirror(rel);
        }
        let strict = c.op == O_ICMP && (rel == C_SLT || rel == C_SGT || rel == C_ULT || rel == C_UGT) || c.op == O_FCMP && (rel == C_OLT || rel == C_OGT);
        let non_strict = c.op == O_ICMP && (rel == C_SLE || rel == C_SGE || rel == C_ULE || rel == C_UGE) || c.op == O_FCMP && (rel == C_OLE || rel == C_OGE);
        if !strict && !non_strict || !(is_int(ty) && ty != T_I128 || is_float(ty)) || !self.lane_size(ty, ptr) || !self.lane_size(
            b.type_of(self.viv),
            ptr,
        ) {
            return false;
        }
        // Last-wins (`<=`/`>=`) ties keep the highest index; sound when `init_k <= init_i` so an untouched
        // lane's initial index never outranks an updated lane.
        if non_strict {
            let tp = term(b, p);
            if tp.op != O_JMP {
                return false;
            }
            let init_k = b.edge_arg(tp.a, (pk & ~VPARAM) - hb.param_start);
            let init_i = b.edge_arg(tp.a, (self.viv & ~VPARAM) - hb.param_start);
            if !is_const(b, init_k) || !is_const(b, init_i) {
                return false;
            }
            let bits = type_bits(b.type_of(self.viv), ptr);
            let kv = raw_const(b, init_k) & mask_of(bits);
            let iv = raw_const(b, init_i) & mask_of(bits);
            if self.vsigned && sign_extend(kv, bits) > sign_extend(iv, bits) || !self.vsigned && kv > iv {
                return false;
            }
        }
        if self.reads(b, u, pm) != 2 || self.reads(b, u, pk) != 1 || self.reads(b, u, s.a) != 2 || self.reads(b, u, am) != 1 || self.reads(
            b,
            u,
            ak,
        ) != 1 {
            return false;
        }
        self.vam.push(pm);
        self.vak.push(pk);
        self.vapr.push(rel);
        self.vapl.push(non_strict);
        return true;
    }

    // At the vector loop's exit (its parameters from `xps`, `nv` copies a reduction), the result for `pv`,
    // one of a pair (`arg_pair`): of every lane of every copy, the value its relation prefers, of equal
    // values the one with the lowest index, the first iteration's (each lane keeps its first). Both results
    // once per pair (`vares`).
    fn arg_exit(self: &mut Self, b: &mut Body, pv: Value, xps: u32, nv: u32, l: u32) Value {
        let mut y: usize = 0;
        while self.vam[y] != pv && self.vak[y] != pv {
            y += 1;
        }
        if self.vares.len() < 2 * self.vam.len() {
            fill(&mut self.vares, 2 * self.vam.len(), VNONE);
        }
        if self.vares[2 * y] == VNONE {
            let rm = self.red_param(self.vam[y]);
            let rk = self.red_param(self.vak[y]);
            let mt = b.params[(self.vam[y] & ~VPARAM) as usize];
            let kt = b.params[(self.vak[y] & ~VPARAM) as usize];
            let rel = self.vapr[y];
            let fp = is_float(mt);
            let mut bm = VNONE;
            let mut bk = VNONE;
            for c in 0..nv {
                for j in 0..self.vlanes {
                    let xm = self.vi(
                        b,
                        Inst {
                            op: O_VEXTRACT,
                            ty: mt,
                            aux: j as u16,
                            a: VPARAM | xps + rm * nv + c,
                            b: VNONE,
                            c: VNONE,
                        },
                        l,
                    );
                    let xk = self.vi(
                        b,
                        Inst {
                            op: O_VEXTRACT,
                            ty: kt,
                            aux: j as u16,
                            a: VPARAM | xps + rk * nv + c,
                            b: VNONE,
                            c: VNONE,
                        },
                        l,
                    );
                    if bm == VNONE {
                        bm = xm;
                        bk = xk;
                        continue;
                    }
                    let cop = ast::pick(fp, O_FCMP, O_ICMP);
                    let brel = if rel == C_SLE {
                        C_SLT
                    } else if rel == C_SGE {
                        C_SGT
                    } else if rel == C_ULE {
                        C_ULT
                    } else if rel == C_UGE {
                        C_UGT
                    } else if rel == C_OLE {
                        C_OLT
                    } else if rel == C_OGE {
                        C_OGT
                    } else {
                        rel
                    };
                    let better = self.vi(b, Inst { op: cop, ty: T_I8, aux: brel, a: xm, b: bm, c: 0 }, l);
                    let same = self.vi(
                        b,
                        Inst { op: cop, ty: T_I8, aux: ast::pick(fp, C_OEQ, C_EQ), a: xm, b: bm, c: 0 },
                        l,
                    );
                    let tie_cond = if self.vapl[y] {
                        ast::pick(self.vsigned, C_SGT, C_UGT)
                    } else {
                        ast::pick(self.vsigned, C_SLT, C_ULT)
                    };
                    let first = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: tie_cond, a: xk, b: bk, c: 0 }, l);
                    let tie = self.vi(b, Inst { op: O_AND, ty: T_I8, aux: 0, a: same, b: first, c: 0 }, l);
                    let take = self.vi(b, Inst { op: O_OR, ty: T_I8, aux: 0, a: better, b: tie, c: 0 }, l);
                    bm = self.vi(b, Inst { op: O_SELECT, ty: mt, aux: 0, a: take, b: xm, c: bm }, l);
                    bk = self.vi(b, Inst { op: O_SELECT, ty: kt, aux: 0, a: take, b: xk, c: bk }, l);
                }
            }
            self.vares[2 * y] = bm;
            self.vares[2 * y + 1] = bk;
        }
        return self.vares[2 * y + ast::pick(self.vak[y] == pv, 1usize, 0)];
    }

    fn red_param(self: &Self, pv: Value) u32 {
        for r in 0..self.vred.len() {
            if self.vred[r] == pv {
                return r as u32;
            }
        }
        assert(false, "loops: a header parameter that is no reduction");
        return 0;
    }

    // ---- Rotation ----

    // The block loop `h` (its blocks in `lblocks`) runs its body from, and whether the header's edge is
    // the only edge into that block, when the loop rotates: the header holds at most `max` duplicable
    // instructions and ends in a branch whose one side enters that block and whose other side leaves the
    // loop. (NONE, false) when not.
    fn rotatable(self: &mut Self, b: &Body, h: u32, max: u32, no_call: bool) (u32, bool) {
        let hb = b.blocks[h as usize];
        let t = term(b, h);
        if t.op != O_BR || hb.len - 1 > max {
            return (NONE, false);
        }
        for i in hb.start..hb.start + hb.len - 1 {
            let op = b.insts[i as usize].op;
            if op == O_ASM || op == O_VASTART || op == O_VAEND || op == O_VAARG || no_call && (op == O_CALL || op == O_CALLIND || op == O_SYS) {
                return (NONE, false);
            }
        }
        let x = b.edge_target(t.b);
        let y = b.edge_target(t.c);
        if self.inl[x as usize] == self.inl[y as usize] {
            return (NONE, false);
        }
        let body = ast::pick(self.inl[x as usize], x, y);
        if body == h {
            return (NONE, false);
        }
        // Whether the header's edge is the only one into the body: of the blocks that may have one
        // (`close_preds`), of every block for a body after the index.
        let mut n: u32 = 0;
        if body < self.xnb {
            self.close_preds(body, b.blocks.len());
            for q in 0..self.xscan.len() {
                let k = self.xscan[q];
                if q != 0 && self.xscan[q - 1] == k {
                    continue;
                }
                b.succ_edges(term(b, k), &mut self.edges);
                for e in 0..self.edges.len() {
                    n += (b.edge_target(self.edges[e]) == body) as u32;
                }
            }
            return (body, n == 1);
        }
        for k in 0..b.blocks.len() {
            b.succ_edges(term(b, k as u32), &mut self.edges);
            for e in 0..self.edges.len() {
                n += (b.edge_target(self.edges[e]) == body) as u32;
            }
        }
        return (body, n == 1);
    }

    // Rotate loop `h` (closed: its values leave through edges) whose body starts at block `body` (`single`:
    // whether `h -> body` is the only edge into `body`): the body (or a 1-jump entry block before `body`
    // when `!single` and the body uses header values) takes the header's values it uses as new parameters,
    // the header passes them, and a copy of the header that passes its own copies of them takes every back
    // edge of the loop.
    fn rotate_loop(self: &mut Self, b: &mut Body, h: u32, body: u32, single: bool) {
        let hb = b.blocks[h as usize];
        // The header's values the other loop blocks use, in first-use order.
        self.hvals.truncate(0);
        fill(&mut self.hp, hb.param_len as usize, NONE);
        fill(&mut self.hi, hb.len as usize, NONE);
        fill(&mut self.hf, hb.len as usize, NONE);
        for j in 0..self.lblocks.len() {
            let k = self.lblocks[j];
            if k == h {
                continue;
            }
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len {
                self.outside_uses(b, b.insts[i as usize]);
                for q in 0..self.uses.len() {
                    let v = self.uses[q];
                    if self.of_header(b, h, v) && self.hix(b, h, v) == NONE {
                        self.set_hix(b, h, v, self.hvals.len() as u32);
                        self.hvals.push(v);
                    }
                }
            }
        }
        self.ebody = body;
        if self.hvals.len() != 0 {
            let bb = b.blocks[body as usize];
            if single {
                // The body's parameters: its own, then the header's values.
                self.bold = bb.param_start;
                self.blen = bb.param_len;
                self.bnew = b.params.len() as u32;
                for q in 0..bb.param_len as u32 {
                    let pt = b.params[(bb.param_start + q) as usize];
                    b.params.push(pt);
                }
                for j in 0..self.hvals.len() {
                    let ty = b.type_of(self.hvals[j]);
                    b.params.push(ty);
                }
                let nbp = self.blen + self.hvals.len() as u32;
                b.blocks.index_mut(body as usize).param_start = self.bnew;
                b.blocks.index_mut(body as usize).param_len = nbp as u16;
                for _ in 0..nbp {
                    self.powner.push(body);
                }
            } else {
                // `body` has other predecessors inside the loop (e.g. an inner loop header): insert a
                // dominating entry block carrying `body`'s original arguments plus `hvals` and jumping
                // to `body`.
                let eb = b.blocks.len() as u32;
                let eps = b.params.len() as u32;
                for q in 0..bb.param_len as u32 {
                    let pt = b.params[(bb.param_start + q) as usize];
                    b.params.push(pt);
                }
                for j in 0..self.hvals.len() {
                    let ty = b.type_of(self.hvals[j]);
                    b.params.push(ty);
                }
                self.args.truncate(0);
                for q in 0..bb.param_len as u32 {
                    self.args.push(VPARAM | eps + q);
                }
                let e = b.edge(body, &self.args);
                let eis = b.insts.len() as u32;
                b.insts.push(Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e, b: 0, c: 0 });
                let l0 = b.locs[bb.start as usize];
                b.locs.push(l0);
                if b.inl.len() != 0 {
                    let s0 = b.inl[bb.start as usize];
                    b.inl.push(s0);
                }
                let nbp = bb.param_len as u32 + self.hvals.len() as u32;
                b.blocks.push(Block { start: eis, len: 1, param_start: eps, param_len: nbp as u16, flags: 0 });
                push_count(b, h);
                self.owner.push(eb);
                for _ in 0..nbp {
                    self.powner.push(eb);
                }
                self.inl.push(false);
                self.proxy.push(self.proxy[h as usize]);
                self.bold = 0;
                self.blen = 0;
                self.bnew = eps + bb.param_len as u32;
                self.ebody = eb;
            }
            // The other loop blocks read them.
            for j in 0..self.lblocks.len() {
                let k = self.lblocks[j];
                if k == h {
                    continue;
                }
                let bk = b.blocks[k as usize];
                for i in bk.start..bk.start + bk.len {
                    let t = self.renamed(b, b.insts[i as usize], h);
                    b.insts[i as usize] = t;
                }
            }
        }
        // The header's copy: its parameters, instructions and branch, the copy's values.
        let copy = b.blocks.len() as u32;
        self.cps = b.params.len() as u32;
        self.cis = b.insts.len() as u32;
        for q in 0..hb.param_len as u32 {
            let pt = b.params[(hb.param_start + q) as usize];
            b.params.push(pt);
        }
        for i in hb.start..hb.start + hb.len {
            let t0 = b.insts[i as usize];
            let t = self.header_copy(b, t0, h, body, true);
            b.insts.push(t);
            let l = b.locs[i as usize];
            b.locs.push(l);
            if b.inl.len() != 0 {
                let s = b.inl[i as usize];
                b.inl.push(s);
            }
        }
        b.blocks.push(
            Block { start: self.cis, len: hb.len, param_start: self.cps, param_len: hb.param_len, flags: hb.flags },
        );
        push_count(b, h);
        for _ in 0..hb.len {
            self.owner.push(copy);
        }
        for _ in 0..hb.param_len {
            self.powner.push(copy);
        }
        self.inl.push(false);
        self.proxy.push(self.proxy[h as usize]);
        // The header passes its own values into the body.
        let ht = b.insts[(hb.start + hb.len - 1) as usize];
        let nt = self.header_copy(b, ht, h, body, false);
        b.insts[(hb.start + hb.len - 1) as usize] = nt;
        // Every back edge of the loop enters the copy.
        for j in 0..self.lblocks.len() {
            let k = self.lblocks[j];
            if k == h {
                continue;
            }
            b.succ_edges(term(b, k), &mut self.edges);
            for e in 0..self.edges.len() {
                if b.edge_target(self.edges[e]) == h {
                    b.pool[self.edges[e] as usize] = copy;
                }
            }
        }
    }

    // Whether `v` is a parameter, instruction or flag of header `h`.
    const fn of_header(self: &Self, b: &Body, h: u32, v: Value) bool {
        let hb = b.blocks[h as usize];
        if v == VNONE {
            return false;
        }
        if (v & VPARAM) != 0 {
            let q = v & ~VPARAM;
            return q >= hb.param_start && q < hb.param_start + hb.param_len as u32;
        }
        let i = v & ~VFLAG;
        return i >= hb.start && i < hb.start + hb.len;
    }

    // The index of header `h`'s value `v` in `hvals` (NONE: none).
    const fn hix(self: &Self, b: &Body, h: u32, v: Value) u32 {
        let hb = b.blocks[h as usize];
        if (v & VPARAM) != 0 {
            return self.hp[((v & ~VPARAM) - hb.param_start) as usize];
        }
        if (v & VFLAG) != 0 {
            return self.hf[((v & ~VFLAG) - hb.start) as usize];
        }
        return self.hi[(v - hb.start) as usize];
    }

    const fn set_hix(self: &mut Self, b: &Body, h: u32, v: Value, x: u32) {
        let hb = b.blocks[h as usize];
        if (v & VPARAM) != 0 {
            self.hp[((v & ~VPARAM) - hb.param_start) as usize] = x;
        } else if (v & VFLAG) != 0 {
            self.hf[((v & ~VFLAG) - hb.start) as usize] = x;
        } else {
            self.hi[(v - hb.start) as usize] = x;
        }
    }

    // `v` as the loop's blocks past header `h` read it after rotation: a body parameter's new number, a
    // header value's body parameter.
    const fn rn(self: &Self, b: &Body, h: u32, v: Value) Value {
        if v == VNONE {
            return v;
        }
        if (v & VPARAM) != 0 {
            let q = v & ~VPARAM;
            if q >= self.bold && q < self.bold + self.blen {
                return VPARAM | self.bnew + q - self.bold;
            }
        }
        if self.of_header(b, h, v) {
            return VPARAM | self.bnew + self.blen + self.hix(b, h, v);
        }
        return v;
    }

    // `v` of header `h` in the header's copy (`cps`, `cis`); any other as it is.
    const fn hc(self: &Self, b: &Body, h: u32, v: Value) Value {
        if !self.of_header(b, h, v) {
            return v;
        }
        let hb = b.blocks[h as usize];
        if (v & VPARAM) != 0 {
            return VPARAM | self.cps + (v & ~VPARAM) - hb.param_start;
        }
        return self.cis + (v & ~VFLAG) - hb.start | v & VFLAG;
    }

    // Rewrite instruction `t0`'s operands, value lists, and edges under `mode`:
    // 0: `rn(b, p0, v)`, 1: `landed(v, p0)`, 2: `cv(v)` (unroll/peel `p0 -> p1`),
    // 3: land edges (`p0 -> p1`) only, 4: header copy (`hc` + `header_edge` copy), 5: header edges only.
    const fn rw_val(self: &Self, b: &Body, mode: u8, p0: u32, v: Value) Value {
        if mode == 0 {
            return self.rn(b, p0, v);
        }
        if mode == 1 {
            return self.landed(v, p0);
        }
        if mode == 4 {
            return self.hc(b, p0, v);
        }
        return self.cv(v);
    }

    fn rw_list(self: &Self, b: &mut Body, mode: u8, at: u32, n: u32, p0: u32) u32 {
        if mode < 2 {
            let mut any = false;
            for q in 0..n {
                let v = b.pool[(at + q) as usize];
                any = any || self.rw_val(b, mode, p0, v) != v;
            }
            if !any {
                return at;
            }
        }
        let out = b.pool.len() as u32;
        for q in 0..n {
            let v = self.rw_val(b, mode, p0, b.pool[(at + q) as usize]);
            b.pool.push(v);
        }
        return out;
    }

    fn rw_edge(self: &mut Self, b: &mut Body, mode: u8, e: u32, p0: u32, p1: u32) u32 {
        if mode < 2 {
            let mut any = false;
            for q in 0..b.edge_nargs(e) {
                let v = b.edge_arg(e, q);
                any = any || self.rw_val(b, mode, p0, v) != v;
            }
            if !any {
                return e;
            }
            self.args.truncate(0);
            for q in 0..b.edge_nargs(e) {
                let v = self.rw_val(b, mode, p0, b.edge_arg(e, q));
                self.args.push(v);
            }
            return b.edge(b.edge_target(e), &self.args);
        }
        if mode == 3 {
            return self.land_edge(b, e, p0, p1);
        }
        if mode >= 4 {
            return self.header_edge(b, e, p0, p1, mode == 4);
        }
        return self.copy_edge(b, e, p0, p1);
    }

    fn rw_inst(self: &mut Self, b: &mut Body, t0: Inst, mode: u8, p0: u32, p1: u32) Inst {
        let mut t = t0;
        let f = op_form(t.op);
        if mode != 3 && mode != 5 {
            if lv::operand_a(f) {
                t.a = self.rw_val(b, mode, p0, t.a);
            }
            if lv::operand_b(f) {
                t.b = self.rw_val(b, mode, p0, t.b);
            }
            if lv::operand_c(f) {
                t.c = self.rw_val(b, mode, p0, t.c);
            }
            if f == F_CALL || f == F_CALLIND {
                t.c = self.rw_list(b, mode, t.c, t.aux, p0);
            } else if f == F_VOP || f == F_ASM {
                t.a = self.rw_list(b, mode, t.a, t.b, p0);
            }
        }
        if mode >= 4 {
            if f == F_BR {
                t.b = self.rw_edge(b, mode, t.b, p0, p1);
                t.c = self.rw_edge(b, mode, t.c, p0, p1);
            }
            return t;
        }
        if f == F_JMP {
            t.a = self.rw_edge(b, mode, t.a, p0, p1);
        } else if f == F_BR {
            t.b = self.rw_edge(b, mode, t.b, p0, p1);
            t.c = self.rw_edge(b, mode, t.c, p0, p1);
        } else if f == F_SWITCH {
            let at = b.pool.len() as u32;
            for _ in 0..t.aux as u32 + 1 {
                b.pool.push(0);
            }
            for k in 0..t.aux as u32 + 1 {
                let e0 = b.pool[(t.c + k) as usize];
                let e = self.rw_edge(b, mode, e0, p0, p1);
                b.pool[(at + k) as usize] = e;
            }
            t.c = at;
        }
        return t;
    }

    // Instruction `t0` of a loop block past header `h`, its values `rn`'s: operands, value lists and
    // edges' arguments, the lists and edges new when one changes.
    fn renamed(self: &mut Self, b: &mut Body, t0: Inst, h: u32) Inst {
        return self.rw_inst(b, t0, 0, h, 0);
    }

    // Instruction `t0` of header `h` for its copy (`copy`: its values the copy's) or for the header itself;
    // a branch's edge into `body` adds the header values the body takes (`hvals`), in the copy the copy's.
    fn header_copy(self: &mut Self, b: &mut Body, t0: Inst, h: u32, body: u32, copy: bool) Inst {
        return self.rw_inst(b, t0, ast::pick(copy, 4u8, 5u8), h, body);
    }

    fn header_edge(self: &mut Self, b: &mut Body, e: u32, h: u32, body: u32, copy: bool) u32 {
        let tg = b.edge_target(e);
        self.args.truncate(0);
        for q in 0..b.edge_nargs(e) {
            let mut v = b.edge_arg(e, q);
            if copy {
                v = self.hc(b, h, v);
            }
            self.args.push(v);
        }
        if tg == body {
            for j in 0..self.hvals.len() {
                let mut v = self.hvals[j];
                if copy {
                    v = self.hc(b, h, v);
                }
                self.args.push(v);
            }
        }
        return b.edge(ast::pick(tg == body, self.ebody, tg), &self.args);
    }

    // Back-edge count of single-entry natural loop `h` when it qualifies for rotation, else 0; sets `inl`
    // and `lblocks` to its blocks (`lbs[lb_at[h] >> 32..lb_at[h] as u32]`) and `latch` to its last latch.
    fn rotate_shape(self: &mut Self, b: &Body, lb_at: []u64, lbs: []u32, dpre: []u32, dpost: []u32, h: u32) u32 {
        let nb = b.blocks.len();
        for q in 0..self.inl_at.len() {
            let k = self.inl_at[q] as usize;
            if k < self.inl.len() {
                self.inl[k] = false;
            }
        }
        for q in 0..self.lblocks.len() {
            let k = self.lblocks[q] as usize;
            if k < self.inl.len() {
                self.inl[k] = false;
            }
        }
        self.inl.truncate(nb);
        while self.inl.len() < nb {
            self.inl.push(false);
        }
        self.inl_at.truncate(0);
        self.lblocks.truncate(0);
        if h as usize >= dpre.len() {
            return 0;
        }
        let (hpre, hpost) = (dpre[h as usize], dpost[h as usize]);
        let r = lb_at[h as usize];
        for q in (r >> 32) as u32..r as u32 {
            let k = lbs[q as usize];
            if k as usize >= dpre.len() || !(hpre <= dpre[k as usize] && dpost[k as usize] <= hpost) {
                return 0;
            }
            self.inl[k as usize] = true;
            self.inl_at.push(k);
            self.lblocks.push(k);
        }
        let mut backs: u32 = 0;
        for j in 0..self.lblocks.len() {
            let k = self.lblocks[j];
            b.succ_edges(term(b, k), &mut self.edges);
            for e in 0..self.edges.len() {
                if b.edge_target(self.edges[e]) == h {
                    if k == h {
                        return 0;
                    }
                    self.latch = k;
                    backs += 1;
                }
            }
        }
        return backs;
    }

    // The instruction count of innermost loop `h` when it qualifies, else 0; sets `inl` and `lblocks` to
    // its blocks (`lbs[lb_at[h] >> 32..lb_at[h] as u32]`) and `latch` to the block of its one back edge.
    // `lbs` covers the blocks before the first transform; the blocks after them are in no loop.
    fn shape(self: &mut Self, b: &Body, lb_at: []u64, lbs: []u32, h: u32) u32 {
        // `inl` false again where it can hold true: the blocks the last call marked and `lblocks` as the
        // transforms since left it (they mark only those), as long as the body.
        let nb = b.blocks.len();
        for q in 0..self.inl_at.len() {
            let k = self.inl_at[q] as usize;
            if k < self.inl.len() {
                self.inl[k] = false;
            }
        }
        for q in 0..self.lblocks.len() {
            let k = self.lblocks[q] as usize;
            if k < self.inl.len() {
                self.inl[k] = false;
            }
        }
        self.inl.truncate(nb);
        while self.inl.len() < nb {
            self.inl.push(false);
        }
        self.inl_at.truncate(0);
        self.lblocks.truncate(0);
        let mut size: u32 = 0;
        let r = lb_at[h as usize];
        for q in (r >> 32) as u32..r as u32 {
            let k = lbs[q as usize];
            self.inl[k as usize] = true;
            self.inl_at.push(k);
            self.lblocks.push(k);
            size += b.blocks[k as usize].len;
        }
        let mut backs: u32 = 0;
        for j in 0..self.lblocks.len() {
            let k = self.lblocks[j];
            b.succ_edges(term(b, k), &mut self.edges);
            for e in 0..self.edges.len() {
                if b.edge_target(self.edges[e]) == h {
                    self.latch = k;
                    backs += 1;
                }
            }
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len {
                if b.insts[i as usize].op == O_ASM {
                    return 0;
                }
            }
        }
        return ast::pick(backs == 1, size, 0);
    }

    // Make the loop's values leave it through edges only: the values the blocks outside it use (`lout`)
    // become parameters of a landing block per exit target that dominates such a use (`dpre`, `dpost`:
    // the dominator tree's numbers, by `proxy`), which that target's edges from the loop enter instead
    // and which jumps on to it; the uses take the parameters of the landing block of the target that
    // dominates them. False, the body unchanged, when a use has no such target, or its target has an edge
    // from outside the loop. `h`: the loop's header.
    fn close(self: &mut Self, b: &mut Body, h: u32, dpre: []u32, dpost: []u32) bool {
        if !self.close_plan(b, h, dpre, dpost) {
            return false;
        }
        self.close_apply(b);
        return true;
    }

    // `close`'s tests, the body unchanged: `lout`, `tgts`, `tgt_of` and `tused` for `close_apply`.
    fn close_plan(self: &mut Self, b: &Body, h: u32, dpre: []u32, dpost: []u32) bool {
        let nb = b.blocks.len();
        self.lout.truncate(0);
        // The tables back to NONE and false where the last plan set them, as long as the body.
        for q in 0..self.tblk.len() {
            let k = self.tblk[q] as usize;
            if k < self.tgt_of.len() {
                self.tgt_of[k] = NONE;
            }
        }
        self.tblk.truncate(0);
        self.bmask.truncate(0);
        for q in 0..self.tgts.len() {
            let t = self.tgts[q] as usize;
            if t < self.tused.len() {
                self.tused[t] = false;
            }
        }
        self.tgt_of.truncate(nb);
        self.tused.truncate(nb);
        while self.tgt_of.len() < nb {
            self.tgt_of.push(NONE);
        }
        while self.tused.len() < nb {
            self.tused.push(false);
        }
        let (hpre, hpost) = (dpre[h as usize], dpost[h as usize]);
        if self.close_scan(h, nb, dpre, dpost) {
            for q in 0..self.xscan.len() {
                let k = self.xscan[q];
                if (q == 0 || self.xscan[q - 1] != k) && !self.close_reads(b, k as usize, hpre, hpost, dpre, dpost) {
                    return false;
                }
            }
        } else {
            for k in 0..nb {
                if !self.close_reads(b, k, hpre, hpost, dpre, dpost) {
                    return false;
                }
            }
        }
        if self.lout.len() == 0 {
            return true;
        }
        // The exit targets.
        self.tgts.truncate(0);
        for j in 0..self.lblocks.len() {
            b.succ_edges(term(b, self.lblocks[j]), &mut self.edges);
            for e in 0..self.edges.len() {
                let s = b.edge_target(self.edges[e]);
                if !self.inl[s as usize] && !self.tgts.contains(&s) {
                    self.tgts.push(s);
                }
            }
        }
        // Each using block's target: the exit target that dominates it, which only the loop enters.
        fill(&mut self.tmask, self.tgts.len(), 0);
        for j in 0..self.tblk.len() {
            let k = self.tblk[j] as usize;
            let x = self.proxy[k];
            let mut t = NONE;
            let mut tq: usize = 0;
            for q in 0..self.tgts.len() {
                let g = self.tgts[q];
                if x as usize < dpre.len() && g as usize < dpre.len() && dpre[g as usize] <= dpre[x as usize] && dpost[x as usize] <= dpost[g as usize] {
                    t = g;
                    tq = q;
                }
            }
            if t == NONE {
                return false;
            }
            self.tgt_of[k] = t;
            self.tused[t as usize] = true;
            self.tmask[tq] |= self.bmask[j];
        }
        // The targets' edges from outside the loop: of the blocks `close_index` found with one, and of what
        // `xdone` holds of their loops (a transform makes an edge into a block only where its loop and
        // preheader had one), and of the blocks the candidates no transform changed made, and the loop at
        // hand; else of every block.
        let mut fast = h < self.xnb && h as usize < dpre.len();
        for q in 0..self.tgts.len() {
            fast = fast && (!self.tused[self.tgts[q] as usize] || self.tgts[q] < self.xnb);
        }
        if fast {
            for q in 0..self.tgts.len() {
                let t = self.tgts[q];
                if self.tused[t as usize] && self.close_entered(b, t, nb) {
                    return false;
                }
            }
            return true;
        }
        for k in 0..nb {
            if self.inl[k] {
                continue;
            }
            b.succ_edges(term(b, k as u32), &mut self.edges);
            for e in 0..self.edges.len() {
                if self.tused[b.edge_target(self.edges[e]) as usize] {
                    return false;
                }
            }
        }
        return true;
    }

    // Whether a block outside the loop at hand has an edge into block `t`, one before the transforms
    // (`close_plan`; `nb` blocks).
    fn close_entered(self: &mut Self, b: &Body, t: u32, nb: usize) bool {
        self.close_preds(t, nb);
        for q in 0..self.xscan.len() {
            let k = self.xscan[q];
            if self.inl[k as usize] || q != 0 && self.xscan[q - 1] == k {
                continue;
            }
            b.succ_edges(term(b, k), &mut self.edges);
            for e in 0..self.edges.len() {
                if b.edge_target(self.edges[e]) == t {
                    return true;
                }
            }
        }
        return false;
    }

    // The blocks that may have an edge into block `t`, one before the transforms (`nb` blocks), into
    // `xscan` in order (a block more than once): the ones `close_index` found with one, what `xdone`
    // holds of their loops (a transform makes an edge into a block only where its loop and preheader had
    // one), the blocks the candidates no transform changed made, and the loop at hand.
    fn close_preds(self: &mut Self, t: u32, nb: usize) {
        self.xscan.truncate(0);
        self.xstamp += 1;
        for q in self.ps_at[t as usize]..self.ps_at[t as usize + 1] {
            let k = self.ps[q as usize];
            self.xscan.push(k);
            let mut e = self.xof[k as usize];
            // Each step moves to a strictly smaller `xdone` index (`xchain[e] < e`).
            while e != NONE && self.xseen[e as usize] != self.xstamp {
                self.xseen[e as usize] = self.xstamp;
                self.close_took(e);
                e = self.xchain[e as usize];
            }
        }
        for q in 0..self.xloose.len() {
            self.close_took(self.xloose[q]);
        }
        for k in self.xcur..nb as u32 {
            self.xscan.push(k);
        }
        self.xscan.sort();
    }

    // `close_plan`'s reads of block `k` (`hpre`, `hpost`: the header's dominator numbers): the loop's
    // values it reads join `lout`, and it joins `tblk`. False when they pass MAX_OUT.
    fn close_reads(self: &mut Self, b: &Body, k: usize, hpre: u32, hpost: u32, dpre: []u32, dpost: []u32) bool {
        // A value of the loop has its uses where its definition dominates them: in the blocks the
        // header dominates, or in one the entry does not reach (no dominator numbers, by `proxy`); a
        // block of a transform's with no numbers is read too.
        let x = self.proxy[k] as usize;
        if self.inl[k] || x < dpre.len() && !(hpre <= dpre[x] && dpost[x] <= hpost) && (x == 0 || dpre[x] != 0 || dpost[x] != 0) {
            return true;
        }
        let bk = b.blocks[k];
        let mut mask: u32 = 0;
        for i in bk.start..bk.start + bk.len {
            self.outside_uses(b, b.insts[i as usize]);
            for q in 0..self.uses.len() {
                let v = self.uses[q];
                if self.defined_in(v) {
                    let mut ix = self.lout.len();
                    for j in 0..self.lout.len() {
                        if self.lout[j] == v {
                            ix = j;
                            break;
                        }
                    }
                    if ix == self.lout.len() {
                        if ix == MAX_OUT {
                            return false;
                        }
                        self.lout.push(v);
                    }
                    mask |= 1u32 << ix as u32;
                }
            }
        }
        if mask != 0 {
            self.tgt_of[k] = 0;
            self.tblk.push(k as u32);
            self.bmask.push(mask);
        }
        return true;
    }

    // `close`'s changes, after `close_plan` held.
    fn close_apply(self: &mut Self, b: &mut Body) {
        if self.lout.len() == 0 {
            return;
        }
        // A landing block per target in use: the target's parameters, then the values in `tmask` that leave
        // through it; it jumps on. Only the values read under `tg` land at `tg`, so an exit from another
        // loop block never passes a value that does not dominate it.
        self.lbase.truncate(0);
        for q in 0..self.tgts.len() {
            let tg = self.tgts[q];
            let mask = self.tmask[q];
            if !self.tused[tg as usize] {
                self.lbase.push(NONE);
                continue;
            }
            let tb = b.blocks[tg as usize];
            let land = b.blocks.len() as u32;
            let ps = b.params.len() as u32;
            for j in 0..tb.param_len as u32 {
                let pt = b.params[(tb.param_start + j) as usize];
                b.params.push(pt);
            }
            let mut nout: u16 = 0;
            for j in 0..self.lout.len() {
                if (mask & 1u32 << j as u32) != 0 {
                    let ty = b.type_of(self.lout[j]);
                    b.params.push(ty);
                    nout += 1;
                }
            }
            self.args.truncate(0);
            for j in 0..tb.param_len as u32 {
                self.args.push(VPARAM | ps + j);
            }
            let e = b.edge(tg, &self.args);
            let start = b.insts.len() as u32;
            b.insts.push(Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e, b: 0, c: 0 });
            let l0 = b.locs[tb.start as usize];
            b.locs.push(l0);
            if b.inl.len() != 0 {
                b.inl.push(0);
            }
            let npar = tb.param_len + nout;
            b.blocks.push(Block { start: start, len: 1, param_start: ps, param_len: npar, flags: tb.flags });
            push_count(b, tg);
            self.owner.push(land);
            for _ in 0..npar {
                self.powner.push(land);
            }
            self.inl.push(false);
            self.proxy.push(tg);
            self.lbase.push(ps + tb.param_len as u32);
            self.lmask = mask;
            for j in 0..self.lblocks.len() {
                let bk = b.blocks[self.lblocks[j] as usize];
                let i = bk.start + bk.len - 1;
                let t = self.land_edges(b, b.insts[i as usize], tg, land);
                b.insts[i as usize] = t;
            }
        }
        // The uses outside the loop take their landing block's parameters.
        for j in 0..self.tblk.len() {
            let k = self.tblk[j] as usize;
            let mut base = NONE;
            let mut mask: u32 = 0;
            for q in 0..self.tgts.len() {
                if self.tgts[q] == self.tgt_of[k] {
                    base = self.lbase[q];
                    mask = self.tmask[q];
                }
            }
            self.lmask = mask;
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                let t = self.relanded(b, b.insts[i as usize], base);
                b.insts[i as usize] = t;
            }
        }
    }

    // Whether loop `h` (preheader `p`, latch `u`) has bounds checks a guard before it proves: branches
    // into a cold block on `x <u len` (or `len >u x`) with `len` defined outside the loop, `x` the header
    // parameter `i` that the header's exit test keeps below `n` (`i <u n`, or `i <s n` with `i` starting at
    // a constant of at least 0 and stepping by 1), or `i << s + c` (a shift or a product by `2^s`, plus or
    // or-ed with a constant `c`, below `2^s` for an `or`, or plus a value `c` defined outside the loop: a
    // row's start), `n` defined outside the loop. A check of `i` holds wherever `n <= len` does; one of
    // `i << s + c` wherever `n <= bound(len)`, with `bound(len)` `((len - c - 1) >> s) + 1` when `len > c`,
    // else 0: then `(n - 1) << s + c` stays below `len` and wraps nowhere. The exit test may also keep
    // `i + k` below or at most `n`, or `i` below two bounds (`offset_head`), and a check may be a range's
    // (`range_check`, `group_check`). A check of `i - c` from a start of at least `c` holds wherever `n <=
    // len + c` (`counted_from`, `counted_from_value`), one of `i * w + c` wherever `(n - 1) * w + c <u len`
    // without a wrap (`scaled`). Sets `fixes`, `fside` and the guard's `gx` (the `n`s), `gy` (the
    // `len`s, VNONE for `offset_head`'s wrap test), `gsh`, `goff` and `gbase`, one comparison per `n`,
    // `len`, shift and base. The loop with the checks a guard keeps (`BLOCK_NOVEC`) has none.
    fn checks(self: &mut Self, b: &Body, ptr: u32, h: u32, p: u32, u: u32) bool {
        self.fixes.truncate(0);
        self.fside.truncate(0);
        self.gx.truncate(0);
        self.gy.truncate(0);
        self.gsh.truncate(0);
        self.goff.truncate(0);
        self.gred.truncate(0);
        self.gbase.truncate(0);
        self.ginv.truncate(0);
        self.ginh.truncate(0);
        self.gsub.truncate(0);
        self.gsubv.truncate(0);
        self.gmul.truncate(0);
        self.gchecks = 0;
        self.cap_len.truncate(0);
        self.cap_v.truncate(0);
        self.cap_k.truncate(0);
        self.cap_x.truncate(0);
        if (b.blocks[h as usize].flags & BLOCK_NOVEC) != 0 {
            return false;
        }
        // The header's exit test: in-loop when `q < n`.
        let t = term(b, h);
        if t.op != O_BR || (t.a & (VPARAM | VFLAG)) != 0 || t.a == VNONE {
            return false;
        }
        let ci = b.insts[t.a as usize];
        let in_taken = self.inl[b.edge_target(t.b) as usize];
        if in_taken == self.inl[b.edge_target(t.c) as usize] {
            return false;
        }
        // Rotated: the header's branch enters a cold block (a check), the latch's test `q + 1 <u n` the
        // header (`rotated_test`).
        let (rq, rn) = if u != h && (cold(b, b.edge_target(t.b)) || cold(b, b.edge_target(t.c))) {
            self.rotated_test(b, h, u)
        } else {
            (VNONE, VNONE)
        };
        let rot = rq != VNONE;
        self.grot = ast::pick(rot, (rq & ~VPARAM) - b.blocks[h as usize].param_start, NONE);
        if rot {
            self.hn.truncate(0);
        }
        let (oq, step) = if rot {
            (VNONE, 0u64)
        } else {
            self.offset_head(b, ptr, h, p, u, t.a, in_taken)
        };
        if ci.op != O_ICMP && oq == VNONE && !rot {
            return false;
        }
        if step != 0 {
            // The test's sum wraps nowhere: `n <= max - step` (`version`).
            self.gx.push(ast::pick(self.hn.len() == 1, self.hn[0], VNONE));
            self.gy.push(VNONE);
            self.gsh.push(0);
            self.goff.push(step);
            self.gred.push(0);
            self.gbase.push(VNONE);
            self.gsub.push(0);
            self.gsubv.push(VNONE);
            self.gmul.push(VNONE);
        }
        // The comparison read as `q < n` on the in-loop side; `q != n` too, by steps of 1 from at most `n`
        // (`gq`: the guard checks the start).
        let ne = !rot && oq == VNONE && (in_taken && ci.aux == C_NE || !in_taken && ci.aux == C_EQ);
        let hb0 = b.blocks[h as usize];
        let pa = (ci.a & VPARAM) != 0 && (ci.a & ~VPARAM) >= hb0.param_start && (ci.a & ~VPARAM) < hb0.param_start + hb0.param_len as u32;
        let pb = (ci.b & VPARAM) != 0 && (ci.b & ~VPARAM) >= hb0.param_start && (ci.b & ~VPARAM) < hb0.param_start + hb0.param_len as u32;
        self.gq = NONE;
        // A counter down by 1 while not 0 (`grev`): a comparison's operands (another test, of an offset
        // head or a rotated loop, has none).
        let cmp = ci.op == O_ICMP;
        let za = cmp && is_const(b, ci.a) && raw_const(b, ci.a) == 0;
        let zb = cmp && is_const(b, ci.b) && raw_const(b, ci.b) == 0;
        let qd = if pa && zb && (in_taken && (ci.aux == C_NE || ci.aux == C_UGT) || !in_taken && (ci.aux == C_EQ || ci.aux == C_ULE)) {
            ci.a
        } else if pb && za && (in_taken && (ci.aux == C_NE || ci.aux == C_ULT) || !in_taken && (ci.aux == C_EQ || ci.aux == C_UGE)) {
            ci.b
        } else {
            VNONE
        };
        self.grev = !rot && oq == VNONE && qd != VNONE && self.steps_down(b, h, u, qd, (qd & ~VPARAM) - hb0.param_start);
        if self.grev {
            self.gq = (qd & ~VPARAM) - hb0.param_start;
        }
        let (q, n, cond) = if rot {
            (rq, rn, C_ULT)
        } else if oq != VNONE {
            (oq, self.hn[0], C_ULT)
        } else if self.grev {
            (qd, VNONE, C_ULT)
        } else {
            let r = loop_lt_cmp(ci, in_taken, ne, pa);
            if r.0 == VNONE {
                return false;
            }
            r
        };
        let hb = b.blocks[h as usize];
        if (q & VPARAM) == 0 || (q & ~VPARAM) < hb.param_start || (q & ~VPARAM) >= hb.param_start + hb.param_len as u32 {
            return false;
        }
        if !self.grev && (self.defined_in(n) || n == VNONE) {
            return false;
        }
        self.gn = n;
        self.gcmp = cond;
        self.gin = in_taken;
        self.gplain = !rot;
        if ne && !self.grev {
            let qi = (q & ~VPARAM) - hb.param_start;
            if !self.steps_by_one(b, h, u, q, qi) {
                return false;
            }
            self.gq = qi;
        }
        if cond == C_SLT {
            // From a constant of at least 0, by 1: no value below 0, none past `n` wraps.
            let qi = (q & ~VPARAM) - hb.param_start;
            let ty = b.params[(q & ~VPARAM) as usize];
            let init = b.edge_arg(term(b, p).a, qi);
            if !is_const(b, init) {
                return false;
            }
            let iv = b.insts[init as usize].a as u64 | b.insts[init as usize].b as u64 << 32;
            if sign_extend(iv, type_bits(ty, ptr)) < 0 || !self.steps_by_one(b, h, u, q, qi) {
                return false;
            }
        }
        // The checks: a branch whose one edge enters a cold block, on `q <u len`.
        for j in 0..self.lblocks.len() {
            let k = self.lblocks[j];
            if k == h && !rot {
                continue;
            }
            let bt = term(b, k);
            if bt.op != O_BR || (bt.a & (VPARAM | VFLAG)) != 0 || bt.a == VNONE {
                continue;
            }
            let bc = b.insts[bt.a as usize];
            let cold_b = cold(b, b.edge_target(bt.b));
            let cold_c = cold(b, b.edge_target(bt.c));
            // A condition from before the loop (an outer index's check): the guard requires the value that
            // does not fail.
            if cold_b != cold_c && !self.defined_in(bt.a) && b.type_of(bt.a) == T_I8 && self.ginv.len() < MAX_CHECKS {
                self.fixes.push(k);
                self.fside.push(ast::pick(cold_c, 0u8, 1u8));
                self.ginv.push(bt.a);
                self.ginh.push(cold_c);
                continue;
            }
            // Both bounds of a range at once, holding on the taken edge (`range_check`), or one of the two
            // branches that check them into one failure block (`group_check`).
            let (rsh, roff, rlen) = if self.grev || cold_b == cold_c {
                (0xFFu8, 0u64, VNONE)
            } else if bc.op == O_AND && cold_c {
                self.range_check(b, ptr, bc, q)
            } else if bc.op == O_ICMP {
                self.group_check(b, ptr, bt, cold_b, q)
            } else {
                (0xFFu8, 0u64, VNONE)
            };
            if bc.op != O_ICMP && rsh == 0xFF || cold_b == cold_c {
                continue;
            }
            // `x <u len` holds on the edge that does not fail, `x` of `q` (counting down, `x` is `q - 1`).
            let (mut sa, mut oa, mut ba) = self.affine(b, ptr, bc.a, q);
            let (mut sb, mut ob, mut bb) = self.affine(b, ptr, bc.b, q);
            // `q - k` of a counter from at least `k` by steps of 1 (`counted_from`): below `len` wherever
            // `n <= len + k`.
            let up_from = rsh == 0xFF && !self.grev && cond == C_ULT && self.hn.len() == 0;
            let mut ka = ast::pick(up_from && sa == 0xFF, self.counted_from(b, h, p, u, bc.a, q), 0u64);
            let mut kb = ast::pick(up_from && sb == 0xFF, self.counted_from(b, h, p, u, bc.b, q), 0u64);
            if ka != 0 {
                sa = 0;
            }
            if kb != 0 {
                sb = 0;
            }
            // `q - c` with `c` from before the loop: below `len` wherever `c <= start` and `n <= len + c`.
            let va = ast::pick(up_from && sa == 0xFF, self.counted_from_value(b, h, u, bc.a, q), VNONE);
            let vb = ast::pick(up_from && sb == 0xFF, self.counted_from_value(b, h, u, bc.b, q), VNONE);
            if va != VNONE {
                sa = 0;
            }
            if vb != VNONE {
                sb = 0;
            }
            // `(q << s + c) - k` with `c` from before the loop is `q << s + (c - k)`, wrapping or not.
            if rsh == 0xFF && sa == 0xFF {
                let (s2, k2, b2) = self.base_less(b, ptr, bc.a, q);
                if s2 != 0xFF {
                    sa = s2;
                    ka = k2;
                    ba = b2;
                }
            }
            if rsh == 0xFF && sb == 0xFF {
                let (s2, k2, b2) = self.base_less(b, ptr, bc.b, q);
                if s2 != 0xFF {
                    sb = s2;
                    kb = k2;
                    bb = b2;
                }
            }
            // `q * w + c` with `w` and `c` from before the loop (`scaled`): below `len` wherever `(n - 1) * w + c`
            // is and wraps nowhere, as every smaller `q`'s.
            let plain_up = rsh == 0xFF && !self.grev && self.hn.len() == 0;
            let (ma, ca, ka2) = if plain_up && sa == 0xFF {
                self.scaled(b, ptr, bc.a, q)
            } else {
                (VNONE, VNONE, 0u64)
            };
            let (mb, cb, kb2) = if plain_up && sb == 0xFF {
                self.scaled(b, ptr, bc.b, q)
            } else {
                (VNONE, VNONE, 0u64)
            };
            if ma != VNONE {
                sa = 0;
                oa = ka2;
                ba = ca;
            }
            if mb != VNONE {
                sb = 0;
                ob = kb2;
                bb = cb;
            }
            let (fa, fb) = (sa, sb);
            if self.grev {
                sa = ast::pick(self.down_of(b, bc.a, q), 0u8, 0xFFu8);
                sb = ast::pick(self.down_of(b, bc.b, q), 0u8, 0xFFu8);
            } else if cond == C_ULT {
                // `(n - 1) - q` below `len` wherever `q` is: at most `n - 1`, as `q` itself is.
                if sa == 0xFF && self.mirrored(b, bc.a, q, n) {
                    sa = 0;
                }
                if sb == 0xFF && self.mirrored(b, bc.b, q, n) {
                    sb = 0;
                }
            }
            let ok = rsh != 0xFF || sa != 0xFF && (bc.aux == C_ULT && cold_c || bc.aux == C_UGE && cold_b) || sb != 0xFF && (bc.aux == C_UGT && cold_c || bc.aux == C_ULE && cold_b);
            if !ok {
                // An index its form keeps at most a bound from before the loop (`capped`): the check holds
                // wherever that bound is below `len`.
                let xa = bc.aux == C_ULT && cold_c || bc.aux == C_UGE && cold_b;
                let xb = bc.aux == C_UGT && cold_c || bc.aux == C_ULE && cold_b;
                if rsh == 0xFF && !self.grev && (xa || xb) {
                    let (x, len) = ast::pick(xa, (bc.a, bc.b), (bc.b, bc.a));
                    let (cv, ck, cx) = self.capped(b, ptr, x);
                    if (cv != VNONE || ck != u64::MAX) && len != VNONE && !self.defined_in(len) && self.gx.len() + self.cap_len.len() < MAX_CHECKS {
                        self.fixes.push(k);
                        self.fside.push(ast::pick(cold_c, 0u8, 1u8));
                        self.gchecks += 1;
                        self.gplain = false;
                        let mut at = self.cap_len.len();
                        for g in 0..self.cap_len.len() {
                            if self.cap_len[g] == len && self.cap_v[g] == cv && self.cap_x[g] == cx {
                                at = g;
                            }
                        }
                        if at == self.cap_len.len() {
                            self.cap_len.push(len);
                            self.cap_v.push(cv);
                            self.cap_k.push(ck);
                            self.cap_x.push(cx);
                        } else if cv == VNONE && ck > self.cap_k[at] {
                            self.cap_k[at] = ck;
                        }
                    }
                }
                continue;
            }
            let on_a = sa != 0xFF && (bc.aux == C_ULT || bc.aux == C_UGE);
            let len = if rsh != 0xFF {
                rlen
            } else if on_a {
                bc.b
            } else {
                bc.a
            };
            let (sh, off, base) = if rsh != 0xFF {
                (rsh, roff, VNONE)
            } else if on_a {
                (sa, oa, ba)
            } else {
                (sb, ob, bb)
            };
            let ksub = ast::pick(rsh != 0xFF, 0u64, ast::pick(on_a, ka, kb));
            let vsub = ast::pick(rsh != 0xFF, VNONE, ast::pick(on_a, va, vb));
            let wmul = ast::pick(rsh != 0xFF, VNONE, ast::pick(on_a, ma, mb));
            // The length of the index's width: `q`'s, or an extension's of it (`affine`).
            let it = if rsh != 0xFF || self.grev {
                b.type_of(ast::pick(self.grev, q, n))
            } else {
                b.type_of(ast::pick(on_a, bc.a, bc.b))
            };
            if len == VNONE || self.defined_in(len) || b.type_of(len) != it {
                continue;
            }
            // Under a test of `q + hoff` (`offset_head`): the test's bound that is `len`, else the least of its
            // bounds (VNONE, `version`), and `x = (q + hoff) + (off - hoff)`, below `len` where `n <= len - (off
            // - hoff)`; with `off <= hoff`, `x < q + hoff < n <= len`.
            let mut gn = n;
            let mut goff = off;
            if self.hn.len() != 0 {
                if sh != 0 && self.hoff != 0 || base != VNONE {
                    continue;
                }
                gn = ast::pick(self.hn.len() == 1, n, VNONE);
                for g in 0..self.hn.len() {
                    if self.hn[g] == len {
                        gn = len;
                    }
                }
                goff = if off > self.hoff {
                    off - self.hoff
                } else {
                    0u64
                };
            }
            // A counter stepping by a power of 2 `k` from a multiple of `k`, its test `q + hoff <u n` against
            // a bound that is one (`hoff` from `offset_head`, or from the bound `opt`'s `offset_test` made:
            // `offset_bound`; else 0): `q + hoff` is at most `n - 1 - s`, `s` the distance from `hoff + 1` up
            // to a multiple of `k` (`k - 1` for `q <u n`: the last value is `n - k`). So `q + c <u len` holds
            // wherever the guard's bound is at most `len - (c - s)`, `c` the offset it checks (`gred`).
            let mut red: u64 = 0;
            if sh == 0 && base == VNONE && ksub == 0 && vsub == VNONE && wmul == VNONE && goff != 0 && gn != VNONE && !self.grev {
                let qi = (q & ~VPARAM) - b.blocks[h as usize].param_start;
                // `offset_head` gave the step of its counter.
                let k = if step != 0 {
                    step
                } else {
                    self.step_of(b, h, u, q, qi)
                };
                let (nb, hoff) = if self.hn.len() != 0 {
                    (gn, self.hoff)
                } else {
                    offset_bound(b, gn)
                };
                let init = b.edge_arg(term(b, p).a, qi);
                if k > 1 && (k & k - 1) == 0 && mult_of(b, init, k, MULT_DEPTH) && mult_of(b, nb, k, MULT_DEPTH) {
                    red = goff.min((k - (hoff % k + 1) % k) % k);
                }
            }
            // One comparison per bound, length and shift: the largest offset's, which implies the others.
            // The least subtraction's, which implies the others of its length.
            let mut at = self.gx.len();
            for g in 0..self.gx.len() {
                if self.gx[g] == gn && self.gy[g] == len && self.gsh[g] == sh && self.gbase[g] == base && ast::pick(
                    base == VNONE,
                    self.gsub[g] != 0 == (ksub != 0),
                    self.gsub[g] == ksub,
                ) && self.gsubv[g] == vsub && self.gmul[g] == wmul {
                    at = g;
                }
            }
            if at == self.gx.len() && at + ast::pick(vsub != VNONE, 1usize, 0) >= MAX_CHECKS {
                continue;
            }
            if rsh != 0xFF || sh != 0 || ast::pick(on_a, fa, fb) == 0xFF || base != VNONE && off != 0 || ksub != 0 || vsub != VNONE || wmul != VNONE {
                self.gplain = false;
            }
            // `clip` enters the loop with the checks at the counter's start where that is past its bound:
            // `q + c` fails there only where the sum does not wrap (with `c` past `len`, it may be below
            // `len` again). It does not from 0 or, for a constant `c`, from a constant `s` with `s + c`
            // in the index's width, or under the header's test `q <u n` of a constant `n` with
            // `(n - 1) + c` in it.
            if base != VNONE || off != 0 {
                let init = b.edge_arg(term(b, p).a, (q & ~VPARAM) - b.blocks[h as usize].param_start);
                let top = mask_of(type_bits(it, ptr));
                let s0 = if is_const(b, init) {
                    raw_const(b, init)
                } else {
                    u64::MAX
                };
                let nk = if is_const(b, self.gn) {
                    raw_const(b, self.gn) & top
                } else {
                    0u64
                };
                if s0 != 0 && (base != VNONE || s0 > top - off && (nk == 0 || nk - 1 > top - off)) {
                    self.gplain = false;
                }
            }
            if vsub != VNONE && at == self.gx.len() {
                // The start test `c <= q0`, a comparison as it is.
                let qi = (q & ~VPARAM) - b.blocks[h as usize].param_start;
                self.gx.push(vsub);
                self.gy.push(b.edge_arg(term(b, p).a, qi));
                self.gsh.push(0);
                self.goff.push(0);
                self.gred.push(0);
                self.gbase.push(VNONE);
                self.gsub.push(0);
                self.gsubv.push(VNONE);
                self.gmul.push(VNONE);
                at = self.gx.len();
            }
            self.fixes.push(k);
            self.fside.push(ast::pick(cold_c, 0u8, 1u8));
            self.gchecks += ast::pick(least_of_two(b, len), 2u32, 1u32);
            if at == self.gx.len() {
                self.gx.push(gn);
                self.gy.push(len);
                self.gsh.push(sh);
                self.goff.push(goff);
                self.gred.push(red);
                self.gbase.push(base);
                self.gsub.push(ksub);
                self.gsubv.push(vsub);
                self.gmul.push(wmul);
            } else if goff > self.goff[at] {
                // The guard keeps the largest offset less its reduction of each.
                let eff = (self.goff[at] - self.gred[at]).max(goff - red);
                self.goff[at] = goff;
                self.gred[at] = goff - eff;
            } else if ksub != 0 && ksub < self.gsub[at] && base == VNONE {
                self.gsub[at] = ksub;
            }
        }
        self.gcond = C_ULE;
        return self.fixes.len() != 0 && !self.guarded(b, p);
    }

    // The `and` `t` of `x <=u len` and `len - x >=u w` (a range's two bounds, `s[x..x + w]`), `w` a nonzero
    // constant and `x` as `q << s + c` (`affine`): the check `x + (w - 1) <u len` that `checks` guards, as
    // (s, c + w - 1, len); (0xFF, 0, VNONE) when not of that form. Where the guard holds, `x + w - 1` stays
    // below `len` without wrapping, so both bounds hold.
    fn range_check(self: &Self, b: &Body, ptr: u32, t: Inst, q: Value) (u8, u64, Value) {
        for side in 0..2u32 {
            let (x, y) = if side == 0 {
                (t.a, t.b)
            } else {
                (t.b, t.a)
            };
            if x == VNONE || y == VNONE || (x & (VPARAM | VFLAG)) != 0 || (y & (VPARAM | VFLAG)) != 0 {
                continue;
            }
            let le = b.insts[x as usize];
            let ge = b.insts[y as usize];
            if le.op != O_ICMP || ge.op != O_ICMP || le.aux != C_ULE && le.aux != C_UGE || ge.aux != C_ULE && ge.aux != C_UGE {
                continue;
            }
            let (v, len) = if le.aux == C_ULE {
                (le.a, le.b)
            } else {
                (le.b, le.a)
            };
            let (d, wv) = if ge.aux == C_UGE {
                (ge.a, ge.b)
            } else {
                (ge.b, ge.a)
            };
            if d == VNONE || (d & (VPARAM | VFLAG)) != 0 || !is_const(b, wv) {
                continue;
            }
            let s = b.insts[d as usize];
            let w = raw_const(b, wv);
            if s.op != O_SUB || s.a != len || s.b != v || w == 0 || w >= 0x80000000 {
                continue;
            }
            let (sh, off, base) = self.affine(b, ptr, v, q);
            if sh == 0xFF || base != VNONE || off + w - 1 >= 0x80000000 {
                continue;
            }
            return (sh, off + w - 1, len);
        }
        return (0xFFu8, 0u64, VNONE);
    }

    // Whether `x` is `(n - 1) - q`, the index from the end of a loop that keeps `q` below `n` (`checks`): it
    // wraps nowhere and stays at most `n - 1`.
    const fn mirrored(self: &Self, b: &Body, x: Value, q: Value, n: Value) bool {
        if x == VNONE || (x & (VPARAM | VFLAG)) != 0 || !self.defined_in(x) {
            return false;
        }
        let t = b.insts[x as usize];
        if t.op != O_SUB || t.b != q || (t.a & (VPARAM | VFLAG)) != 0 || t.a == VNONE {
            return false;
        }
        let c = b.insts[t.a as usize];
        return c.op == O_SUB && c.a == n && is_const(b, c.b) && raw_const(b, c.b) == 1;
    }

    // Branch `bt` on a comparison (failing on its taken edge when `cold_b`) as one of the two branches of a
    // vector access's bounds check: `len - x >=u w` where it does not fail (`room_test`), or `x <=u len`
    // where its other edge enters a block that ends in that test of the same `x` and `len`. Both hold where
    // `x + (w - 1) <u len` does: (s, c + w - 1, len) as `range_check` gives it; (0xFF, 0, VNONE) when not
    // of that form.
    fn group_check(self: &Self, b: &Body, ptr: u32, bt: Inst, cold_b: bool, q: Value) (u8, u64, Value) {
        let bc = b.insts[bt.a as usize];
        let (sh0, off0, l0, _) = self.room_test(b, ptr, bc, cold_b, q);
        if sh0 != 0xFF {
            return (sh0, off0, l0);
        }
        let r = if cold_b {
            opposite(bc.aux)
        } else {
            bc.aux
        };
        let (x, len) = if r == C_ULE {
            (bc.a, bc.b)
        } else if r == C_UGE {
            (bc.b, bc.a)
        } else {
            (VNONE, VNONE)
        };
        if x == VNONE {
            return (0xFFu8, 0u64, VNONE);
        }
        let nt = term(b, b.edge_target(ast::pick(cold_b, bt.c, bt.b)));
        if nt.op != O_BR || nt.a == VNONE || (nt.a & (VPARAM | VFLAG)) != 0 || b.insts[nt.a as usize].op != O_ICMP {
            return (0xFFu8, 0u64, VNONE);
        }
        for side in 0..2u32 {
            let (sh, off, l, x2) = self.room_test(b, ptr, b.insts[nt.a as usize], side == 0, q);
            if sh != 0xFF && l == len && x2 == x {
                return (sh, off, len);
            }
        }
        return (0xFFu8, 0u64, VNONE);
    }

    // Comparison `t` (failing when true if `fails_true`) as `len - x >=u w` where it does not fail, `w` a
    // nonzero constant and `x` as `q << s + c` (`affine`): (s, c + w - 1, len, x); (0xFF, 0, VNONE, VNONE)
    // when not of that form.
    fn room_test(self: &Self, b: &Body, ptr: u32, t: Inst, fails_true: bool, q: Value) (u8, u64, Value, Value) {
        let r = if fails_true {
            opposite(t.aux)
        } else {
            t.aux
        };
        let (d, wv) = if r == C_UGE {
            (t.a, t.b)
        } else if r == C_ULE {
            (t.b, t.a)
        } else {
            (VNONE, VNONE)
        };
        if d == VNONE || (d & (VPARAM | VFLAG)) != 0 || !is_const(b, wv) {
            return (0xFFu8, 0u64, VNONE, VNONE);
        }
        let s = b.insts[d as usize];
        let w = raw_const(b, wv);
        if s.op != O_SUB || w == 0 || w >= 0x80000000 {
            return (0xFFu8, 0u64, VNONE, VNONE);
        }
        let (sh, off, base) = self.affine(b, ptr, s.b, q);
        if sh == 0xFF || base != VNONE || off + w - 1 >= 0x80000000 {
            return (0xFFu8, 0u64, VNONE, VNONE);
        }
        return (sh, off + w - 1, s.a, s.b);
    }

    // Header `h`'s exit test `c` (preheader `p`, latch `u`; in the loop on its true side when `in_taken`) as
    // `q + k <u n` or `q + k <=u n`, `q` a header parameter, `k` a constant, `n` from outside the loop: one
    // comparison of `q + k` with `k` nonzero, or a conjunction of two of one value (`and` on the true side,
    // `or` of their opposites on the false one). Sets `hn` (the `n`s) and `hoff` (`k`, or `k - 1` for
    // `<=`: `q + hoff <u n` for each `n` in the loop) and gives `q` and the step to guard (`n <= max -
    // step`), 0 for `q` itself; VNONE when not of that form. A sum `q + k` of `k > 0` wraps nowhere when `q`
    // starts at a constant `s` with `s + k <= max` and steps by a constant `d`, and `n <= max - d`: each
    // iteration's `q + k` is at most `n`, so the next is at most `n + d`. Then `q + hoff < n` holds in the
    // loop without wrapping.
    fn offset_head(self: &mut Self, b: &Body, ptr: u32, h: u32, p: u32, u: u32, c: Value, in_taken: bool) (Value, u64) {
        self.hn.truncate(0);
        self.hoff = 0;
        if c == VNONE || (c & (VPARAM | VFLAG)) != 0 {
            return (VNONE, 0u64);
        }
        let ct = b.insts[c as usize];
        let two = ct.op == ast::pick(in_taken, O_AND, O_OR) && ct.a != ct.b;
        let mut sum = VNONE;
        let mut strict = false;
        for leaf in 0..1u32 + two as u32 {
            let v = if !two {
                c
            } else if leaf == 0 {
                ct.a
            } else {
                ct.b
            };
            if v == VNONE || (v & (VPARAM | VFLAG)) != 0 || b.insts[v as usize].op != O_ICMP {
                self.hn.truncate(0);
                return (VNONE, 0u64);
            }
            let t = b.insts[v as usize];
            // The relation that holds in the loop.
            let r = if in_taken {
                t.aux
            } else {
                opposite(t.aux)
            };
            let (x, n) = if r == C_ULT || r == C_ULE {
                (t.a, t.b)
            } else if r == C_UGT || r == C_UGE {
                (t.b, t.a)
            } else {
                (VNONE, VNONE)
            };
            let st = r == C_ULT || r == C_UGT;
            if x == VNONE || n == VNONE || self.defined_in(n) || leaf != 0 && (x != sum || st != strict) {
                self.hn.truncate(0);
                return (VNONE, 0u64);
            }
            sum = x;
            strict = st;
            self.hn.push(n);
        }
        let hb = b.blocks[h as usize];
        let is_hparam = |v: Value| (v & VPARAM) != 0 && v != VNONE && (v & ~VPARAM) >= hb.param_start && (v & ~VPARAM) < hb.param_start + hb.param_len as u32;
        // `q` alone: `q <u n`, of two bounds only (`checks` reads one).
        if is_hparam(sum) {
            if !strict || !two {
                self.hn.truncate(0);
                return (VNONE, 0u64);
            }
            return (sum, 0u64);
        }
        if (sum & (VPARAM | VFLAG)) != 0 {
            self.hn.truncate(0);
            return (VNONE, 0u64);
        }
        let ty = b.type_of(sum);
        let top = mask_of(type_bits(ty, ptr));
        let st = b.insts[sum as usize];
        if st.op != O_ADD || !is_int(ty) || ty == T_I128 || !is_hparam(st.a) || !is_const(b, st.b) {
            self.hn.truncate(0);
            return (VNONE, 0u64);
        }
        let q = st.a;
        let k = raw_const(b, st.b) & top;
        let qi = (q & ~VPARAM) - hb.param_start;
        let init = b.edge_arg(term(b, p).a, qi);
        if k == 0 || init == VNONE || (init & (VPARAM | VFLAG)) != 0 || !is_const(b, init) || (raw_const(b, init) & top) > top - k {
            self.hn.truncate(0);
            return (VNONE, 0u64);
        }
        // The step: the latch passes `q + d`, `d` a nonzero constant.
        let mut d: u64 = 0;
        b.succ_edges(term(b, u), &mut self.edges);
        for j in 0..self.edges.len() {
            let e = self.edges[j];
            if b.edge_target(e) != h {
                continue;
            }
            let nv = b.edge_arg(e, qi);
            if nv == VNONE || (nv & (VPARAM | VFLAG)) != 0 {
                d = 0;
                break;
            }
            let si = b.insts[nv as usize];
            let dj = if si.op == O_ADD && si.ty == ty && si.a == q && is_const(b, si.b) {
                raw_const(b, si.b) & top
            } else {
                0u64
            };
            if dj == 0 || d != 0 && dj != d {
                d = 0;
                break;
            }
            d = dj;
        }
        if d == 0 {
            self.hn.truncate(0);
            return (VNONE, 0u64);
        }
        for j in 0..self.hn.len() {
            if b.type_of(self.hn[j]) != ty {
                self.hn.truncate(0);
                return (VNONE, 0u64);
            }
        }
        self.hoff = if strict {
            k
        } else {
            k - 1
        };
        return (q, d);
    }

    // `x` as `q << s + c` (`checks`): (s, c, VNONE), or (s, 0, `c`) for `c` a value defined outside the loop;
    // (0xFF, 0, VNONE) when it is not of that form.
    fn affine(self: &Self, b: &Body, ptr: u32, x: Value, q: Value) (u8, u64, Value) {
        if x == q {
            return (0u8, 0u64, VNONE);
        }
        if x == VNONE || (x & (VPARAM | VFLAG)) != 0 || !self.defined_in(x) {
            return (0xFFu8, 0u64, VNONE);
        }
        let t = b.insts[x as usize];
        // A narrower counter zero-extended to the length's width: its values (the guard extends `n`).
        if t.op == O_ZEXT && t.a == q {
            return (0u8, 0u64, VNONE);
        }
        let bits = type_bits(t.ty, ptr);
        let k = if (t.b & (VPARAM | VFLAG)) == 0 && t.b != VNONE && t.b < b.insts.len() as u32 && b.insts[t.b as usize].op == O_ICONST {
            b.insts[t.b as usize].a as u64 | b.insts[t.b as usize].b as u64 << 32
        } else {
            u64::MAX
        };
        if t.op == O_ADD && k == u64::MAX && bits == type_bits(b.type_of(q), ptr) {
            // Plus a value from outside the loop, either side.
            for side in 0..2u32 {
                let (y, c) = ast::pick(side == 0, (t.a, t.b), (t.b, t.a));
                if c == VNONE || !self.inv_expr(b, c, INV_DEPTH) || is_const(b, c) {
                    continue;
                }
                let (s, k0, b0) = self.affine(b, ptr, y, q);
                if s != 0xFF && k0 == 0 && b0 == VNONE {
                    return (s, 0u64, c);
                }
            }
        }
        if k == u64::MAX {
            return (0xFFu8, 0u64, VNONE);
        }
        if t.a == q && t.op == O_SHL && k >= 1 && k < 16 {
            return (k as u8, 0u64, VNONE);
        }
        if t.a == q && t.op == O_MUL && k >= 2 && k <= 0x8000 && (k & k - 1) == 0 {
            return (k.trailing_zeros() as u8, 0u64, VNONE);
        }
        if (t.op == O_ADD || t.op == O_OR) && k < 0x80000000 && bits == type_bits(b.type_of(q), ptr) {
            let (s, c, b0) = self.affine(b, ptr, t.a, q);
            if s != 0xFF && c == 0 && b0 == VNONE && (t.op == O_ADD || k < 1u64 << s as u64) {
                return (s, k, VNONE);
            }
        }
        return (0xFFu8, 0u64, VNONE);
    }

    // Whether a branch on the guard `version` would make (`gx`, `gy`, `gcond`) already enters preheader
    // `p` where the guard fails: the loop is the copy that keeps its checks. Where it holds, the checks
    // hold too.
    const fn guarded(self: &Self, b: &Body, p: u32) bool {
        for k in 0..b.blocks.len() {
            let t = term(b, k as u32);
            if t.op == O_BR && b.edge_target(t.c) == p && b.edge_target(t.b) != p && self.is_guard(b, t.a) {
                return true;
            }
        }
        return false;
    }

    // `(s, k, c)` when `x` is `(q << s + c) - k` (`affine`, `c` from before the loop, `k` a constant from 1):
    // the counter's `q << s` plus `c - k`, the same value modulo the type's range. `(0xFF, 0, VNONE)` else.
    fn base_less(self: &Self, b: &Body, ptr: u32, x: Value, q: Value) (u8, u64, Value) {
        let none = (0xFFu8, 0u64, VNONE);
        if x == VNONE || (x & (VPARAM | VFLAG)) != 0 || !self.defined_in(x) || b.insts[x as usize].op != O_SUB || !is_const(
            b,
            b.insts[x as usize].b,
        ) {
            return none;
        }
        let k = raw_const(b, b.insts[x as usize].b) & mask_of(type_bits(b.type_of(x), ptr));
        let (s, c, base) = self.affine(b, ptr, b.insts[x as usize].a, q);
        if s == 0xFF || c != 0 || base == VNONE || k == 0 {
            return none;
        }
        return (s, k, base);
    }

    // The bound of index `x` of the loop by its form, whatever the values it reads: `(c, k, below)` with
    // `x <=u c` (`x <u c` where `below`) for `c` from before the loop (`x & c`, `x % c`), or `c` VNONE and
    // `x <=u k` for a constant `k` below the type's greatest value (`cap_const`: a mask, a remainder, a
    // shift, a narrow value extended). `(VNONE, u64::MAX, false)` else.
    fn capped(self: &Self, b: &Body, ptr: u32, x: Value) (Value, u64, bool) {
        let none = (VNONE, u64::MAX, false);
        if x == VNONE || (x & (VPARAM | VFLAG)) != 0 || !self.defined_in(x) || is_vec(b.insts[x as usize].ty) || !is_int(
            b.insts[x as usize].ty,
        ) || b.insts[x as usize].ty == T_I128 {
            return none;
        }
        let t = b.insts[x as usize];
        // A bound of 2^31 or more (a 32-bit value, a 64-bit one shifted by less than 33) leaves a guard that
        // only a slice of 2^31 elements or more passes: no copy for it.
        let k = cap_const(b, ptr, x, 4);
        if k < mask_of(type_bits(t.ty, ptr)) && k < 1u64 << 31 {
            return (VNONE, k, false);
        }
        if t.op == O_AND || t.op == O_UREM {
            for side in 0..2u32 {
                let c = ast::pick(side == 0, t.b, t.a);
                if t.op == O_UREM && side == 1 {
                    break;
                }
                if c != VNONE && (c & VFLAG) == 0 && !self.defined_in(c) && !is_const(b, c) {
                    return (c, 0u64, t.op == O_UREM);
                }
            }
        }
        return none;
    }

    // `(q, n)` when latch `u` of loop `h` branches on `q + 1 <u n` (or its negation) into the header,
    // its other edge leaving, `q` a header parameter that the back edge steps by 1 and `n` from before the
    // loop: below `n` in every iteration after the first. `(VNONE, VNONE)` else.
    const fn rotated_test(self: &mut Self, b: &Body, h: u32, u: u32) (Value, Value) {
        let none = (VNONE, VNONE);
        let t = term(b, u);
        if t.op != O_BR || (t.a & (VPARAM | VFLAG)) != 0 || t.a == VNONE || b.edge_target(t.b) == b.edge_target(t.c) {
            return none;
        }
        let to_b = b.edge_target(t.b) == h;
        if !to_b && b.edge_target(t.c) != h || self.inl[b.edge_target(ast::pick(to_b, t.c, t.b)) as usize] {
            return none;
        }
        let c = b.insts[t.a as usize];
        if c.op != O_ICMP || is_vec(b.type_of(c.a)) {
            return none;
        }
        // `x <u n` on the edge into the header.
        let (x, n) = if c.aux == C_ULT && to_b || c.aux == C_UGE && !to_b {
            (c.a, c.b)
        } else if c.aux == C_UGT && to_b || c.aux == C_ULE && !to_b {
            (c.b, c.a)
        } else {
            return none;
        };
        if n == VNONE || self.defined_in(n) {
            return none;
        }
        let back = ast::pick(to_b, t.b, t.c);
        let hb = b.blocks[h as usize];
        for qi in 0..hb.param_len as u32 {
            let q = VPARAM | hb.param_start + qi;
            if b.edge_arg(back, qi) == x && self.steps_by_one(b, h, u, q, qi) {
                return (q, n);
            }
        }
        return none;
    }

    // Whether `v` is the same in every iteration: defined outside the loop, or a sum or difference of such
    // values the loop computes (a sum of invariants reassociated in the loop, until a walk moves it out),
    // at most `d` deep.
    fn inv_expr(self: &Self, b: &Body, v: Value, d: u32) bool {
        if v == VNONE || (v & VFLAG) != 0 {
            return false;
        }
        if !self.defined_in(v) {
            return true;
        }
        if d == 0 || (v & VPARAM) != 0 {
            return false;
        }
        let t = b.insts[v as usize];
        return (t.op == O_ADD || t.op == O_SUB) && is_int(t.ty) && !is_vec(t.ty) && self.inv_expr(b, t.a, d - 1) && self.inv_expr(
            b,
            t.b,
            d - 1,
        );
    }

    // Value `v` (`inv_expr`, or VNONE) where a guard before the loop reads it: itself when defined outside
    // the loop, else its sum or difference made again at the end of the instructions (location `l`).
    fn inv_copy(self: &Self, b: &mut Body, v: Value, l: u32) Value {
        if v == VNONE || !self.defined_in(v) {
            return v;
        }
        let t = b.insts[v as usize];
        let x = self.inv_copy(b, t.a, l);
        let y = self.inv_copy(b, t.b, l);
        return vpush(b, bin(t.op, t.ty, x, y), l);
    }

    // `(w, c, k)` when `x` is `q * w + c` (either order), `w` from before the loop, `c` a value from before
    // it (`k` 0) or a constant `k` (`c` VNONE), or `q * w` (both none). `(VNONE, VNONE, 0)` else.
    fn scaled(self: &Self, b: &Body, ptr: u32, x: Value, q: Value) (Value, Value, u64) {
        let none = (VNONE, VNONE, 0u64);
        if x == VNONE || (x & (VPARAM | VFLAG)) != 0 || !self.defined_in(x) {
            return none;
        }
        let t = b.insts[x as usize];
        let is_mul = |v: Value| (v & (VPARAM | VFLAG)) == 0 && v != VNONE && b.insts[v as usize].op == O_MUL;
        let (m, c) = if t.op == O_MUL {
            (x, VNONE)
        } else if t.op == O_ADD && is_mul(t.a) {
            (t.a, t.b)
        } else if t.op == O_ADD && is_mul(t.b) {
            (t.b, t.a)
        } else {
            return none;
        };
        if c != VNONE && ((c & VFLAG) != 0 || self.defined_in(c)) || !is_mul(m) {
            return none;
        }
        let mt = b.insts[m as usize];
        let w = if mt.a == q {
            mt.b
        } else if mt.b == q {
            mt.a
        } else {
            return none;
        };
        if w == VNONE || (w & VFLAG) != 0 || self.defined_in(w) {
            return none;
        }
        if c != VNONE && is_const(b, c) {
            return (w, VNONE, raw_const(b, c) & mask_of(type_bits(t.ty, ptr)));
        }
        return (w, c, 0u64);
    }

    // The guard's comparison `k` of a check of `q * w + c` (`gmul`): `(n - 1) * w + c <u len`, the
    // product and the sum checked; where either wraps, the type's greatest value, which no length
    // exceeds. Below `n` the loop runs; with `n` 0 it does not.
    fn scaled_guard(self: &mut Self, b: &mut Body, k: usize, l0: u32) Value {
        let n = self.gx[k];
        let ty = b.type_of(n);
        let one = vpush(b, iconst_of(ty, 1), l0);
        let nm = vpush(b, bin(O_SUB, ty, n, one), l0);
        let pr = vpush(b, Inst { op: O_MULO, ty: ty, aux: 0, a: nm, b: self.gmul[k], c: VNONE }, l0);
        let mut bad = VFLAG | pr;
        let mut sum = pr;
        let c = if self.gbase[k] != VNONE {
            self.gbase[k]
        } else if self.goff[k] != 0 {
            vpush(b, iconst_of(ty, self.goff[k]), l0)
        } else {
            VNONE
        };
        if c != VNONE {
            sum = vpush(b, Inst { op: O_ADDO, ty: ty, aux: 0, a: pr, b: c, c: VNONE }, l0);
            bad = vpush(b, Inst { op: O_OR, ty: T_I8, aux: 0, a: bad, b: VFLAG | sum, c: 0 }, l0);
        }
        let top = vpush(b, iconst_of(ty, mask_of(type_bits(ty, 8))), l0);
        let last = vpush(b, Inst { op: O_SELECT, ty: ty, aux: 0, a: bad, b: top, c: sum }, l0);
        return vpush(b, Inst { op: O_ICMP, ty: T_I8, aux: C_ULT, a: last, b: self.gy[k], c: 0 }, l0);
    }

    // `c` when `x` is `q - c`, `c` a value from before loop `h` (latch `u`) that is no constant, `q` a header
    // parameter that steps by 1: under the loop's test `q <u n` no step wraps, so every `q` is at least `c`
    // where the start is (the guard tests it). VNONE else.
    const fn counted_from_value(self: &mut Self, b: &Body, h: u32, u: u32, x: Value, q: Value) Value {
        if x == VNONE || (x & (VPARAM | VFLAG)) != 0 || !self.defined_in(x) || b.insts[x as usize].op != O_SUB || b.insts[x as usize].a != q {
            return VNONE;
        }
        let c = b.insts[x as usize].b;
        let qi = (q & ~VPARAM) - b.blocks[h as usize].param_start;
        if c == VNONE || (c & VFLAG) != 0 || self.defined_in(c) || is_const(b, c) || !self.steps_by_one(b, h, u, q, qi) {
            return VNONE;
        }
        return c;
    }

    // `k` when `x` is `q - k` (a constant from 1), `q` header parameter `qi` of loop `h` (preheader `p`,
    // latch `u`) that starts at a constant of at least `k` and steps by 1: under the loop's test `q <u n`
    // no step wraps, so every `q` is at least `k`. 0 else.
    const fn counted_from(self: &mut Self, b: &Body, h: u32, p: u32, u: u32, x: Value, q: Value) u64 {
        if x == VNONE || (x & (VPARAM | VFLAG)) != 0 || !self.defined_in(x) || b.insts[x as usize].op != O_SUB || b.insts[x as usize].a != q || !is_const(
            b,
            b.insts[x as usize].b,
        ) {
            return 0;
        }
        let k = raw_const(b, b.insts[x as usize].b) & mask_of(type_bits(b.type_of(q), 8));
        let hb = b.blocks[h as usize];
        let qi = (q & ~VPARAM) - hb.param_start;
        let init = b.edge_arg(term(b, p).a, qi);
        if k == 0 || k >= 1u64 << 31 || !is_const(b, init) || (raw_const(b, init) & mask_of(type_bits(b.type_of(q), 8))) < k || !self.steps_by_one(
            b,
            h,
            u,
            q,
            qi,
        ) {
            return 0;
        }
        return k;
    }

    // Whether `v` is the guard `version` makes: the comparisons in order, joined by `and`.
    const fn is_guard(self: &Self, b: &Body, v: Value) bool {
        let mut c = v;
        let mut k = self.gx.len();
        // Each step reads one comparison.
        while k > 0 {
            k -= 1;
            if (c & (VPARAM | VFLAG)) != 0 || c == VNONE {
                return false;
            }
            let mut t = b.insts[c as usize];
            if k != 0 {
                if t.op != O_AND || (t.b & (VPARAM | VFLAG)) != 0 || t.b == VNONE {
                    return false;
                }
                c = t.a;
                t = b.insts[t.b as usize];
            }
            if t.op != O_ICMP || t.aux != self.gcond || t.a != self.gx[k] || t.b != self.gy[k] {
                return false;
            }
        }
        return true;
    }

    // The constant the back edge from latch `u` to `h` adds to header parameter `q` (its `qi`-th), in the
    // parameter's width; 0 for another value.
    const fn step_of(self: &Self, b: &Body, h: u32, u: u32, q: Value, qi: u32) u64 {
        let e = back_edge(b, h, u);
        if e == NONE {
            return 0;
        }
        let nv = b.edge_arg(e, qi);
        if (nv & (VPARAM | VFLAG)) != 0 || nv == VNONE {
            return 0;
        }
        let si = b.insts[nv as usize];
        if si.op != O_ADD && si.op != O_ADDO || si.a != q || !is_const(b, si.b) {
            return 0;
        }
        return raw_const(b, si.b) & mask_of(type_bits(b.type_of(q), 8));
    }

    // Whether the back edge from latch `u` to `h` passes header parameter `q` (its `qi`-th) plus 1.
    const fn steps_by_one(self: &Self, b: &Body, h: u32, u: u32, q: Value, qi: u32) bool {
        return self.step_of(b, h, u, q, qi) == 1;
    }

    // Whether header `h` (latch `u`, not `novec`) is `x = zext q; c = x <u n; br c` into the loop, `q` a
    // parameter narrower than `n` stepping by 1 and `n` from outside the loop: `zext q <u n` is `q <u trunc n`
    // where `n` is at most `q`'s greatest value (the counter cannot wrap there), so `version` makes a copy
    // that tests `q`. Sets `wq`, `wty`, `wtop`, `wn`.
    const fn narrow_head(self: &mut Self, b: &Body, h: u32, u: u32) bool {
        let hb = b.blocks[h as usize];
        if hb.len != 3 || (hb.flags & BLOCK_NOVEC) != 0 || u == h {
            return false;
        }
        let x = b.insts[hb.start as usize];
        let c = b.insts[(hb.start + 1) as usize];
        let t = b.insts[(hb.start + 2) as usize];
        if x.op != O_ZEXT || c.op != O_ICMP || t.op != O_BR || t.a != hb.start + 1 || !self.inl[b.edge_target(t.b) as usize] || self.inl[b.edge_target(
            t.c,
        ) as usize] || b.edge_nargs(t.b) != 0 {
            return false;
        }
        let n = if c.aux == C_ULT && c.a == hb.start {
            c.b
        } else if c.aux == C_UGT && c.b == hb.start {
            c.a
        } else {
            VNONE
        };
        let q = x.a;
        if n == VNONE || self.defined_in(n) || (q & VPARAM) == 0 || (q & ~VPARAM) < hb.param_start || (q & ~VPARAM) >= hb.param_start + hb.param_len as u32 {
            return false;
        }
        let qt = b.type_of(q);
        let bits = type_bits(qt, 8);
        if !is_int(qt) || bits >= type_bits(b.type_of(n), 8) || bits >= 64 || b.type_of(n) != x.ty {
            return false;
        }
        let qi = (q & ~VPARAM) - hb.param_start;
        if !self.steps_by_one(b, h, u, q, qi) {
            return false;
        }
        self.wq = qi;
        self.wty = qt;
        self.wtop = (1u64 << bits as u64) - 1;
        self.wn = n;
        return true;
    }

    // Whether the back edge of loop `h` from `u` passes `q - 1` (`down_by_one`) as `q` (header parameter `qi`).
    const fn steps_down(self: &Self, b: &Body, h: u32, u: u32, q: Value, qi: u32) bool {
        let e = back_edge(b, h, u);
        if e == NONE {
            return false;
        }
        let nv = b.edge_arg(e, qi);
        return (nv & (VPARAM | VFLAG)) == 0 && nv != VNONE && down_by_one(b, b.insts[nv as usize], q);
    }

    // Whether `x` is `q - 1` (`down_by_one`), defined in the loop.
    const fn down_of(self: &Self, b: &Body, x: Value, q: Value) bool {
        return x != VNONE && (x & (VPARAM | VFLAG)) == 0 && self.defined_in(x) && down_by_one(b, b.insts[x as usize], q);
    }

    // A branch of loop `h` on a value defined outside it, not a constant (VNONE: none): unswitching
    // copies the loop for each side. Sets `fixes` and `fside` to that branch.
    fn invariant_branch(self: &mut Self, b: &Body) Value {
        self.fixes.truncate(0);
        self.fside.truncate(0);
        self.gx.truncate(0);
        self.gy.truncate(0);
        for j in 0..self.lblocks.len() {
            let k = self.lblocks[j];
            let t = term(b, k);
            if t.op != O_BR || t.a == VNONE || self.defined_in(t.a) || is_const(b, t.a) {
                continue;
            }
            // Each side's copy jumps to that side.
            self.fixes.push(k);
            self.fside.push(0);
            return t.a;
        }
        return VNONE;
    }

    // Whether `checks`' loop `h`, latch `u`, takes `clip` (`dpre`, `dpost`: the dominator tree's numbers):
    // a value it carries besides the counter (a reduction: the loop with the checks keeps no copy of its
    // recurrence, which pays for the lengths that stay live through the copy), an exit test `q <u n`, no
    // wrap test, every check of `q + c` with a length of `n`'s type, each in a block every iteration that
    // reaches the latch runs (one that dominates it).
    const fn clip_ok(self: &Self, b: &Body, h: u32, u: u32, dpre: []u32, dpost: []u32) bool {
        if b.blocks[h as usize].param_len < 2 || !self.gplain || self.gcmp != C_ULT || self.grev || self.hn.len() != 0 || self.gq != NONE || self.gn == VNONE {
            return false;
        }
        for k in 0..self.gy.len() {
            if self.gy[k] == VNONE || b.type_of(self.gy[k]) != b.type_of(self.gn) {
                return false;
            }
        }
        for j in 0..self.fixes.len() {
            let k = self.fixes[j] as usize;
            if k >= dpre.len() || u as usize >= dpre.len() || !(dpre[k] <= dpre[u as usize] && dpost[u as usize] <= dpost[k]) {
                return false;
            }
        }
        return true;
    }

    // `version` of loop `h` (preheader `p`) that `clip_ok` takes, its copy `hc` made without the checks:
    // no guard. The copy runs while the counter is below `m`, the least of the exit test's bound `n` and
    // each check's `len > c ? len - c : 0`, where every check holds; its exit enters the loop with the
    // checks where `m < n` (`q + c` at `len` there or `c` past it, so that check fails in that iteration:
    // the loop's back edge never runs, an `unreachable`), else the loop's exit (LLVM's inductive range
    // check elimination).
    fn clip(self: &mut Self, b: &mut Body, h: u32, p: u32, hc: u32) {
        let hb = b.blocks[h as usize];
        let l0 = b.locs[hb.start as usize];
        let n = self.gn;
        let ty = b.type_of(n);
        let gb = b.blocks.len() as u32;
        let ps = b.params.len() as u32;
        for q in 0..hb.param_len as u32 {
            let pt = b.params[(hb.param_start + q) as usize];
            b.params.push(pt);
        }
        let start = b.insts.len() as u32;
        let mut m = n;
        for k in 0..self.gy.len() {
            let mut y = self.gy[k];
            if self.goff[k] != 0 || self.gbase[k] != VNONE {
                self.gbase[k] = self.inv_copy(b, self.gbase[k], l0);
                let c0 = if self.gbase[k] != VNONE {
                    self.gbase[k]
                } else {
                    vpush(b, iconst_of(ty, self.goff[k]), l0)
                };
                let zero = vpush(b, iconst_of(ty, 0), l0);
                let gt = vpush(b, Inst { op: O_ICMP, ty: T_I8, aux: C_UGT, a: y, b: c0, c: 0 }, l0);
                let s1 = vpush(b, bin(O_SUB, ty, y, c0), l0);
                y = vpush(b, Inst { op: O_SELECT, ty: ty, aux: 0, a: gt, b: s1, c: zero }, l0);
            }
            let lt = vpush(b, Inst { op: O_ICMP, ty: T_I8, aux: C_ULT, a: y, b: m, c: 0 }, l0);
            m = vpush(b, Inst { op: O_SELECT, ty: ty, aux: 0, a: lt, b: y, c: m }, l0);
        }
        self.args.truncate(0);
        for q in 0..hb.param_len as u32 {
            self.args.push(VPARAM | ps + q);
        }
        let ein = b.edge(gb + 1, &self.args);
        let _ = vpush(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: ein, b: 0, c: 0 }, l0);
        self.close_block(b, gb, start, ps, hb.param_len, hb.flags, p);
        self.jump_block(b, hc, h, p);
        self.jump_block(b, h, h, p);
        let pe = term(b, p).a;
        b.pool[pe as usize] = gb;
        b.blocks.index_mut(gb as usize + 2).flags |= BLOCK_UNLIKELY;
        b.blocks.index_mut(h as usize).flags |= BLOCK_NOVEC;
        // The copy's exit test against `m`.
        let cb = b.blocks[hc as usize];
        let ti = (cb.start + cb.len - 1) as usize;
        let mut tc = b.insts[ti];
        let ci = b.insts[tc.a as usize];
        b.insts.index_mut(tc.a as usize).a = ast::pick(ci.a == n, m, ci.a);
        b.insts.index_mut(tc.a as usize).b = ast::pick(ci.b == n, m, ci.b);
        // Its exit into a block that tests `m < n`: the loop with the checks at the copy's values, else
        // the exit.
        let eo = ast::pick(self.gin, tc.c, tc.b);
        let et = b.edge_target(eo);
        let na = b.edge_nargs(eo);
        let tb = b.blocks.len() as u32;
        let tps = b.params.len() as u32;
        for q in 0..hb.param_len as u32 {
            let pt = b.params[(hb.param_start + q) as usize];
            b.params.push(pt);
        }
        let eb = b.blocks[et as usize];
        for q in 0..na {
            let pt = b.params[(eb.param_start + q) as usize];
            b.params.push(pt);
        }
        let start2 = b.insts.len() as u32;
        let lt = vpush(b, Inst { op: O_ICMP, ty: T_I8, aux: C_ULT, a: m, b: n, c: 0 }, l0);
        self.args.truncate(0);
        for q in 0..hb.param_len as u32 {
            self.args.push(VPARAM | tps + q);
        }
        let e1 = b.edge(gb + 2, &self.args);
        self.args.truncate(0);
        for q in 0..na {
            self.args.push(VPARAM | tps + hb.param_len as u32 + q);
        }
        let e2 = b.edge(et, &self.args);
        let _ = vpush(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: lt, b: e1, c: e2 }, l0);
        self.close_block(b, tb, start2, tps, hb.param_len + na as u16, cb.flags, p);
        self.args.truncate(0);
        for q in 0..hb.param_len as u32 {
            self.args.push(VPARAM | cb.param_start + q);
        }
        for q in 0..na {
            self.args.push(b.edge_arg(eo, q));
        }
        let ne = b.edge(tb, &self.args);
        if self.gin {
            tc.c = ne;
        } else {
            tc.b = ne;
        }
        b.insts[ti] = tc;
        // The back edge of the loop with the checks: unreachable.
        let ub = b.blocks.len() as u32;
        let start3 = b.insts.len() as u32;
        let _ = vpush(b, Inst { op: O_UNREACHABLE, ty: T_NONE, aux: 0, a: VNONE, b: VNONE, c: VNONE }, l0);
        self.close_block(b, ub, start3, b.params.len() as u32, 0, hb.flags | BLOCK_UNLIKELY, p);
        let u = self.gu;
        let ub2 = b.blocks[u as usize];
        let ui = (ub2.start + ub2.len - 1) as usize;
        let mut tu = b.insts[ui];
        let none: [Value; 0] = [];
        let to_u = b.edge(ub, none[0..0]);
        if tu.op == O_JMP && b.edge_target(tu.a) == h {
            tu.a = to_u;
        } else if tu.op == O_BR {
            if b.edge_target(tu.b) == h {
                tu.b = to_u;
            }
            if b.edge_target(tu.c) == h {
                tu.c = to_u;
            }
        }
        b.insts[ui] = tu;
    }

    // Block `k` of the instructions from `start` on and `n` parameters from `ps` (flags `fl`), dominated as
    // `p` is: the per-block and per-instruction tables too.
    fn close_block(self: &mut Self, b: &mut Body, k: u32, start: u32, ps: u32, n: u16, fl: u16, p: u32) {
        let len = b.insts.len() as u32 - start;
        if b.inl.len() != 0 {
            b.inl.resize_default(b.inl.len() + len as usize);
        }
        b.blocks.push(Block { start: start, len: len, param_start: ps, param_len: n, flags: fl });
        if b.counts.len() + 1 == b.blocks.len() {
            let cc = if (fl & (BLOCK_RARE | BLOCK_UNLIKELY)) != 0 {
                0u64
            } else if p as usize < b.counts.len() {
                b.counts[p as usize]
            } else {
                0u64
            };
            b.counts.push(cc);
        }
        for _ in 0..len {
            self.owner.push(k);
        }
        for _ in 0..n {
            self.powner.push(k);
        }
        self.inl.push(false);
        self.proxy.push(self.proxy[p as usize]);
    }

    // Whether value `x` of a block that starts at `sa` and holds `n` instructions is `y` of one that starts
    // at `sb`: the same value defined before both (or two loads of one block that read the same memory,
    // nothing between them writing any), or the same instruction of each.
    const fn same_val(self: &Self, b: &Body, x: Value, y: Value, sa: u32, sb: u32, n: u32) bool {
        let xi = x & ~VFLAG;
        let yi = y & ~VFLAG;
        let ina = x != VNONE && (x & VPARAM) == 0 && xi >= sa && xi < sa + n;
        let inb = y != VNONE && (y & VPARAM) == 0 && yi >= sb && yi < sb + n;
        if ina || inb {
            return ina && inb && (x & VFLAG) == (y & VFLAG) && xi - sa == yi - sb;
        }
        if x == y {
            return true;
        }
        if (x & (VPARAM | VFLAG)) != 0 || (y & (VPARAM | VFLAG)) != 0 || x == VNONE || y == VNONE || self.owner[x as usize] != self.owner[y as usize] {
            return false;
        }
        let tx = b.insts[x as usize];
        let ty = b.insts[y as usize];
        if tx.op != O_LOAD || ty.op != tx.op || ty.ty != tx.ty || ty.aux != tx.aux || ty.a != tx.a || ty.c != tx.c {
            return false;
        }
        let (lo, hi) = if x < y {
            (x, y)
        } else {
            (y, x)
        };
        for j in lo + 1..hi {
            let f = op_form(b.insts[j as usize].op);
            if f != F_IMM && f != F_UN && f != F_BIN && f != F_CMP && f != F_TRI && f != F_PTRADD && f != F_LOAD {
                return false;
            }
        }
        return true;
    }

    // Merge the sides `a` and `b` (the taken one first) of the branch of block `k` on `g`, defined before
    // loop `h`: blocks without parameters that only that branch enters, of the same instructions but at
    // one (`same_val`), each jumping to one block with the same arguments; the one that differs reads an
    // integer constant (`ka` and `kb`) where the other's reads its own, or adds one constant where the other
    // subtracts one. The constants (added: the subtracted one negated) and their select on `g` go into a
    // block before `h`, which the preheader `p` enters; `k` jumps to `a`, which reads the select there.
    // Whether it did.
    fn merge_sides(self: &mut Self, b: &mut Body, h: u32, p: u32, g: Value) bool {
        let k = self.fixes[0];
        let t = term(b, k);
        let sa = b.edge_target(t.b);
        let sb = b.edge_target(t.c);
        if t.op != O_BR || sa == sb || sa == h || sb == h || !self.inl[sa as usize] || !self.inl[sb as usize] || b.edge_nargs(
            t.b,
        ) != 0 || b.edge_nargs(t.c) != 0 {
            return false;
        }
        // Each side's one entry is the branch.
        let mut na = 0u32;
        let mut nb = 0u32;
        for j in 0..self.lblocks.len() {
            b.succ_edges(term(b, self.lblocks[j]), &mut self.edges);
            for e in 0..self.edges.len() {
                let x = b.edge_target(self.edges[e]);
                na += ast::pick(x == sa, 1u32, 0u32);
                nb += ast::pick(x == sb, 1u32, 0u32);
            }
        }
        let ba = b.blocks[sa as usize];
        let bb = b.blocks[sb as usize];
        if na != 1 || nb != 1 || ba.len != bb.len || ba.param_len != 0 || bb.param_len != 0 {
            return false;
        }
        let n = ba.len;
        let ta = b.insts[(ba.start + n - 1) as usize];
        let tb = b.insts[(bb.start + n - 1) as usize];
        if ta.op != O_JMP || tb.op != O_JMP || b.edge_target(ta.a) != b.edge_target(tb.a) || b.edge_nargs(ta.a) != b.edge_nargs(
            tb.a,
        ) {
            return false;
        }
        for q in 0..b.edge_nargs(ta.a) {
            if !self.same_val(b, b.edge_arg(ta.a, q), b.edge_arg(tb.a, q), ba.start, bb.start, n) {
                return false;
            }
        }
        // The one instruction that differs (`at`), the operand its select replaces (`slot`: 0, 1 or 2 for
        // `a`, `b`, `c`), and the constants each side reads there.
        let mut at = NONE;
        let mut slot = 0u32;
        let mut ka = 0u64;
        let mut kb = 0u64;
        let mut kty = T_NONE;
        let mut flip = false;
        for m in 0..n - 1 {
            let x = b.insts[(ba.start + m) as usize];
            let y = b.insts[(bb.start + m) as usize];
            let f = op_form(x.op);
            if f != F_IMM && f != F_UN && f != F_BIN && f != F_CMP && f != F_TRI && f != F_PTRADD && f != F_LOAD && f != F_STORE || op_form(
                y.op,
            ) != f {
                return false;
            }
            let vals = f == F_UN || f == F_BIN || f == F_CMP || f == F_TRI || f == F_PTRADD || f == F_LOAD || f == F_STORE;
            let two = f == F_BIN || f == F_CMP || f == F_TRI || f == F_PTRADD || f == F_STORE;
            let sa0 = !vals || self.same_val(b, x.a, y.a, ba.start, bb.start, n);
            let sb0 = !two || self.same_val(b, x.b, y.b, ba.start, bb.start, n);
            let sc0 = if f == F_TRI {
                self.same_val(b, x.c, y.c, ba.start, bb.start, n)
            } else {
                x.c == y.c
            };
            let raw = f != F_IMM || x.a == y.a && x.b == y.b;
            if x.op == y.op && x.ty == y.ty && x.aux == y.aux && sa0 && sb0 && sc0 && raw {
                continue;
            }
            if at != NONE {
                return false;
            }
            at = m;
            let addsub = x.op == O_ADD && y.op == O_SUB || x.op == O_SUB && y.op == O_ADD;
            if addsub && x.ty == y.ty && is_int(x.ty) && !is_vec(x.ty) && x.aux == y.aux && sa0 && is_const(b, x.b) && is_const(
                b,
                y.b,
            ) {
                // x - c adds -c.
                flip = true;
                slot = 1;
                kty = x.ty;
                ka = ast::pick(x.op == O_ADD, raw_const(b, x.b), 0u64.wrapping_sub(raw_const(b, x.b)));
                kb = ast::pick(y.op == O_ADD, raw_const(b, y.b), 0u64.wrapping_sub(raw_const(b, y.b)));
                continue;
            }
            if x.op != y.op || x.ty != y.ty || x.aux != y.aux || f != F_BIN && f != F_CMP && f != F_TRI && f != F_STORE || f != F_TRI && x.c != y.c {
                return false;
            }
            // One operand: two constants, the rest the same.
            let (ox, oy, s) = if !sa0 && sb0 && sc0 {
                (x.a, y.a, 0u32)
            } else if sa0 && !sb0 && sc0 {
                (x.b, y.b, 1u32)
            } else if sa0 && sb0 && !sc0 && f == F_TRI {
                (x.c, y.c, 2u32)
            } else {
                return false;
            };
            if !is_const(b, ox) || !is_const(b, oy) || b.insts[ox as usize].ty != b.insts[oy as usize].ty {
                return false;
            }
            slot = s;
            kty = b.insts[ox as usize].ty;
            ka = raw_const(b, ox);
            kb = raw_const(b, oy);
        }
        if at == NONE {
            return false;
        }
        // The select's block before the loop, with the header's parameters.
        let hb = b.blocks[h as usize];
        let l0 = b.locs[hb.start as usize];
        let sk = b.blocks.len() as u32;
        let ps = b.params.len() as u32;
        for q in 0..hb.param_len as u32 {
            let pt = b.params[(hb.param_start + q) as usize];
            b.params.push(pt);
        }
        let start = b.insts.len() as u32;
        let ca = vpush(b, iconst_of(kty, ka), l0);
        let cb = vpush(b, iconst_of(kty, kb), l0);
        let sel = vpush(b, Inst { op: O_SELECT, ty: kty, aux: 0, a: g, b: ca, c: cb }, l0);
        self.args.truncate(0);
        for q in 0..hb.param_len as u32 {
            self.args.push(VPARAM | ps + q);
        }
        let e = b.edge(h, &self.args);
        let _ = vpush(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e, b: 0, c: 0 }, l0);
        let pf = b.blocks[p as usize].flags;
        self.close_block(b, sk, start, ps, hb.param_len, pf, p);
        let pe = term(b, p).a;
        b.pool[pe as usize] = sk;
        // The side that stays reads the select.
        let ai = (ba.start + at) as usize;
        let mut x = b.insts[ai];
        if flip {
            x.op = O_ADD;
        }
        if slot == 0 {
            x.a = sel;
        } else if slot == 1 {
            x.b = sel;
        } else {
            x.c = sel;
        }
        b.insts[ai] = x;
        fix_branch(b, k, 0);
        return true;
    }

    // Version loop `h` (preheader `p`): a copy of it whose back edge enters its own header, and a guard
    // block the preheader enters instead, which enters the copy when the guard holds and the loop
    // otherwise, each through a block that only jumps (its preheader). The guard is `g`, or with VNONE the
    // conjunction of `gx[k] <=u gy[k]`. In the copy each branch of `fixes` jumps to its `fside` side; with
    // `g` the loop's jumps to the other side.
    fn version(self: &mut Self, b: &mut Body, h: u32, p: u32, g: Value) {
        let first = b.blocks.len() as u32;
        let nl = self.lblocks.len() as u32;
        fill(&mut self.bmap, b.blocks.len(), NONE);
        for x in 0..nl {
            self.bmap[self.lblocks[x as usize] as usize] = first + x;
        }
        let hc = first + self.lpos(h);
        self.copy(b, h, hc);
        for j in 0..self.fixes.len() {
            let k = self.fixes[j];
            let side = self.fside[j];
            fix_branch(b, self.bmap[k as usize], side);
            if g != VNONE {
                fix_branch(b, k, 1 - side);
            }
        }
        if g == VNONE && self.gclip {
            self.clip(b, h, p, hc);
            return;
        }
        // The guard block: the header's parameters, the guard, the branch.
        let hb = b.blocks[h as usize];
        let gb = b.blocks.len() as u32;
        let ps = b.params.len() as u32;
        for q in 0..hb.param_len as u32 {
            let pt = b.params[(hb.param_start + q) as usize];
            b.params.push(pt);
        }
        let start = b.insts.len() as u32;
        let l0 = b.locs[hb.start as usize];
        let mut gv = g;
        // The least of two bounds of an exit test (`offset_head`), for a guard's VNONE `n` (counting down, `n`
        // is VNONE and the guard reads the start).
        let mut hmin = VNONE;
        if self.asink {
            gv = self.apart_guard(b, hb, ps, l0);
        } else if self.wq != NONE {
            // `narrow_head`: the bound fits the counter; the copy's test is the counter's own.
            let top = vpush(b, iconst_of(b.type_of(self.wn), self.wtop), l0);
            gv = vpush(b, Inst { op: O_ICMP, ty: T_I8, aux: C_ULE, a: self.wn, b: top, c: 0 }, l0);
            let tn = vpush(b, Inst { op: O_TRUNC, ty: self.wty, aux: 0, a: self.wn, b: VNONE, c: VNONE }, l0);
            let cb = b.blocks[hc as usize];
            b.insts[(cb.start + 1) as usize] = Inst {
                op: O_ICMP,
                ty: T_I8,
                aux: C_ULT,
                a: VPARAM | cb.param_start + self.wq,
                b: tn,
                c: 0,
            };
        } else if g == VNONE {
            for k in 0..self.gx.len() {
                // A base the loop computes from values before it (`inv_expr`), made again here.
                self.gbase[k] = self.inv_copy(b, self.gbase[k], l0);
                if self.gmul[k] != VNONE {
                    let c = self.scaled_guard(b, k, l0);
                    gv = if gv != VNONE {
                        vpush(b, Inst { op: O_AND, ty: T_I8, aux: 0, a: gv, b: c, c: 0 }, l0)
                    } else {
                        c
                    };
                    continue;
                }
                if self.gx[k] == VNONE && hmin == VNONE && !self.grev {
                    let lt = vpush(b, Inst { op: O_ICMP, ty: T_I8, aux: C_ULT, a: self.hn[0], b: self.hn[1], c: 0 }, l0);
                    let ty = b.type_of(self.hn[0]);
                    hmin = vpush(b, Inst { op: O_SELECT, ty: ty, aux: 0, a: lt, b: self.hn[0], c: self.hn[1] }, l0);
                }
                let mut y = self.gy[k];
                if y == VNONE {
                    // A sum of the counter wraps nowhere (`offset_head`): `n <= max - step`.
                    y = vpush(b, iconst_of(b.type_of(self.hn[0]), ~self.goff[k]), l0);
                } else if self.gsub[k] != 0 && self.gbase[k] == VNONE || self.gsubv[k] != VNONE {
                    // bound(len) = len + k, the type's greatest value where that wraps (`checks`).
                    let ty = b.type_of(y);
                    let top = mask_of(type_bits(ty, 8));
                    let all = vpush(b, iconst_of(ty, top), l0);
                    let (kv, lim) = if self.gsubv[k] != VNONE {
                        (self.gsubv[k], vpush(b, bin(O_SUB, ty, all, self.gsubv[k]), l0))
                    } else {
                        (vpush(b, iconst_of(ty, self.gsub[k]), l0), vpush(b, iconst_of(ty, top - self.gsub[k]), l0))
                    };
                    let ov = vpush(b, Inst { op: O_ICMP, ty: T_I8, aux: C_UGT, a: y, b: lim, c: 0 }, l0);
                    let s1 = vpush(b, bin(O_ADD, ty, y, kv), l0);
                    y = vpush(b, Inst { op: O_SELECT, ty: ty, aux: 0, a: ov, b: all, c: s1 }, l0);
                } else if self.gsh[k] != 0 || self.goff[k] != self.gred[k] || self.gbase[k] != VNONE {
                    // bound(len) = len > c ? ((len - c - 1) >> s) + 1 : 0 (`checks`), `c` less `gred`.
                    let ty = b.type_of(y);
                    let c0 = if self.gbase[k] != VNONE && self.gsub[k] != 0 {
                        let kv = vpush(b, iconst_of(ty, self.gsub[k]), l0);
                        vpush(b, bin(O_SUB, ty, self.gbase[k], kv), l0)
                    } else if self.gbase[k] != VNONE {
                        self.gbase[k]
                    } else {
                        vpush(b, iconst_of(ty, self.goff[k] - self.gred[k]), l0)
                    };
                    let zero = vpush(b, iconst_of(ty, 0), l0);
                    let gt = vpush(b, Inst { op: O_ICMP, ty: T_I8, aux: C_UGT, a: y, b: c0, c: 0 }, l0);
                    let mut s1 = vpush(b, bin(O_SUB, ty, y, c0), l0);
                    if self.gsh[k] != 0 {
                        let one = vpush(b, iconst_of(ty, 1), l0);
                        let cs = vpush(b, iconst_of(ty, self.gsh[k]), l0);
                        let d = vpush(b, bin(O_SUB, ty, s1, one), l0);
                        let s = vpush(b, bin(O_LSHR, ty, d, cs), l0);
                        s1 = vpush(b, bin(O_ADD, ty, s, one), l0);
                    }
                    y = vpush(b, Inst { op: O_SELECT, ty: ty, aux: 0, a: gt, b: s1, c: zero }, l0);
                }
                // Counting down from `i0`, the checks read `i0 - 1` at most: `i0 <= len`. A narrower `n`
                // extends to the length's width, as the checked index does.
                let mut x = if self.grev {
                    VPARAM | ps + self.gq
                } else if self.gx[k] == VNONE {
                    hmin
                } else {
                    self.gx[k]
                };
                if b.type_of(x) != b.type_of(y) {
                    x = vpush(b, Inst { op: O_ZEXT, ty: b.type_of(y), aux: 0, a: x, b: VNONE, c: VNONE }, l0);
                }
                let c = b.insts.len() as u32;
                b.insts.push(Inst { op: O_ICMP, ty: T_I8, aux: self.gcond, a: x, b: y, c: 0 });
                b.locs.push(l0);
                if gv != VNONE {
                    let a2 = b.insts.len() as u32;
                    b.insts.push(Inst { op: O_AND, ty: T_I8, aux: 0, a: gv, b: c, c: 0 });
                    b.locs.push(l0);
                    gv = a2;
                } else {
                    gv = c;
                }
            }
            for k in 0..self.ginv.len() {
                // A condition from before the loop, as the edge that does not fail takes it (`checks`).
                let c = if self.ginh[k] {
                    self.ginv[k]
                } else {
                    let one = vpush(b, iconst_of(T_I8, 1), l0);
                    vpush(b, Inst { op: O_XOR, ty: T_I8, aux: 0, a: self.ginv[k], b: one, c: 0 }, l0)
                };
                gv = if gv == VNONE {
                    c
                } else {
                    vpush(b, Inst { op: O_AND, ty: T_I8, aux: 0, a: gv, b: c, c: 0 }, l0)
                };
            }
            // An index its form bounds (`capped`): `cap <u len`, or `cap <=u len` for a bound it is below.
            for k in 0..self.cap_len.len() {
                let len = self.cap_len[k];
                let cv = if self.cap_v[k] != VNONE {
                    self.cap_v[k]
                } else {
                    vpush(b, iconst_of(b.type_of(len), self.cap_k[k]), l0)
                };
                let c = vpush(
                    b,
                    Inst { op: O_ICMP, ty: T_I8, aux: ast::pick(self.cap_x[k], C_ULE, C_ULT), a: cv, b: len, c: 0 },
                    l0,
                );
                gv = if gv != VNONE {
                    vpush(b, Inst { op: O_AND, ty: T_I8, aux: 0, a: gv, b: c, c: 0 }, l0)
                } else {
                    c
                };
            }
            if self.grot != NONE && gv != VNONE {
                // A rotated loop's first iteration runs before any test: its counter `q0 <u n`.
                let c = vpush(
                    b,
                    Inst { op: O_ICMP, ty: T_I8, aux: C_ULT, a: VPARAM | ps + self.grot, b: self.gn, c: 0 },
                    l0,
                );
                gv = vpush(b, Inst { op: O_AND, ty: T_I8, aux: 0, a: gv, b: c, c: 0 }, l0);
            }
            if self.gq != NONE && !self.grev && gv != VNONE {
                // `i != n` from at most `n`: every value below `n`.
                let c = vpush(
                    b,
                    Inst { op: O_ICMP, ty: T_I8, aux: C_ULE, a: VPARAM | ps + self.gq, b: self.gn, c: 0 },
                    l0,
                );
                gv = vpush(b, Inst { op: O_AND, ty: T_I8, aux: 0, a: gv, b: c, c: 0 }, l0);
            }
        }
        self.args.truncate(0);
        for q in 0..hb.param_len as u32 {
            self.args.push(VPARAM | ps + q);
        }
        // The two preheaders follow the guard block.
        let ein = b.edge(gb + 1, &self.args);
        let eout = b.edge(gb + 2, &self.args);
        b.insts.push(Inst { op: O_BR, ty: T_NONE, aux: 0, a: gv, b: ein, c: eout });
        b.locs.push(l0);
        let n = b.insts.len() as u32 - start;
        if b.inl.len() != 0 {
            b.inl.resize_default(b.inl.len() + n as usize);
        }
        b.blocks.push(Block { start: start, len: n, param_start: ps, param_len: hb.param_len, flags: hb.flags });
        push_count(b, p);
        for _ in 0..n {
            self.owner.push(gb);
        }
        for _ in 0..hb.param_len {
            self.powner.push(gb);
        }
        self.inl.push(false);
        self.proxy.push(self.proxy[p as usize]);
        self.jump_block(b, hc, h, p);
        self.jump_block(b, h, h, p);
        // The preheader enters the guard.
        let pe = term(b, p).a;
        b.pool[pe as usize] = gb;
        if g == VNONE {
            // The loop with the checks runs only when one of them may fail: rarely, and as it is.
            b.blocks.index_mut(gb as usize + 2).flags |= BLOCK_UNLIKELY;
            b.blocks.index_mut(h as usize).flags |= BLOCK_NOVEC;
            if b.counts.len() == b.blocks.len() {
                b.counts[gb as usize + 2] = 0;
            }
        }
    }

    // A block with header `h`'s parameters that jumps to `to` with them, dominated as `p` is.
    fn jump_block(self: &mut Self, b: &mut Body, to: u32, h: u32, p: u32) {
        let hb = b.blocks[h as usize];
        let k = b.blocks.len() as u32;
        let ps = b.params.len() as u32;
        self.args.truncate(0);
        for q in 0..hb.param_len as u32 {
            let pt = b.params[(hb.param_start + q) as usize];
            b.params.push(pt);
            self.args.push(VPARAM | ps + q);
        }
        let e = b.edge(to, &self.args);
        let start = b.insts.len() as u32;
        b.insts.push(Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e, b: 0, c: 0 });
        let l0 = b.locs[hb.start as usize];
        b.locs.push(l0);
        if b.inl.len() != 0 {
            b.inl.push(0);
        }
        b.blocks.push(Block { start: start, len: 1, param_start: ps, param_len: hb.param_len, flags: hb.flags });
        push_count(b, p);
        self.owner.push(k);
        for _ in 0..hb.param_len {
            self.powner.push(k);
        }
        self.inl.push(false);
        self.proxy.push(self.proxy[p as usize]);
    }

    // The values instruction `t` uses, its edges' arguments too, into `uses`.
    fn outside_uses(self: &mut Self, b: &Body, t: Inst) {
        lv::uses_edges(b, t, &mut self.uses);
    }

    // Terminator `t` with each edge into `tg` a new one into `land` that adds the values that leave
    // (`lout`, as the loop has them) after its arguments.
    fn land_edges(self: &mut Self, b: &mut Body, t0: Inst, tg: u32, land: u32) Inst {
        return self.rw_inst(b, t0, 3, tg, land);
    }

    fn land_edge(self: &mut Self, b: &mut Body, e: u32, tg: u32, land: u32) u32 {
        if b.edge_target(e) != tg {
            return e;
        }
        self.args.truncate(0);
        for q in 0..b.edge_nargs(e) {
            self.args.push(b.edge_arg(e, q));
        }
        for q in 0..self.lout.len() {
            if (self.lmask & 1u32 << q as u32) != 0 {
                self.args.push(self.lout[q]);
            }
        }
        return b.edge(land, &self.args);
    }

    // Instruction `t` outside the loop with each value that leaves the loop the landing block's parameter
    // for it (at `base` on): its operands, value lists and edges' arguments, the lists and edges new.
    fn relanded(self: &mut Self, b: &mut Body, t0: Inst, base: u32) Inst {
        return self.rw_inst(b, t0, 1, base, 0);
    }

    // `v`, or the landing block's parameter for it (from `base`) when it leaves the loop through the
    // active target (`lmask`).
    const fn landed(self: &Self, v: Value, base: u32) Value {
        let mut slot: u32 = 0;
        for q in 0..self.lout.len() {
            if (self.lmask & 1u32 << q as u32) == 0 {
                continue;
            }
            if self.lout[q] == v {
                return VPARAM | base + slot;
            }
            slot += 1;
        }
        return v;
    }

    // Whether value `v` is defined in the loop at hand.
    const fn defined_in(self: &Self, v: Value) bool {
        if v == VNONE {
            return false;
        }
        if (v & VPARAM) != 0 {
            return self.inl[self.powner[(v & ~VPARAM) as usize] as usize];
        }
        return self.inl[self.owner[(v & ~VFLAG) as usize] as usize];
    }

    // The iteration (1-based, at most MAX_PEEL) at which block `e` of loop `h` (preheader `p`, latch `u`)
    // leaves the loop by its branch on a counted comparison; 0 when the branch is not one or it does not
    // leave within that.
    fn trip(self: &mut Self, b: &Body, ptr: u32, h: u32, p: u32, u: u32, e: u32) u32 {
        let t = term(b, e);
        if t.op != O_BR || (t.a & VPARAM) != 0 || t.a == VNONE {
            return 0;
        }
        // Which edge leaves: the one whose target is outside the loop (the latch's other edge goes back).
        let out_taken = !self.inl[b.edge_target(t.b) as usize];
        let out_other = !self.inl[b.edge_target(t.c) as usize];
        if out_taken == out_other {
            return 0;
        }
        let is_flag = (t.a & VFLAG) != 0;
        let ci = b.insts[(t.a & ~VFLAG) as usize];
        if is_flag {
            if ci.op != O_SUBO || (ci.aux & OV_SIGNED) != 0 || !is_const(b, ci.b) {
                return 0;
            }
        } else if ci.op != O_ICMP {
            return 0;
        }
        // The comparison's counted side `x` and constant side; `swap` when the constant comes first.
        let (x, kv, swap) = if is_flag || is_const(b, ci.b) {
            (ci.a, ci.b, false)
        } else if is_const(b, ci.a) {
            (ci.b, ci.a, true)
        } else {
            return 0;
        };
        let k = b.insts[kv as usize].a as u64 | b.insts[kv as usize].b as u64 << 32;
        // `x` is header parameter `q`, or `q` and constant `xs` by a step operation `xop` (`step_op`).
        let mut q = x;
        let mut xop: u8 = 0;
        let mut xs: u64 = 0;
        if (x & VPARAM) == 0 {
            if (x & VFLAG) != 0 || x == VNONE {
                return 0;
            }
            let xi = b.insts[x as usize];
            if !step_op(xi.op) || !is_const(b, xi.b) {
                return 0;
            }
            q = xi.a;
            xop = xi.op;
            xs = b.insts[xi.b as usize].a as u64 | b.insts[xi.b as usize].b as u64 << 32;
        }
        let hb = b.blocks[h as usize];
        if (q & VPARAM) == 0 || (q & ~VPARAM) < hb.param_start || (q & ~VPARAM) >= hb.param_start + hb.param_len as u32 {
            return 0;
        }
        let qi = (q & ~VPARAM) - hb.param_start;
        let ty = b.params[(q & ~VPARAM) as usize];
        if !is_int(ty) || ty == T_I128 {
            return 0;
        }
        // Its start: the preheader's argument.
        let pe = term(b, p).a;
        let init = b.edge_arg(pe, qi);
        if !is_const(b, init) {
            return 0;
        }
        // Its step: the back edge's argument, the parameter and a constant by a step operation (a sum,
        // difference, product or shift: `x.pow(5)`'s exponent shifts right).
        b.succ_edges(term(b, u), &mut self.edges);
        let mut be = NONE;
        for j in 0..self.edges.len() {
            if b.edge_target(self.edges[j]) == h {
                be = self.edges[j];
            }
        }
        let nv = b.edge_arg(be, qi);
        if (nv & (VPARAM | VFLAG)) != 0 || nv == VNONE {
            return 0;
        }
        let si = b.insts[nv as usize];
        if !step_op(si.op) || si.a != q || !is_const(b, si.b) {
            return 0;
        }
        let step = b.insts[si.b as usize].a as u64 | b.insts[si.b as usize].b as u64 << 32;
        let mut v = b.insts[init as usize].a as u64 | b.insts[init as usize].b as u64 << 32;
        // Each iteration evaluates the comparison once.
        for n in 1..MAX_PEEL + 1 {
            let mut xv = v;
            if xop != 0 && le::int_fold(base_op(xop), ty, ptr, v, xs, &mut xv) != le::FOLD_OK {
                return 0;
            }
            let holds = if is_flag {
                le::icmp(C_ULT, ty, ptr, xv, k)
            } else if swap {
                le::icmp(ci.aux, ty, ptr, k, xv)
            } else {
                le::icmp(ci.aux, ty, ptr, xv, k)
            };
            if holds == out_taken {
                self.ctr = q;
                return n;
            }
            let mut nx: u64 = 0;
            if le::int_fold(base_op(si.op), ty, ptr, v, step, &mut nx) != le::FOLD_OK {
                return 0;
            }
            v = nx;
        }
        return 0;
    }

    // The instructions a copy of the counted loop (`lblocks`, counter `ctr`) keeps once its counter is a
    // constant: all but those computed from constants and the counter alone, the addresses they decide
    // past a base from outside the loop, the branches on them, which the walk folds, and the jumps, which
    // merge the blocks; at least 1.
    fn residual(self: &mut Self, b: &Body) u32 {
        // `fixed` false again where the last call set it (`fixed_at`), as long as the body.
        for q in 0..self.fixed_at.len() {
            self.fixed[self.fixed_at[q] as usize] = false;
        }
        self.fixed_at.truncate(0);
        while self.fixed.len() < b.insts.len() {
            self.fixed.push(false);
        }
        // Each pass marks what the last pass's marks decide; a chain longer than RESIDUAL_PASSES counts.
        for _ in 0..RESIDUAL_PASSES {
            for j in 0..self.lblocks.len() {
                let bk = b.blocks[self.lblocks[j] as usize];
                for i in bk.start..bk.start + bk.len - 1 {
                    let t = b.insts[i as usize];
                    let f = op_form(t.op);
                    if !self.fixed[i as usize] && t.op >= O_ICONST && t.op <= O_INTTOPTR && !is_vec(t.ty) && (!lv::operand_a(
                        f,
                    ) || self.decided(b, t.a)) && (!lv::operand_b(f) || self.decided(b, t.b)) && (!lv::operand_c(f) || self.decided(
                        b,
                        t.c,
                    )) {
                        self.fixed[i as usize] = true;
                        self.fixed_at.push(i);
                    }
                    // An address the counter decides past a base the loop does not define: a constant
                    // offset, which the accesses take.
                    if !self.fixed[i as usize] && t.op == O_PTRADD && (self.decided(b, t.a) || !self.defined_in(t.a)) && (t.b == VNONE || self.decided(
                        b,
                        t.b,
                    )) {
                        self.fixed[i as usize] = true;
                        self.fixed_at.push(i);
                    }
                }
            }
        }
        let mut n: u32 = 0;
        for j in 0..self.lblocks.len() {
            let bk = b.blocks[self.lblocks[j] as usize];
            for i in bk.start..bk.start + bk.len - 1 {
                if !self.fixed[i as usize] {
                    n += 1;
                }
            }
            let t = b.insts[(bk.start + bk.len - 1) as usize];
            if t.op != O_JMP && (t.op != O_BR || !self.decided(b, t.a)) {
                n += 1;
            }
        }
        return n.max(1);
    }

    // Whether a copy of the counted loop knows value `v` (`residual`): the counter, a constant, or what
    // they compute.
    const fn decided(self: &Self, b: &Body, v: Value) bool {
        if v == self.ctr {
            return true;
        }
        if (v & VPARAM) != 0 || v == VNONE {
            return false;
        }
        let x = v & ~VFLAG;
        return self.fixed[x as usize] || b.insts[x as usize].op == O_ICONST;
    }

    // Peel loop `h` (preheader `p`, blocks `lblocks`) `n` times: copy 1 takes the preheader's edge, copy j's
    // back edge enters copy j + 1, copy n's the loop.
    fn peel(self: &mut Self, b: &mut Body, h: u32, p: u32, n: u32) {
        let first = b.blocks.len() as u32;
        let nl = self.lblocks.len() as u32;
        // Copy j's blocks are `first + (j - 1) nl + x` for the loop's `x`-th block.
        fill(&mut self.bmap, b.blocks.len(), NONE);
        for j in 1..n + 1 {
            let base = first + (j - 1) * nl;
            for x in 0..nl {
                self.bmap[self.lblocks[x as usize] as usize] = base + x;
            }
            let next_h = if j == n {
                h
            } else {
                base + nl + self.lpos(h)
            };
            self.copy(b, h, next_h);
        }
        // The preheader enters copy 1.
        let pe = term(b, p).a;
        b.pool[pe as usize] = first + self.lpos(h);
    }

    // The position of loop block `k` in `lblocks`.
    fn lpos(self: &Self, k: u32) u32 {
        for x in 0..self.lblocks.len() {
            if self.lblocks[x] == k {
                return x as u32;
            }
        }
        assert(false, "loops: a block outside the loop");
        return 0;
    }

    // One copy of the loop's blocks at `bmap`, its back edge into block `next_h`.
    fn copy(self: &mut Self, b: &mut Body, h: u32, next_h: u32) {
        // The copy's numbering: instructions and parameters in order after the body's. `cv` reads the maps
        // only at the loop's values, which this sets: a copy per iteration clears nothing else.
        while self.imap.len() < b.insts.len() {
            self.imap.push(NONE);
        }
        while self.pmap.len() < b.params.len() {
            self.pmap.push(NONE);
        }
        let mut ni = b.insts.len() as u32;
        let mut np = b.params.len() as u32;
        for x in 0..self.lblocks.len() {
            let bk = b.blocks[self.lblocks[x] as usize];
            for k in 0..bk.len {
                let i = self.copy_at(b, bk, k);
                self.imap[i as usize] = ni;
                ni += 1;
            }
            for q in bk.param_start..bk.param_start + bk.param_len as u32 {
                self.pmap[q as usize] = np;
                np += 1;
            }
        }
        for x in 0..self.lblocks.len() {
            let bk = b.blocks[self.lblocks[x] as usize];
            let start = b.insts.len() as u32;
            let ps = b.params.len() as u32;
            for q in bk.param_start..bk.param_start + bk.param_len as u32 {
                let pt = b.params[q as usize];
                b.params.push(pt);
            }
            for k in 0..bk.len {
                let i = self.copy_at(b, bk, k);
                let t0 = b.insts[i as usize];
                let t = self.copy_inst(b, t0, h, next_h);
                b.insts.push(t);
                let l = b.locs[i as usize];
                b.locs.push(l);
                if b.inl.len() != 0 {
                    let s = b.inl[i as usize];
                    b.inl.push(s);
                }
            }
            b.blocks.push(
                Block {
                    start: start,
                    len: b.insts.len() as u32 - start,
                    param_start: ps,
                    param_len: bk.param_len,
                    flags: bk.flags,
                },
            );
            push_count(b, self.lblocks[x]);
            // The tables of the blocks follow the copies: no loop holds them.
            let k = b.blocks.len() as u32 - 1;
            self.proxy.push(self.proxy[self.lblocks[x] as usize]);
            for _ in 0..bk.len {
                self.owner.push(k);
            }
            for _ in 0..bk.param_len {
                self.powner.push(k);
            }
            self.inl.push(false);
        }
    }

    // The instruction of block `bk` that its copy holds `k`th: in order, or with `asink` the stores after
    // every other instruction but the terminator (`apart_plan`).
    const fn copy_at(self: &Self, b: &Body, bk: Block, k: u32) u32 {
        if !self.asink || k == bk.len - 1 {
            return bk.start + k;
        }
        let mut n: u32 = 0;
        for pass in 0..2u32 {
            for i in bk.start..bk.start + bk.len - 1 {
                if b.insts[i as usize].op == O_STORE == (pass == 1) {
                    if n == k {
                        return i;
                    }
                    n += 1;
                }
            }
        }
        return bk.start + k;
    }

    // Whether counted loop `h` (body `u`) loads through one pointer `x + q * sx` (at constant offsets) after
    // storing through another, `y + q * sy`, with no other effect: `x` and `y` from before the loop, the
    // scales positive, the counter stepping by one up to its bound. Sets `abase`, `ascale`, `alo`, `ahi`.
    const fn apart_plan(self: &mut Self, b: &Body, h: u32, u: u32) bool {
        if !self.counted(b, h, u) || self.vne || self.vrev || self.vexit || !self.steps_by_one(
            b,
            h,
            u,
            self.viv,
            (self.viv & ~VPARAM) - b.blocks[h as usize].param_start,
        ) {
            return false;
        }
        self.abase = [VNONE, VNONE];
        let mut stored = false;
        let mut late = false;
        let mut n: [u32; 2] = [0, 0];
        let ub = b.blocks[u as usize];
        for i in ub.start..ub.start + ub.len - 1 {
            let t = b.insts[i as usize];
            if t.op != O_LOAD && t.op != O_STORE {
                if writes_memory(t) || t.op == O_ALOAD {
                    return false;
                }
                continue;
            }
            if (t.aux & MEM_VOLATILE) != 0 {
                return false;
            }
            let k: usize = ast::pick(t.op == O_STORE, 1usize, 0usize);
            let (r, off) = address(b, t);
            if (r & (VPARAM | VFLAG)) != 0 || r == VNONE || !self.defined_in(r) {
                return false;
            }
            let a = b.insts[r as usize];
            let sz = if t.op == O_LOAD {
                type_bytes(t.ty, 8)
            } else {
                type_bytes(b.type_of(t.b), 8)
            };
            if a.op != O_PTRADD || a.b != self.viv || self.defined_in(a.a) || scale_of(a) == 0 {
                return false;
            }
            let lo = off + (a.c as i32) as i64;
            if self.abase[k] == VNONE {
                self.abase[k] = a.a;
                self.ascale[k] = scale_of(a);
                self.alo[k] = lo;
                self.ahi[k] = lo + sz as i64;
            } else if self.abase[k] != a.a || self.ascale[k] != scale_of(a) {
                return false;
            } else {
                self.alo[k] = self.alo[k].min(lo);
                self.ahi[k] = self.ahi[k].max(lo + sz as i64);
            }
            n[k] += 1;
            stored = stored || t.op == O_STORE;
            late = late || t.op == O_LOAD && stored;
        }
        return late && n[0] >= 2 && n[1] >= 2 && self.abase[0] != self.abase[1];
    }

    // `apart_plan`'s guard in a block of header `hb`'s parameters from `ps`: the bytes `[x + q0 * sx + lo, x +
    // (n - 1) * sx + hi)` the loads reach end at or before those the stores reach start, or start at or
    // after they end (`q0` the counter's start; with no iteration the copies are alike).
    fn apart_guard(self: &mut Self, b: &mut Body, hb: Block, ps: u32, l0: u32) Value {
        let qt = b.params[(self.viv & ~VPARAM) as usize];
        let q0 = VPARAM | ps + (self.viv & ~VPARAM) - hb.param_start;
        let one = vpush(b, iconst_of(qt, 1), l0);
        let last = vpush(b, bin(O_SUB, qt, self.vn, one), l0);
        let mut lo: [Value; 2] = [VNONE, VNONE];
        let mut hi: [Value; 2] = [VNONE, VNONE];
        for k in 0usize..2 {
            let sc = self.ascale[k] as u16;
            let base = self.abase[k];
            lo[k] = vpush(
                b,
                Inst { op: O_PTRADD, ty: T_PTR, aux: sc, a: base, b: q0, c: (self.alo[k] as i32) as u32 },
                l0,
            );
            hi[k] = vpush(
                b,
                Inst { op: O_PTRADD, ty: T_PTR, aux: sc, a: base, b: last, c: (self.ahi[k] as i32) as u32 },
                l0,
            );
        }
        let c1 = vpush(b, Inst { op: O_ICMP, ty: T_I8, aux: C_ULE, a: hi[0], b: lo[1], c: 0 }, l0);
        let c2 = vpush(b, Inst { op: O_ICMP, ty: T_I8, aux: C_ULE, a: hi[1], b: lo[0], c: 0 }, l0);
        return vpush(b, Inst { op: O_OR, ty: T_I8, aux: 0, a: c1, b: c2, c: 0 }, l0);
    }

    // The copy's value for `v`: a loop value's copy, any other as it is.
    const fn cv(self: &Self, v: Value) Value {
        if !self.defined_in(v) {
            return v;
        }
        if (v & VPARAM) != 0 {
            return VPARAM | self.pmap[(v & ~VPARAM) as usize];
        }
        return self.imap[(v & ~VFLAG) as usize] | v & VFLAG;
    }

    // Instruction `t0` of the loop for the copy: its values the copy's, its value lists and edges new.
    fn copy_inst(self: &mut Self, b: &mut Body, t0: Inst, h: u32, next_h: u32) Inst {
        return self.rw_inst(b, t0, 2, h, next_h);
    }

    // A copy of edge `e`: into the copy's block for a loop block, `next_h` for the header, else the same
    // block; its arguments the copy's.
    fn copy_edge(self: &mut Self, b: &mut Body, e: u32, h: u32, next_h: u32) u32 {
        let tg = b.edge_target(e);
        let nt = if tg == h {
            next_h
        } else if self.inl[tg as usize] {
            self.bmap[tg as usize]
        } else {
            tg
        };
        self.args.truncate(0);
        for q in 0..b.edge_nargs(e) {
            self.args.push(self.cv(b.edge_arg(e, q)));
        }
        return b.edge(nt, &self.args);
    }

    // Mark every `O_ASSUME` inside loop body `u` (and any pure instruction whose only uses feed those
    // assumes) as `VK_ASSUME` so proved in-loop assertions/invariants never block vectorization.
    fn mark_loop_assumes(self: &mut Self, b: &Body, u: u32) {
        let ub = b.blocks[u as usize];
        if ub.len <= 1 {
            return;
        }
        let mut any = false;
        for i in ub.start..ub.start + ub.len - 1 {
            if b.insts[i as usize].op == O_ASSUME {
                self.vk[(i - ub.start) as usize] = VK_ASSUME;
                any = true;
            }
        }
        if !any {
            return;
        }
        let mut x = ub.len - 1;
        while x > 0 {
            x -= 1;
            if self.vk[x as usize] != 0 {
                continue;
            }
            let i = ub.start + x;
            let t = b.insts[i as usize];
            if !cf_pure(b, t) {
                continue;
            }
            let mut used_assume = false;
            let mut only_assume = true;
            for j in i + 1..ub.start + ub.len {
                self.outside_uses(b, b.insts[j as usize]);
                if self.uses.contains(&i) {
                    if j == ub.start + ub.len - 1 || self.vk[(j - ub.start) as usize] != VK_ASSUME {
                        only_assume = false;
                        break;
                    }
                    used_assume = true;
                }
            }
            if !used_assume || !only_assume {
                continue;
            }
            for k in 0..b.blocks.len() {
                if k as u32 == u {
                    continue;
                }
                let bk = b.blocks[k];
                for j in bk.start..bk.start + bk.len {
                    self.outside_uses(b, b.insts[j as usize]);
                    if self.uses.contains(&i) {
                        only_assume = false;
                        break;
                    }
                }
                if !only_assume {
                    break;
                }
            }
            if only_assume {
                self.vk[x as usize] = VK_ASSUME;
            }
        }
    }

    // Header `h`'s loop-exit edge when `h` is top-tested, all exit edge arguments are outside the loop
    // or parameters of `h`, and no block outside the loop reads any value (or header param) defined in the loop.
    fn clean_exit_edge(self: &mut Self, b: &Body, h: u32) u32 {
        if h == self.latch {
            return NONE;
        }
        let ht = term(b, h);
        if ht.op != O_BR {
            return NONE;
        }
        let tb = b.edge_target(ht.b);
        let tc = b.edge_target(ht.c);
        let out_e = if self.inl[tb as usize] && !self.inl[tc as usize] {
            ht.c
        } else if self.inl[tc as usize] && !self.inl[tb as usize] {
            ht.b
        } else {
            return NONE;
        };
        let hb = b.blocks[h as usize];
        for q in 0..b.edge_nargs(out_e) {
            let a = b.edge_arg(out_e, q);
            if a == VNONE {
                continue;
            }
            if (a & VPARAM) != 0 {
                let p = a & ~VPARAM;
                let is_hp = p >= hb.param_start && p < hb.param_start + hb.param_len as u32;
                if self.defined_in(a) && !is_hp {
                    return NONE;
                }
            } else if self.defined_in(a) {
                return NONE;
            }
        }
        for k in 0..b.blocks.len() {
            if self.inl[k] {
                continue;
            }
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                self.outside_uses(b, b.insts[i as usize]);
                for u in 0..self.uses.len() {
                    if self.defined_in(self.uses[u]) {
                        return NONE;
                    }
                }
            }
        }
        return out_e;
    }

    // Build an edge to `out_e`'s target, replacing `h`'s parameters with `gps + idx` (`from_g`) or `self.args[idx]`.
    fn mapped_exit_edge(self: &Self, b: &mut Body, h: u32, out_e: u32, gps: u32, from_g: bool) u32 {
        let hb = b.blocks[h as usize];
        let ex = b.edge_target(out_e);
        let na = b.edge_nargs(out_e);
        let mut margs = Vector::<Value>::with_capacity(na as usize);
        for q in 0..na {
            let a = b.edge_arg(out_e, q);
            if a != VNONE && (a & VPARAM) != 0 {
                let p = a & ~VPARAM;
                if p >= hb.param_start && p < hb.param_start + hb.param_len as u32 {
                    let idx = (p - hb.param_start) as usize;
                    margs.push(
                        if from_g {
                            VPARAM | gps + idx as u32
                        } else {
                            self.args[idx]
                        },
                    );
                    continue;
                }
            }
            margs.push(a);
        }
        return b.edge(ex, &margs);
    }
}

// Whether condition `c` (possibly an `O_AND` chain) implies `v >=s 0`.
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

// Whether dominating `O_ASSUME` or entry `b.ranges` proves `v >=s 0`.
const fn assumed_ge_zero(b: &Body, p: u32, v: Value) bool {
    if v == VNONE {
        return false;
    }
    if (v & VPARAM) != 0 && (v & VFLAG) == 0 && b.blocks.len() > 0 {
        let b0 = b.blocks[0];
        let pid = v & ~VPARAM;
        if pid >= b0.param_start && pid < b0.param_start + b0.param_len as u32 {
            let idx = (pid - b0.param_start) as u64;
            let mut k: usize = 0;
            while k + 2 < b.ranges.len() {
                let hdr = b.ranges[k];
                if hdr >> 1 == idx && (hdr & 1) != 0 && b.ranges[k + 1] as i64 >= 0 {
                    return true;
                }
                k += 3;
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

// Whether condition `c` (possibly an `O_AND` chain) proves `d | v`.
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

// Whether `v` is proved divisible by `d` (from its definition or dominating `O_ASSUME`s).
const fn assumed_divisible(b: &Body, p: u32, v: Value, d: u64) bool {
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

// Update `(lo, hi)` trip-count bounds for a loop from `init` to `bound` using condition `c`.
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
    // Direct `init < bound` or `bound > init` proves at least 1 trip.
    if ci.a == init && ci.b == bound && ci.aux == lt_op || ci.a == bound && ci.b == init && ci.aux == gt_op {
        *lo = lo.max(1);
    }
    if !init_zero {
        return;
    }
    // `init == 0`: constant bounds on `bound` bound the trip count directly.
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

// Lower and upper trip-count bounds proved by `b.ranges` and dominating `O_ASSUME`s.
const fn assumed_trip_bounds(b: &Body, p: u32, init: Value, bound: Value, signed: bool, bits: u32) (u64, u64) {
    let mut lo: u64 = 0;
    let mut hi: u64 = u64::MAX;
    let m = mask_of(bits);
    let init_zero = is_const(b, init) && (raw_const(b, init) & m) == 0;
    if init_zero && (bound & VPARAM) != 0 && (bound & VFLAG) == 0 && b.blocks.len() > 0 {
        let b0 = b.blocks[0];
        let pid = bound & ~VPARAM;
        if pid >= b0.param_start && pid < b0.param_start + b0.param_len as u32 {
            let idx = (pid - b0.param_start) as u64;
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
            if t.op == O_ASSUME && (t.aux & AK_MASK) == AK_COND {
                cond_trip_bounds(b, t.a, init, bound, init_zero, signed, bits, &mut lo, &mut hi, 8);
            }
        }
    }
    return (lo, hi);
}

// Proved float flags (`AF_*`) on value `v` from constant bits or `O_ASSUME(AK_FLOAT)` in blocks `0`, `p`, `u`.
const fn assumed_float_flags(b: &Body, p: u32, u: u32, v: Value) u16 {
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

// Match `v` as `ptrtoint(base)` (or `base` itself).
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

// Whether `end` equals `base + off` where `off >= lim * scale` (covering the loop's span on `base`).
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

// Whether `cmp` asserts `base1 + lim*scale1 <=u base2`.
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

// Whether condition `c` proves `[base1, base1 + lim*scale1)` and `[base2, base2 + lim*scale2)` are disjoint.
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

// Whether dominating `O_ASSUME(AK_COND)` proves `base1` and `base2` do not overlap over `lim` elements.
const fn assumed_apart_bases(b: &Body, p: u32, base1: Value, base2: Value, lim: Value, scale1: u32, scale2: u32) bool {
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

// Whether operation `op` reads or writes memory as an access the vectorizer copies (`vectorize`).
const fn mem_op(op: u8) bool {
    return op == O_LOAD || op == O_STORE;
}

// Whether `t` is the minimum or maximum of two operands lane by lane (`SIMD_MIN`, `SIMD_MAX`).
const fn lane_extreme(t: Inst) bool {
    let code = (t.aux & VOP_CODE) as u32;
    return t.op == O_VOP && t.b == 2 && is_vec(t.ty) && (code == core::OP_SIMD + core::SIMD_MIN as u32 || code == core::OP_SIMD + core::SIMD_MAX as u32);
}

// The terminator of block `k`.
// Whether `t` is `q - 1` (or `q + -1`).
const fn down_by_one(b: &Body, t: Inst, q: Value) bool {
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

// The `vop` lane comparison (a `SIMD_CMP_*` code and VOP_SIGNED) of comparison `t` (`icmp`, `fcmp`),
// NONE16 when none matches it: an equality, an order of integers, an ordered order of floats, `une`.
// Whether vector `v` of `b` is 0 in each lane a masked load of the masked last iteration leaves 0 (`masked_access`,
// its fallback 0), `depth` operations deep: such a load; a product or AND with such a value; a sum, difference,
// OR or XOR of two; an extension, truncation or shift of one.
const fn zero_lanes(b: &Body, v: Value, depth: u32) bool {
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

const fn cmp_code(t: Inst) u16 {
    if t.op != O_ICMP && t.op != O_FCMP {
        return NONE16;
    }
    let c = t.aux;
    let (k, sg) = if c == C_EQ || c == C_OEQ && t.op == O_FCMP {
        (core::SIMD_CMP_EQ, false)
    } else if c == C_NE && t.op == O_ICMP || c == C_UNE && t.op == O_FCMP {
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

// Branch terminator of block `k` as a jump to its taken edge (`side` 0) or its other one.
const fn fix_branch(b: &mut Body, k: u32, side: u8) {
    let bk = b.blocks[k as usize];
    let i = (bk.start + bk.len - 1) as usize;
    let t = b.insts[i];
    let e = ast::pick(side == 0, t.b, t.c);
    b.insts[i] = Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e, b: 0, c: 0 };
}

// Whether block `k` is a failure path: cold, or ending in a panic or a trap, or a block of loads and stores
// that jumps to one (a place `opt::promote_places` keeps in a register, stored back on the way out), at
// most COLD_HOPS of those.
const fn cold(b: &Body, k: u32) bool {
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

// Constant `k` as powers of 2 a product by it takes: `(p, 0, 1)` for `2^p`, `(p, q, 2)` for `2^p + 2^q`,
// `(p, q, 3)` for `2^p - 2^q` (`p > q`); `(0, 0, 0)` for another.
const fn mul_split(k: u64) (u32, u32, u8) {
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

// Whether vector conversion `op` of lanes of `from` into lanes of `to` is one the targets that convert
// vectors in registers do (`Package.vops`), in steps of twice or half the width (`vconv`): an integer to
// a float of its width and back, an integer to 2, 4 or 8 times its width and back, a narrower integer to
// a float, a float to a narrower integer (clamped) and f32 to an 8-byte one, f32 to f64 and back.
const fn vconv_ok(op: u8, from: u8, to: u8, ptr: u32) bool {
    let fb = type_bytes(from, ptr);
    let tb = type_bytes(to, ptr);
    let fi = is_int(from);
    let ti = is_int(to);
    return (op == O_SEXT || op == O_ZEXT) && fi && ti && (tb == 2 * fb || tb == 4 * fb || tb == 8 * fb) || op == O_TRUNC && fi && ti && (fb == 2 * tb || fb == 4 * tb || fb == 8 * tb) || (op == O_SITOFP || op == O_UITOFP) && fi && is_float(
        to,
    ) && (fb == tb || tb == 2 * fb || tb == 4 * fb || tb == 8 * fb) || (op == O_FPTOSI || op == O_FPTOUI) && is_float(
        from,
    ) && ti && (fb >= tb || from == T_F32 && tb == 8) || op == O_FPEXT && from == T_F32 && to == T_F64 || op == O_FPTRUNC && from == T_F64 && to == T_F32;
}

// Whether `v` is the length of the slice whose pointer load `pl` reads: a load of the word after it.
const fn slice_len(b: &Body, pl: Inst, v: Value, ptr: u32) bool {
    if (v & (VPARAM | VFLAG)) != 0 {
        return false;
    }
    let nl = b.insts[v as usize];
    return pl.op == O_LOAD && nl.op == O_LOAD && pl.a == nl.a && (pl.aux & MEM_VOLATILE) == 0 && (nl.c as i32) as i64 == (pl.c as i32) as i64 + ptr as i64 && is_int(
        nl.ty,
    ) && type_bytes(nl.ty, ptr) == ptr;
}

// Whether `v` is the length of the slice whose pointer load is `pl` (`slice_len`), or a minimum
// (`select (x <u y), x, y`) of values one of which is, `depth` minimums deep: a value at most that length.
fn min_of_len(b: &Body, v: Value, pl: Inst, ptr: u32, depth: u32) bool {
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

// Whether `v` is narrow operand `x` of a sum (`LoopOpt::narrow_of`), or for a constant one (`x` VNONE) the
// constant `k` in the low bits `top` covers.
const fn same_lane(b: &Body, v: Value, x: Value, k: u64, top: u64) bool {
    return if x != VNONE {
        v == x
    } else {
        is_const(b, v) && (raw_const(b, v) & top) == k
    };
}

// The `K` of index `t`, the counter modulo a constant: `x % K` or `x & (K - 1)` (`VK_MIDX`), at least 2
// and at most 2^31; 0 for another.
const fn mod_k(b: &Body, t: Inst) u32 {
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

// The greatest common divisor of `a` and `b` (0 with 0 is the other).
const fn gcd(a: u32, b: u32) u32 {
    let (mut x, mut y) = (a, b);
    // Each step at least halves the larger: at most 64 steps.
    while y != 0 {
        let r = x % y;
        x = y;
        y = r;
    }
    return x;
}

// Constant `v` as a count's unit in `bits` bits: 0, 1, or -1 for all ones; 2 when `v` is no such constant.
const fn count_unit(b: &Body, v: Value, bits: u32) i32 {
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

// Link `v` of a count's chain (`LoopOpt::count_bytes`), a value that is 0 or the chain's unit (1 or -1):
// (its flag, the link after it, whether it takes the flag negated, whether the two combine by `or`, else
// `and`, the unit the link shows, 0 for none). A flag itself (a byte of 0 or 1) and an extension of a flag
// end the chain (no link after: VNONE) with the unit 1, and so does a select on a flag of a unit and 0, or
// of 0 and a unit (the flag negated). A select on flag `f` of a value `x` and one of those constants is a
// link before `x`: `select(f, x, 0)` is `f and x`, `select(f, unit, x)` is `f or x`, `select(f, 0, x)` and
// `select(f, x, unit)` those of `f` negated. The flag is VNONE for a select that is none of these.
const fn count_link(b: &Body, v: Value) (Value, Value, bool, bool, i32) {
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

// The fewer of `cap` (0: no bound) and the masks that an accumulator of type `vt` holds for a count added
// to a sum of type `ct`: its lanes' greatest value where they are narrower than the sum (lanes as wide
// wrap as the sum does).
const fn lane_cap(cap: u64, vt: u8, ct: u8) u64 {
    let m = mask_of(type_bits(lane_type(vt), 8));
    return ast::pick(type_bits(lane_type(vt), 8) < type_bits(ct, 8) && (cap == 0 || m < cap), m, cap);
}

/// The bit of `Package.vec_sumw` for a widening sum of lanes of `n` bytes into lanes of `a` bytes (each 1, 2,
/// 4 or 8, `n` below `a`).
pub(package) const fn sumw_bit(n: u32, a: u32) u16 {
    return 1u16 << (n.trailing_zeros() * 4 + a.trailing_zeros()) as u16;
}

// Append `t` at location `l` to `b` (in the block being built at its end); its value.
fn vpush(b: &mut Body, t: Inst, l: u32) Value {
    let v = b.insts.len() as u32;
    b.insts.push(t);
    b.locs.push(l);
    return v;
}

// The type of value `v`: an instruction's, a block parameter's, or a checked operation's flag (`i8`).

// Whether `v` is the least or greatest of two values, `select (x < y), x, y` or its mirror (`bound_min`).
const fn least_of_two(b: &Body, v: Value) bool {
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

// The greatest value integer `v` takes by its form, `depth` instructions deep: a constant; the least of
// an `and`'s operands' bounds; the bits up to an `or`'s operands' top bit; below its divisor's bound for
// a remainder; a right shift of its operand's; an extension of a narrower value's; the type's greatest
// value else.
fn cap_const(b: &Body, ptr: u32, v: Value, depth: u32) u64 {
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
        // No bit above the higher operand's top bit.
        let u = cap_const(b, ptr, t.a, depth - 1).max(cap_const(b, ptr, t.b, depth - 1));
        return mask_of(64 - u.leading_zeros() as u32) & m;
    }
    if t.op == O_UREM {
        // Below the divisor's bound (a zero divisor traps first).
        return cap_const(b, ptr, t.b, depth - 1).max(1) - 1;
    }
    if t.op == O_LSHR && is_const(b, t.b) && (raw_const(b, t.b) & m) < type_bits(t.ty, ptr) as u64 {
        return cap_const(b, ptr, t.a, depth - 1) >> (raw_const(b, t.b) & m);
    }
    if t.op == O_ZEXT {
        return cap_const(b, ptr, t.a, depth - 1);
    }
    // `n - (mulhu(n, k) >> s) * d`, the remainder by `d` the division by a constant gives (`divide`).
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

// Whether `q` is the quotient of `n` by `d` (from 2) for every `n` of its width `w`, the forms `divide`
// makes: `mulhu(n, k) >> s`; `((n - h) >> 1 + h) >> (s - 1)` with `h = mulhu(n, k)`, which is `n * (2^w + k)`
// over `2^(w + s)`; or for 32 bits `trunc((zext(n) * k) >> (32 + s))`. The multiplier `m` (`k`, or
// `2^w + k`) is `2^(w + s) / d` rounded up and errs by at most `2^s` (Granlund and Montgomery 1994).
const fn exact_quotient(b: &Body, ptr: u32, q: Value, n: Value, d: u64) bool {
    if d < 2 || q == VNONE || (q & (VPARAM | VFLAG)) != 0 || is_vec(b.insts[q as usize].ty) {
        return false;
    }
    let w = type_bits(b.insts[q as usize].ty, ptr);
    if w > 64 {
        return false;
    }
    let one: u128 = 1;
    // `(m, s)` of the forms above, `s` 128 when `q` is none of them.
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
    // Below 2^63 by a multiplier below 2^65 the product fits.
    if d >= 1u64 << 63 || m >= one << 65 {
        return false;
    }
    let md = m * d;
    return md >= p && md - p <= one << s as usize;
}

// `k` when `h` is `mulhu(n, k)` for a constant `k`.
const fn high_of(b: &Body, ptr: u32, h: Value, n: Value) Option<u64> {
    if !is_op(b, h, O_MULHU) || b.insts[h as usize].a != n || !is_const(b, b.insts[h as usize].b) {
        return None;
    }
    return Some(raw_const(b, b.insts[h as usize].b) & mask_of(type_bits(b.insts[h as usize].ty, ptr)));
}

// Whether `v` is an instruction's value that is an integer constant.
// The access class of instruction `i` (`Classes.acc`); CL_MANY for one made since.
const fn class_at(cl: Classes, i: u32) u8 {
    return if i as usize < cl.acc.len() {
        cl.acc[i as usize]
    } else {
        CL_MANY
    };
}

const fn obj_at(cl: Classes, i: u32) u32 {
    return if i as usize < cl.obj.len() {
        cl.obj[i as usize]
    } else {
        NONE
    };
}

const fn private_obj(o: u32) bool {
    return o != NONE && (o & OBJ_PRIVATE) != 0;
}

// The slot address `v` offsets (through `ptradd`s, by constants or by indexes), VNONE when it reaches none.
const fn slot_root(b: &Body, v0: Value) Value {
    let mut v = v0;
    // Each step reads one address: at most one per instruction.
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

// Whether access `t` through a modulo address `slot + (i mod K) * size` (VK_MADDR) at a non-negative offset
// reads within the slot whatever `i` is: the slot holds its `K` elements.
const fn slot_holds(b: &Body, t: Inst) bool {
    let a = b.insts[t.a as usize];
    if (a.a & (VPARAM | VFLAG)) != 0 || a.a == VNONE || b.insts[a.a as usize].op != O_SLOTADDR || (a.b & (VPARAM | VFLAG)) != 0 || a.b == VNONE {
        return false;
    }
    let k = mod_k(b, b.insts[a.b as usize]) as i64;
    let off = (t.c as i32) as i64 + (a.c as i32) as i64;
    let size = type_bytes(ast::pick(t.op == O_LOAD, t.ty, T_NONE), 8) as i64;
    return k != 0 && off >= 0 && size != 0 && (k - 1) * scale_of(a) as i64 + off + size <= b.slots[b.insts[a.a as usize].a as usize].size as i64;
}

// The bound and offset a loop bound `v` stands for: `select(n >=u c, n - k, 0)` with constants `k <= c`
// (the bound `opt`'s `offset_test` makes of a test `q + k <u n`) reads as (`n`, `k`), since a counter below
// it has `q + k <u n` without a wrap; any other value as (`v`, 0).
// Lookup `v` as a known constant in `b` or `(env_k, env_v)` (`single_trip_outer`).
const fn lookup_env(b: &Body, ptr: u32, v: Value, env_k: &StaticVector<Value, 96>, env_v: &StaticVector<u64, 96>) (
    bool,
    u64
) {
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

// Constant-fold integer instruction `t` under `(env_k, env_v)` (`single_trip_outer`).
const fn eval_inst_env(b: &Body, ptr: u32, t: Inst, env_k: &StaticVector<Value, 96>, env_v: &StaticVector<u64, 96>) (
    bool,
    u64
) {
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

// Whether knowing `cond == want_true` proves `arg <h_exits> h_k` (`single_trip_outer`).
const fn branch_implies_exit(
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

// Whether `x <p_holds> p_k` implies `x <h_exits> h_k` for values `x` of integer type `ty`.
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

// Whether `(c_init - k * step) mod 2^bits` never triggers condition `kind` (0: `== 0`, 1: `<=s 0`,
// 2: `<s 0`) for any `1 <= k <= n_max` (`step != 0`).
const fn countdown_safe(c_init: u64, step: u64, bits: u32, n_max: u32, kind: u8) bool {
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

const fn offset_bound(b: &Body, v: Value) (Value, u64) {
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

// `mult_of` looks through at most MULT_DEPTH operations.
const MULT_DEPTH: u32 = 4;

// Whether integer `v` is a multiple of power of 2 `k`: a constant one, `x & m` or `x << s` or `x * c` that
// clears its low bits, `x - (x & (j - 1))` or `x - x % j` with `j` a multiple of `k`, a sum or difference of
// two, `depth` operations deep.
const fn mult_of(b: &Body, v: Value, k: u64, depth: u32) bool {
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
        // `x - x % j` or `x - (x & (j - 1))`, `j` a multiple of `k`.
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

// Whether slot address `s` reaches no access but through addresses that offset it: every reader of it or of
// such an address is a load's or store's address, a fill's destination (an array's initial value), a
// copy's destination or source, or another offset's base, never a stored value, an argument or an edge's
// (its bytes are no other pointer's).
fn slot_private(b: &Body, s: Value) bool {
    let mut d = Vector::<bool>::new();
    d.resize_default(b.insts.len());
    d[s as usize] = true;
    let mut uses = Vector::<Value>::new();
    // Each pass marks the offsets of the marked addresses: at most MAX_PEEL passes.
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
                // The address and the length are no value the fill or the copy writes.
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

const fn is_const(b: &Body, v: Value) bool {
    return v != VNONE && (v & (VPARAM | VFLAG)) == 0 && b.insts[v as usize].op == O_ICONST;
}

// Whether `op` steps a counter `trip` evaluates: an addition or a subtraction, checked or not (the value
// result), a product or a shift.
const fn step_op(op: u8) bool {
    return op == O_ADD || op == O_SUB || op == O_ADDO || op == O_SUBO || op == O_MUL || op >= O_SHL && op <= O_ASHR;
}

// The unchecked operation of step `op`.
const fn base_op(op: u8) u8 {
    return if op == O_ADD || op == O_ADDO {
        O_ADD
    } else if op == O_SUB || op == O_SUBO {
        O_SUB
    } else {
        op
    };
}

// A loop's counted exit (`LoopOpt::cf_bits`): a counter, or a value that loses its lowest set bit
// (popcount iterations) or shifts right by 1 (bit length) per iteration.
const CB_NONE: u8 = 0;
const CB_POP: u8 = 1;
const CB_LEN: u8 = 2;

// ---- Final values: facts ----

// What a loop value is as a function of the iteration (`LoopOpt::fact`): `st` PS_YES when it equals a
// polynomial of degree `deg` with integer values modulo 2^`m`; with `rng`, that polynomial's values lie
// in [`lo`, `hi`] and the value equals it modulo 2^(its bits). With `tog` (degree 1, all its bits), it is
// no polynomial but takes one value on even iterations and another on odd ones: a header parameter that
// steps by an `xor` with an invariant, and the values of such ones and invariants (`p_tog`).
struct Poly {
    pub(package) st: u8,
    pub(package) deg: u8,
    pub(package) m: u8,
    pub(package) rng: bool,
    pub(package) tog: bool,
    pub(package) lo: i64,
    pub(package) hi: i64,
}

extend Poly as Copy {}

// The per-instruction tables hold one each (`LoopOpt::cf_fv`, `cf_lre`): the flags share one word.
static_assert(sizeof(Poly) == 24, "Poly keeps its flags in one word");

// A value as `coef` times a header parameter plus `rest` (`LoopOpt::lin`).
struct Lin {
    pub(package) coef: i64,
    pub(package) rest: Poly,
}

extend Lin as Copy {}

const PS_UNKNOWN: u8 = 0; // it reads a header parameter not resolved yet
const PS_NO: u8 = 1; // no polynomial
const PS_YES: u8 = 2;

// The status of a value of two operands of statuses `a` and `b`.
const fn p_st(a: u8, b: u8) u8 {
    return if a == PS_NO || b == PS_NO {
        PS_NO
    } else if a == PS_UNKNOWN || b == PS_UNKNOWN {
        PS_UNKNOWN
    } else {
        PS_YES
    };
}

const fn p_of(st: u8) Poly {
    return Poly { st: st, deg: 0, m: 0, rng: false, lo: 0, hi: 0, tog: false };
}

// A value of `w` bits the same on every iteration.
const fn p_inv(w: u32) Poly {
    return Poly { st: PS_YES, deg: 0, m: w as u8, rng: false, lo: 0, hi: 0, tog: false };
}

const fn p_const(w: u32, c: i64) Poly {
    return Poly { st: PS_YES, deg: 0, m: w as u8, rng: true, lo: c, hi: c, tog: false };
}

// A value of `w` bits that alternates between two values (`Poly.tog`).
const fn p_tog(w: u32) Poly {
    return Poly { st: PS_YES, deg: 1, m: w as u8, rng: false, lo: 0, hi: 0, tog: true };
}

// The facts of a value of operands `x` and `y` (`w` bits, each PS_YES), one of them alternating: an
// alternating value when the other is too or the same on every iteration.
const fn tog_of(x: Poly, y: Poly, w: u32) Poly {
    return if (x.tog || x.deg == 0) && (y.tog || y.deg == 0) {
        p_tog(w)
    } else {
        p_of(PS_NO)
    };
}

const fn p_zero(w: u32) Poly {
    return p_const(w, 0);
}

// The facts of value `v` the loop does not define.
const fn const_fact(b: &Body, ptr: u32, v: Value) Poly {
    let w = type_bits(b.type_of(v), ptr);
    if is_const(b, v) {
        return p_const(w, sign_extend(raw_const(b, v), w));
    }
    return p_inv(w);
}

// The facts of a value that is `x` on some runs of the loop and `y` on the others (`w` bits).
const fn either(x: Poly, y: Poly, w: u32) Poly {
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

// `f` (`w` bits) times a constant: its degree and bits, no interval.
const fn scaled(f: Poly, w: u32) Poly {
    return if f.st != PS_YES || f.tog {
        f
    } else {
        Poly { st: PS_YES, deg: f.deg, m: (f.m as u32).min(w) as u8, rng: false, lo: 0, hi: 0, tog: false }
    };
}

// The facts of `x op y` in `w` bits, `op` an addition, a subtraction or a multiplication.
const fn arith_fact(op: u8, x: Poly, y: Poly, w: u32) Poly {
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

// The value of `x`; clears `ok` when there is none.
const fn ck(x: Option<i64>, ok: &mut bool) i64 {
    if let Some(v) = x {
        return v;
    }
    *ok = false;
    return 0;
}

// The interval of the products of intervals `x` and `y`; clears `ok` when one overflows.
const fn products(x: Poly, y: Poly, ok: &mut bool) (i64, i64) {
    let a = ck(x.lo.checked_mul(y.lo), ok);
    let b = ck(x.lo.checked_mul(y.hi), ok);
    let c = ck(x.hi.checked_mul(y.lo), ok);
    let d = ck(x.hi.checked_mul(y.hi), ok);
    return (a.min(b).min(c).min(d), a.max(b).max(c).max(d));
}

// The facts of instruction `t` (`w` bits) from its operands' (`fa`, `fb`, each PS_YES, not all of
// degree 0): ring operations keep a polynomial, a conversion keeps it in the bits it keeps, an exact right
// shift by a constant divides it.
const fn op_fact(b: &Body, ptr: u32, t: Inst, fa: Poly, fb: Poly, w: u32) Poly {
    let op = t.op;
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

// A fill or copy of consecutive elements (`LoopOpt::mem_run`): the destination `dst + r * scale + doff`,
// `r` header parameter `idx`; a fill's byte (`byte`, else the constant `k`), a copy's source `src + r *
// scale + soff`.
// `final_values` takes a copy of at most this many load and store pairs (`mem_pairs`).
pub(package) const MR_PAIRS: usize = 8;

struct MemRun {
    copy: bool,
    dst: Value,
    dst_load: u32, // invariant base-pointer load inside loop (`NONE` if `dst` is already outside)
    src: Value,
    idx: u32,
    scale: u32,
    doff: u32,
    soff: u32,
    byte: Value,
    k: u64,
    extra: u32, // the store's runs past the back edge's: 1 in the header, 0 in the latch
}

extend MemRun as Copy {}

/// Whether instruction `t` of a loop computes its value without an effect and without a trap, so the loop
/// may not run: the arithmetic, comparisons, conversions and selects of scalars, a division by a constant
/// it may take (not 0, a signed one not -1).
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

// Whether instruction `t` is side-effect-free and non-trapping for `dead_loop`.
const fn dead_pure(b: &Body, t: Inst) bool {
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

// Whether quotient or remainder `t` (a scalar) is by a constant it may take: not 0, a signed one not -1.
const fn by_constant(b: &Body, t: Inst) bool {
    if !is_const(b, t.b) || t.ty == T_I128 {
        return false;
    }
    let d = raw_const(b, t.b) & mask_of(type_bits(t.ty, 8));
    return d != 0 && (t.op == O_UDIV || t.op == O_UREM || d != mask_of(type_bits(t.ty, 8)));
}

// Whether addresses `x` and `y` are one: the same value, or the same `ptradd` of the same operands.
const fn same_address(b: &Body, x: Value, y: Value) bool {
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

// Value `v` of `from` bits as type `ty`: zero-extended or truncated.
fn cf_conv(b: &mut Body, v: Value, from: u32, ty: u8, ptr: u32, at: u32) Value {
    let to = type_bits(ty, ptr);
    if to == from {
        return v;
    }
    return b.push_at(Inst { op: ast::pick(to > from, O_ZEXT, O_TRUNC), ty: ty, aux: 0, a: v, b: VNONE, c: VNONE }, at);
}

// The constant `v` of type `ty`, a 128-bit one as a wide constant.
fn cf_wide_const(b: &mut Body, ty: u8, v: u64, at: u32) Value {
    if ty != T_I128 {
        return b.push_at(iconst_of(ty, v), at);
    }
    let w = b.words.len() as u32;
    b.words.push(v);
    b.words.push(0);
    return b.push_at(Inst { op: O_WCONST, ty: T_I128, aux: 0, a: w, b: 2, c: VNONE }, at);
}

const fn bin(op: u8, ty: u8, a: Value, b: Value) Inst {
    return Inst { op: op, ty: ty, aux: 0, a: a, b: b, c: VNONE };
}

// The integer constant `v` of type `ty` (up to 64 bits), truncated to it.
const fn iconst_of(ty: u8, v: u64) Inst {
    return iconst(ty, v & mask_of(type_bits(ty, 8)));
}

// The amount constant `v` shifts by (a wide constant's when its high word is 0); ~0 when it is none.
const fn shift_amount(b: &Body, v: Value) u64 {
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

// The 64 bits of integer constant `v`, as stored.
const fn raw_const(b: &Body, v: Value) u64 {
    let t = b.insts[v as usize];
    return t.a as u64 | t.b as u64 << 32;
}

// An unsigned bound on `v`'s `w` bits from the instructions that make it, `depth` deep: a constant, an
// `and` with a constant, a right shift by one, a zero extension; else all ones.
const fn top_of(b: &Body, v: Value, w: u32, depth: u32) u64 {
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

// `x`'s low `w` bits as a signed or an unsigned integer (`w` below 64 when unsigned).
const fn int_value(x: u64, w: u32, signed: bool) i64 {
    return if signed {
        sign_extend(x, w)
    } else {
        (x & mask_of(w)) as i64
    };
}

// The least and greatest signed values of `w` bits, and the greatest unsigned one, within i64.
const fn smin(w: u32) i64 {
    return if w >= 64 {
        i64::MIN
    } else {
        -(1i64 << w - 1)
    };
}

const fn smax(w: u32) i64 {
    return if w >= 64 {
        i64::MAX
    } else {
        (1i64 << w - 1) - 1
    };
}

const fn umax(w: u32) i64 {
    return if w >= 63 {
        i64::MAX
    } else {
        (1i64 << w) - 1
    };
}

// The greatest and least values of `w` bits, signed or not, as stored.
const fn type_max(w: u32, signed: bool) u64 {
    return if signed {
        mask_of(w) >> 1
    } else {
        mask_of(w)
    };
}

const fn type_min(w: u32, signed: bool) u64 {
    return if signed {
        (mask_of(w) >> 1) + 1
    } else {
        0
    };
}

// The twos in `j!`, and its odd part.
const fn factorial_twos(j: u32) u32 {
    let mut n: u32 = 0;
    for i in 2..j + 1 {
        n += (i as u64).trailing_zeros() as u32;
    }
    return n;
}

const fn factorial_odd(j: u32) u64 {
    let mut p: u64 = 1;
    for i in 2..j + 1 {
        let x = i as u64;
        p *= x >> x.trailing_zeros() as u64;
    }
    return p;
}

// The inverse of odd `x` modulo 2^64 (Newton's iteration: each step doubles the bits that hold).
const fn inverse_of(x: u64) u64 {
    let mut y = x;
    for _ in 0..5 {
        y = y.wrapping_mul(2u64.wrapping_sub(x.wrapping_mul(y)));
    }
    return y;
}

// `v` grown to `n` facts, when shorter.
fn grow_poly(v: &mut Vector<Poly>, n: usize) {
    if v.len() >= n {
        return;
    }
    v.reserve(n - v.len());
    while v.len() < n {
        v.push(p_of(PS_UNKNOWN));
    }
}

// `pointer_ivs` takes at most this many pointers per loop.
const PIV_MAX: usize = 8;
// `wide_ivs` widens at most this many counters of one loop.
const WIDE_MAX: usize = 4;
// `pointer_ivs`: several blocks of a loop jump back to its first.
const PIV_MANY: u32 = NONE - 1;

// Whether block `x` lies in the loop block `h` heads (`inner`: per block its innermost loop's first block,
// `lparent`: per first block the one of the loop around it; a block made since has none).
const fn piv_within(inner: []u32, lparent: []u32, h: u32, x: u32) bool {
    if x as usize >= inner.len() {
        return false;
    }
    let mut l = inner[x as usize];
    // Each step leaves one loop.
    while l != NONE {
        if l == h {
            return true;
        }
        l = lparent[l as usize];
    }
    return false;
}

/// LLVM's loop strength reduction where accesses step their address (`Package.postinc`): a loop whose
/// counter steps by a constant carries, per base from before the loop that the counter indexes in the
/// loop's first block with one scale for two or more accesses, a pointer: the base, plus the counter
/// times the scale, plus the offset of the last access or pair through it. The accesses read it at their
/// offsets less that one, so the last reads it at 0, and it steps after them in that block (in a loop of
/// one block right before the back edge, where the code generator steps it in that access: arm64's
/// post-indexed `ldr`, `ldp`, `str`, `stp`), where each iteration added the scaled counter to the base. In
/// a loop of one block, a counter that only steps, indexes them and meets its bound gives its exit test
/// to the first pointer and goes. A loop of several blocks has one block that jumps back (`inner`,
/// `lparent`: the loop nesting of `opt::Opt`), which passes the stepped pointers. Whether it changed a
/// loop; the caller's rebuild then drops what it left unused and renumbers the body
/// (`opt::Opt::pointer_ivs`). `map` is scratch.
fn piv_retarget_entry(b: &mut Body, e: u32, te: Inst, ee: u32, pre: u32) {
    let noargs: []Value = [];
    let to_pre = b.edge(pre, noargs);
    let ek = b.blocks[e as usize];
    let ti = (ek.start + ek.len - 1) as usize;
    if te.op == O_JMP {
        b.insts.index_mut(ti).a = to_pre;
    } else if ee == te.b {
        b.insts.index_mut(ti).b = to_pre;
    } else {
        b.insts.index_mut(ti).c = to_pre;
    }
}

fn piv_count_into(b: &Body, ni: usize, npar: usize, es: &mut Vector<u32>, cnt: &mut Vector<u32>) {
    fill(cnt, ni + npar, 0);
    for k in 0..b.blocks.len() {
        piv_count(b, k as u32, cnt, ni, npar, true, es);
    }
}

const fn loop_lt_cmp(ci: Inst, in_taken: bool, ne: bool, pa: bool) (Value, Value, u16) {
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

const fn pack_lane(b: &mut Body, w: u32, j: u32, lb: u32, v: u64) {
    let bit = (j * lb) as u64;
    let at = (w as u64 + bit / 64) as usize;
    b.words[at] = b.words[at] | v << bit % 64;
}

const fn back_edge(b: &Body, h: u32, u: u32) u32 {
    let tu = term(b, u);
    for j in 0..edge_count(tu) {
        let e = edge_of(b, tu, j);
        if b.edge_target(e) == h {
            return e;
        }
    }
    return NONE;
}

pub(package) struct LoopLatches {
    into: Vector<u32>,
    psum: Vector<u32>,
    latch: Vector<u32>,
    es: Vector<u32>,
    pblk: Vector<u32>,
    read: Vector<bool>,
    has_loops: bool,
}

extend LoopLatches {
    pub(package) const fn new() Self {
        return LoopLatches {};
    }

    fn build_into(self: &mut Self, b: &Body, inner: []u32, lparent: []u32) {
        let nb = b.blocks.len();
        self.has_loops = false;
        fill(&mut self.into, nb, 0);
        fill(&mut self.psum, nb, 0);
        fill(&mut self.latch, nb, NONE);
        for k in 0..nb {
            b.succ_edges(term(b, k as u32), &mut self.es);
            for e in 0..self.es.len() {
                let tg = b.edge_target(self.es[e]) as usize;
                self.into[tg] += 1;
                self.psum[tg] = self.psum[tg].wrapping_add(k as u32);
                if tg == k || piv_within(inner, lparent, tg as u32, k as u32) {
                    self.latch[tg] = ast::pick(self.latch[tg] == NONE, k as u32, PIV_MANY);
                    self.has_loops = true;
                }
            }
        }
    }
}

fn piv_apply_map(b: &mut Body, map: &Vector<Value>, ni: usize, npar: usize, skip: []u32, es: &mut Vector<u32>) {
    for k in 0..b.blocks.len() {
        let bk = b.blocks[k];
        for i in bk.start..bk.start + bk.len {
            if !skip.contains(&i) {
                let t = piv_mapped(b, b.insts[i as usize], map, ni, npar, es);
                b.insts[i as usize] = t;
            }
        }
    }
}

pub(package) fn pointer_ivs(
    b: &mut Body,
    inner: []u32,
    lparent: []u32,
    map: &mut Vector<Value>,
    ll: &mut LoopLatches,
    cnt: &mut Vector<u32>,
) bool {
    let nb = b.blocks.len();
    ll.build_into(b, inner, lparent);
    if !ll.has_loops {
        return false;
    }
    let ni = b.insts.len();
    let npar = b.params.len();
    fill(map, ni + npar, NONE);
    piv_count_into(b, ni, npar, &mut ll.es, cnt);
    let mut any = false;
    for h in 0..nb as u32 {
        let u = ll.latch[h as usize];
        if ll.into[h as usize] == 2 && u != NONE && u != PIV_MANY && piv_loop(
            b,
            h,
            ll.psum[h as usize].wrapping_sub(u),
            u,
            map,
            ni,
            npar,
            cnt,
        ) {
            any = true;
        }
    }
    if any {
        let empty: []u32 = [];
        piv_apply_map(b, map, ni, npar, empty, &mut ll.es);
    }
    return any;
}

/// The loops whose counter feeds only its step by 1 and the exit test (`while i < n`, `i != n`, signed
/// or unsigned, `n` from before the loop) count the iterations left down to 0 (RyuJIT's
/// optMakeLoopDownwardsCounted): the counter starts at `n - i0`, steps by -1 and meets 0, so `n` is not
/// live in the loop and the step sets the flags its test reads. The loop is entered only where `i0 < n`
/// (the rotated loop's guard, or constants), so it runs `n - i0` times in both forms. Whether it changed a
/// loop; the caller's rebuild renumbers the body (`opt::Opt::down_counts`).
pub(package) fn down_counts(b: &mut Body, inner: []u32, lparent: []u32, ll: &mut LoopLatches, cnt: &mut Vector<u32>) bool {
    let nb = b.blocks.len();
    ll.build_into(b, inner, lparent);
    if !ll.has_loops {
        return false;
    }
    let ni = b.insts.len();
    let npar = b.params.len();
    piv_count_into(b, ni, npar, &mut ll.es, cnt);
    let mut any = false;
    for h in 0..nb as u32 {
        let u = ll.latch[h as usize];
        if ll.into[h as usize] == 2 && u != NONE && u != PIV_MANY {
            let e = ll.psum[h as usize].wrapping_sub(u);
            let g = ast::pick(ll.into[e as usize] == 1, ll.psum[e as usize], NONE);
            if e != u && down_loop(b, h, e, g, u, cnt, ni) {
                any = true;
            }
        }
    }
    return any;
}

// `down_counts` of the loop block `h` heads, which `e` enters (from `g`, its one predecessor, or NONE)
// and whose block `u` jumps back: whether it changed it. `cnt` holds the reads of the body's `ni`
// instructions, then its parameters (`piv_count`).
fn down_loop(b: &mut Body, h: u32, e: u32, g: u32, u: u32, cnt: &Vector<u32>, ni: usize) bool {
    let tu = term(b, u);
    let te = term(b, e);
    if tu.op != O_BR || tu.a == VNONE || (tu.a & (VPARAM | VFLAG)) != 0 || te.op != O_BR && te.op != O_JMP {
        return false;
    }
    let on_true = b.edge_target(tu.b) == h;
    if on_true == (b.edge_target(tu.c) == h) || cnt[tu.a as usize] != 1 {
        return false;
    }
    let back = ast::pick(on_true, tu.b, tu.c);
    let c = b.insts[tu.a as usize];
    if c.op != O_ICMP {
        return false;
    }
    // The comparison as it holds on the back edge, of the stepped counter `x` with the bound `n`.
    let hb = b.blocks[h as usize];
    let mut cd = ast::pick(on_true, c.aux, opposite(c.aux));
    let mut q = stepped_param(b, hb, back, c.a);
    let (x, n) = if q != NONE {
        (c.a, c.b)
    } else {
        q = stepped_param(b, hb, back, c.b);
        cd = mirror(cd);
        (c.b, c.a)
    };
    let ty = b.type_of(x);
    if q == NONE || cd != C_ULT && cd != C_SLT && cd != C_NE || !is_int(ty) || ty == T_PTR || ty == T_I128 || cnt[ni + (hb.param_start + q) as usize] != 1 || cnt[x as usize] != 2 {
        return false;
    }
    // The edge into the loop, and the branch that guards it.
    let ee = if te.op == O_JMP {
        te.a
    } else {
        ast::pick(b.edge_target(te.b) == h, te.b, te.c)
    };
    let (gt, ge) = if te.op == O_BR {
        (te, ee)
    } else if g != NONE && term(b, g).op == O_BR {
        let t = term(b, g);
        (t, ast::pick(b.edge_target(t.b) == e, t.b, t.c))
    } else {
        (te, NONE)
    };
    let i0 = b.edge_arg(ee, q);
    let w = type_bits(ty, 8);
    let m = mask_of(w);
    let ki = int_bits(b, i0);
    let kn = int_bits(b, n);
    // Constants: `i0 < n` in the comparison's sense.
    let mut below = ki.is_some() && kn.is_some() && (cd == C_NE && (ki.unwrap() & m) != (kn.unwrap() & m) || cd == C_ULT && (ki.unwrap() & m) < (kn.unwrap() & m) || cd == C_SLT && sign_extend(
        ki.unwrap(),
        w,
    ) < sign_extend(kn.unwrap(), w));
    let guarded = ge != NONE && b.edge_target(gt.b) != b.edge_target(gt.c) && gt.a != VNONE && (gt.a & (VPARAM | VFLAG)) == 0 && b.insts[gt.a as usize].op == O_ICMP;
    if !below && guarded {
        let gc = b.insts[gt.a as usize];
        let gcd = ast::pick(ge == gt.b, gc.aux, opposite(gc.aux));
        below = entry_below(b, cd, i0, n, gcd, gc.a, gc.b);
    }
    if !below {
        return false;
    }
    // The counter starts at `n - i0`: `n` itself from 0 when the guard reads it (it is made before), else
    // in a new block on the entry edge, with the 0 the test reads.
    let one = ast::pick(
        b.insts[x as usize].a == (VPARAM | hb.param_start + q),
        b.insts[x as usize].b,
        b.insts[x as usize].a,
    );
    let mut args = Vector::<Value>::new();
    for a in 0..b.edge_nargs(ee) {
        args.push(b.edge_arg(ee, a));
    }
    let ek = b.blocks[e as usize];
    let ti = ek.start + ek.len - 1;
    let (ne, zero) = if ki == Some(0u64) && kn.is_none() {
        args[q as usize] = n;
        (b.edge(h, &args), i0)
    } else {
        let none: []u8 = [];
        let pre = b.add_block(none);
        push_count(b, e);
        b.begin(pre);
        let j0 = if kn.is_some() && ki.is_some() {
            piv_put(b, iconst(ty, kn.unwrap().wrapping_sub(ki.unwrap()) & m), ti)
        } else {
            piv_put(b, Inst { op: O_SUB, ty: ty, aux: 0, a: n, b: i0, c: VNONE }, ti)
        };
        let z = piv_put(b, iconst(ty, 0), ti);
        args[q as usize] = j0;
        let to_h = b.edge(h, &args);
        let _ = piv_put(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: to_h, b: 0, c: 0 }, ti);
        let noargs: []Value = [];
        (b.edge(pre, noargs), z)
    };
    if te.op == O_JMP {
        b.insts.index_mut(ti as usize).a = ne;
    } else if ee == te.b {
        b.insts.index_mut(ti as usize).b = ne;
    } else {
        b.insts.index_mut(ti as usize).c = ne;
    }
    b.insts[x as usize] = Inst { op: O_SUB, ty: ty, aux: 0, a: VPARAM | hb.param_start + q, b: one, c: VNONE };
    b.insts[tu.a as usize] = Inst { op: O_ICMP, ty: T_I8, aux: ast::pick(on_true, C_NE, C_EQ), a: x, b: zero, c: VNONE };
    return true;
}

// The header parameter of `hb` (its index among them) that `x` steps by 1 (`q + 1`) and the back edge
// `back` passes `x` as; NONE when none.
const fn stepped_param(b: &Body, hb: Block, back: u32, x: Value) u32 {
    if x == VNONE || (x & (VPARAM | VFLAG)) != 0 || b.insts[x as usize].op != O_ADD {
        return NONE;
    }
    let t = b.insts[x as usize];
    let p = ast::pick(piv_param(hb, t.a), t.a, t.b);
    let k = ast::pick(p == t.a, t.b, t.a);
    if !piv_param(hb, p) || int_bits(b, k).is_none() || (int_bits(b, k).unwrap() & mask_of(type_bits(t.ty, 8))) != 1 {
        return NONE;
    }
    let q = (p & ~VPARAM) - hb.param_start;
    return ast::pick(b.edge_arg(back, q) == x, q, NONE);
}

// Whether comparison `cd0` of `l` and `r`, which holds where a loop is entered, keeps its counter's first
// value `i0` below its bound `n` in the sense of the loop's test `cd` (`down_counts`): signed for `<s`,
// unsigned for `<u`, and either or `i0 != n` for `!=` (the counter meets the bound by steps of 1).
const fn entry_below(b: &Body, cd: u16, i0: Value, n: Value, cd0: u16, l: Value, r: Value) bool {
    let (gc, v) = if l == n {
        (cd0, r)
    } else if r == n {
        (mirror(cd0), l)
    } else {
        return false;
    };
    // `n gc v` holds.
    let w = type_bits(b.type_of(n), 8);
    let m = mask_of(w);
    let kv = int_bits(b, v);
    let ki = int_bits(b, i0);
    let both = kv.is_some() && ki.is_some();
    let kv0 = kv.unwrap_or(0) & m;
    let ki0 = ki.unwrap_or(0) & m;
    let signed = gc == C_SGT && (v == i0 || both && sign_extend(kv0, w) >= sign_extend(ki0, w)) || gc == C_SGE && both && sign_extend(
        kv0,
        w,
    ) > sign_extend(ki0, w);
    let unsigned = gc == C_UGT && (v == i0 || both && kv0 >= ki0) || gc == C_UGE && both && kv0 > ki0 || gc == C_NE && both && kv0 == 0 && ki0 == 0;
    let differ = gc == C_NE && (v == i0 || both && kv0 == ki0);
    return cd == C_SLT && signed || cd == C_ULT && unsigned || cd == C_NE && (signed || unsigned || differ);
}

/// The 32-bit counters that an extension to 64 bits reads in their loop (`zext.i64 q`: an index) are
/// carried extended where the target's 32-bit operations clear the bits above and its addresses take no
/// extended 32-bit index (`Package.wide_ivs`, x86-64; RyuJIT's IV widening): the header parameter holds
/// the extended value, which the extensions read, and the counter's 32-bit readers read its truncation,
/// made first in the header; each edge into the header passes its argument extended, in a new block on
/// the entry edge and before the latch's branch, where the code generator reads the 32-bit step's result
/// as it is (`lv::FOLD_ZX32`). The counter's arithmetic stays 32-bit, so no wrap changes. At most
/// WIDE_MAX counters per loop; a loop whose blocks another one changed waits. Whether it changed a loop;
/// the caller's rebuild drops the extensions and renumbers the body (`opt::Opt::wide_ivs`).
pub(package) fn wide_ivs(b: &mut Body, inner: []u32, lparent: []u32, map: &mut Vector<Value>, ll: &mut LoopLatches) bool {
    let nb = b.blocks.len();
    ll.build_into(b, inner, lparent);
    if !ll.has_loops {
        return false;
    }
    let ni = b.insts.len();
    let npar = b.params.len();
    // Per parameter, its block (`pblk`), so the scan below is O(1) per zext instead of O(nb).
    fill(&mut ll.pblk, npar, NONE);
    for h in 0..nb {
        let hb = b.blocks[h];
        for q in hb.param_start..hb.param_start + hb.param_len as u32 {
            ll.pblk[q as usize] = h as u32;
        }
    }
    // Per parameter, whether an extension in a loop it heads reads it.
    fill(&mut ll.read, npar, false);
    let mut any_read = false;
    for k in 0..nb {
        let bk = b.blocks[k];
        for i in bk.start..bk.start + bk.len {
            let t = b.insts[i as usize];
            if t.op != O_ZEXT || t.ty != T_I64 || (t.a & VPARAM) == 0 || (t.a & VFLAG) != 0 || t.a == VNONE || b.params[(t.a & ~VPARAM) as usize] != T_I32 {
                continue;
            }
            let q = t.a & ~VPARAM;
            let h = ll.pblk[q as usize];
            // The parameter's block heads a loop that holds the extension.
            if h != NONE && (h == k as u32 || piv_within(inner, lparent, h, k as u32)) {
                ll.read[q as usize] = true;
                any_read = true;
            }
        }
    }
    if !any_read {
        return false;
    }
    fill(map, ni + npar, NONE);
    let mut touched = Vector::<bool>::new();
    touched.resize_default(nb);
    let mut skip = Vector::<u32>::new();
    let mut any = false;
    for h in 0..nb as u32 {
        let u = ll.latch[h as usize];
        if ll.into[h as usize] != 2 || u == NONE || u == PIV_MANY {
            continue;
        }
        let e = ll.psum[h as usize].wrapping_sub(u);
        if e == u || touched[h as usize] || touched[u as usize] || touched[e as usize] {
            continue;
        }
        if wide_loop(b, h, e, u, &ll.read, map, ni, &mut skip) {
            touched[h as usize] = true;
            touched[u as usize] = true;
            touched[e as usize] = true;
            any = true;
        }
    }
    if !any {
        return false;
    }
    // The readers read the new values; not the truncations, which read the parameters themselves.
    piv_apply_map(b, map, ni, npar, skip[0..skip.len()], &mut ll.es);
    return true;
}

// `wide_ivs` of the loop block `h` heads, which `e` enters and whose block `u` jumps back: whether it
// changed it. `read` marks the parameters an extension in their loop reads; `map` takes the new values of
// the `ni` instructions, then the parameters; `skip` takes the truncations.
fn wide_loop(
    b: &mut Body,
    h: u32,
    e: u32,
    u: u32,
    read: &Vector<bool>,
    map: &mut Vector<Value>,
    ni: usize,
    skip: &mut Vector<u32>,
) bool {
    let te = term(b, e);
    let tu = term(b, u);
    if te.op != O_JMP && te.op != O_BR || tu.op != O_JMP && tu.op != O_BR {
        return false;
    }
    let back = if tu.op == O_JMP {
        tu.a
    } else {
        ast::pick(b.edge_target(tu.b) == h, tu.b, tu.c)
    };
    let ee = if te.op == O_JMP {
        te.a
    } else {
        ast::pick(b.edge_target(te.b) == h, te.b, te.c)
    };
    if b.edge_target(back) != h || b.edge_target(ee) != h || tu.op == O_BR && b.edge_target(tu.b) == b.edge_target(tu.c) || te.op == O_BR && b.edge_target(
        te.b,
    ) == b.edge_target(te.c) {
        return false;
    }
    // The counters: 32-bit parameters an extension reads, which the back edge passes a 32-bit instruction's
    // value.
    let hb = b.blocks[h as usize];
    let mut qs = StaticVector::<u32, WIDE_MAX>::new();
    for q in 0..hb.param_len as u32 {
        let x = b.edge_arg(back, q);
        if read[(hb.param_start + q) as usize] && x != VNONE && (x & (VPARAM | VFLAG)) == 0 && x as usize < ni && qs.len() < WIDE_MAX {
            qs.push(q);
        }
    }
    if qs.len() == 0 {
        return false;
    }
    let none: []u8 = [];
    let mut args = Vector::<Value>::new();
    let at = hb.start;
    // The entry edge passes each counter's start extended, from a new block.
    let pre = b.add_block(none);
    push_count(b, e);
    b.begin(pre);
    for a in 0..b.edge_nargs(ee) {
        args.push(b.edge_arg(ee, a));
    }
    for g in 0..qs.len() {
        let q = qs[g];
        let x = args[q as usize];
        args[q as usize] = if int_bits(b, x).is_some() {
            piv_put(b, iconst(T_I64, int_bits(b, x).unwrap() & 0xFFFFFFFF), at)
        } else {
            piv_put(b, Inst { op: O_ZEXT, ty: T_I64, aux: 0, a: x, b: VNONE, c: VNONE }, at)
        };
    }
    let to_h = b.edge(h, &args);
    let _ = piv_put(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: to_h, b: 0, c: 0 }, at);
    piv_retarget_entry(b, e, te, ee, pre);
    // The parameters hold the extended values: their 32-bit readers read the truncations, their extensions
    // the parameters.
    for g in 0..qs.len() {
        let p = hb.param_start + qs[g];
        b.params[p as usize] = T_I64;
    }
    wide_block(b, h, h, u, back, &qs, map, ni, skip, true);
    if u != h {
        wide_block(b, u, h, u, back, &qs, map, ni, skip, false);
    }
    // Every extension of a counter, in the loop or after it, reads the parameter.
    for k in 0..b.blocks.len() {
        let bk = b.blocks[k];
        for i in bk.start..bk.start + bk.len {
            let t = b.insts[i as usize];
            if i as usize < ni && t.op == O_ZEXT && t.ty == T_I64 && wide_param(hb, &qs, t.a) {
                map[i as usize] = t.a;
            }
        }
    }
    return true;
}

// Whether `v` is one of the counters `qs` of header `hb` (`wide_ivs`).
const fn wide_param(hb: Block, qs: &StaticVector<u32, WIDE_MAX>, v: Value) bool {
    if v == VNONE || (v & VFLAG) != 0 || (v & VPARAM) == 0 {
        return false;
    }
    for g in 0..qs.len() {
        if v == (VPARAM | hb.param_start + qs[g]) {
            return true;
        }
    }
    return false;
}

// Block `k` of the loop `h` heads, latch `u` (back edge `back`), again (`wide_ivs`): the header first
// truncates each counter `qs` (`head`), the latch extends each value the back edge passes them before its
// branch; an extension of a counter goes (its readers read the parameter). `map` takes the new values of
// the `ni` instructions; `skip` the truncations.
fn wide_block(
    b: &mut Body,
    k: u32,
    h: u32,
    u: u32,
    back: u32,
    qs: &StaticVector<u32, WIDE_MAX>,
    map: &mut Vector<Value>,
    ni: usize,
    skip: &mut Vector<u32>,
    head: bool,
) {
    let kb = b.blocks[k as usize];
    let hb = b.blocks[h as usize];
    b.begin(k);
    if head {
        for g in 0..qs.len() {
            let p = VPARAM | hb.param_start + qs[g];
            let tq = piv_put(b, Inst { op: O_TRUNC, ty: T_I32, aux: 0, a: p, b: VNONE, c: VNONE }, kb.start);
            skip.push(tq);
            map[ni + (p & ~VPARAM) as usize] = tq;
        }
    }
    for i in kb.start..kb.start + kb.len {
        let t = b.insts[i as usize];
        if t.op == O_ZEXT && t.ty == T_I64 && wide_param(hb, qs, t.a) {
            map[i as usize] = t.a;
            continue;
        }
        if i + 1 < kb.start + kb.len || k != u {
            map[i as usize] = piv_put(b, t, i);
            continue;
        }
        // The latch's branch: the back edge passes the counters' next values extended.
        let mut args = Vector::<Value>::new();
        for a in 0..b.edge_nargs(back) {
            args.push(b.edge_arg(back, a));
        }
        for g in 0..qs.len() {
            let q = qs[g];
            args[q as usize] = piv_put(
                b,
                Inst { op: O_ZEXT, ty: T_I64, aux: 0, a: args[q as usize], b: VNONE, c: VNONE },
                i,
            );
        }
        let nb = b.edge(h, &args);
        let mut tt = t;
        if t.op == O_JMP {
            tt.a = nb;
        } else if back == t.b {
            tt.b = nb;
        } else {
            tt.c = nb;
        }
        map[i as usize] = piv_put(b, tt, i);
    }
}

// Count (`up`) or uncount the reads of block `k`'s instructions and edges in `cnt` (`pointer_ivs`): of
// the values before the first change (`ni` instructions, `npar` parameters). `es`: scratch.
fn piv_count(b: &Body, k: u32, cnt: &mut Vector<u32>, ni: usize, npar: usize, up: bool, es: &mut Vector<u32>) {
    let bk = b.blocks[k as usize];
    for i in bk.start..bk.start + bk.len {
        lv::uses_edges(b, b.insts[i as usize], es);
        for q in 0..es.len() {
            let v = es[q];
            if v == VNONE || (v & VFLAG) != 0 {
                continue;
            }
            let x = if (v & VPARAM) != 0 {
                ni + (v & ~VPARAM) as usize
            } else {
                v as usize
            };
            if (v & VPARAM) != 0 && (v & ~VPARAM) as usize >= npar || (v & VPARAM) == 0 && x >= ni {
                continue;
            }
            cnt[x] = if up {
                cnt[x] + 1
            } else {
                cnt[x] - 1
            };
        }
    }
}

// One pointer of `pointer_ivs`: base `base` indexed by counter parameter `q` (step `k`) with scale
// `scale`; `bias` the offset of the last access or pair through it, `size` that access's bytes.
struct Piv {
    base: Value,
    q: u32,
    scale: u16,
    k: i64,
    bias: i64,
    size: u32,
    n: u32, // its accesses
}

// `pointer_ivs` of the loop block `h` heads, which `e` enters from outside and whose block `u` jumps back
// (`h` itself for a loop of one block): whether it changed it. `map` takes the new values of the loop's, of
// the `ni` instructions and `npar` parameters before the first change; `cnt` holds their reads
// (`piv_count`), kept as the loop changes.
fn piv_loop(
    b: &mut Body,
    h: u32,
    e: u32,
    u: u32,
    map: &mut Vector<Value>,
    ni: usize,
    npar: usize,
    cnt: &mut Vector<u32>,
) bool {
    let th = term(b, h);
    let te = term(b, e);
    let tu = term(b, u);
    let single = u == h;
    if te.op != O_JMP && te.op != O_BR || tu.op != O_BR && (single || tu.op != O_JMP) {
        return false;
    }
    let back = if tu.op == O_JMP || b.edge_target(tu.b) == h {
        ast::pick(tu.op == O_JMP, tu.a, tu.b)
    } else {
        tu.c
    };
    // The edge that leaves a loop of one block.
    let out = if tu.op == O_JMP {
        NONE
    } else if back == tu.b {
        tu.c
    } else {
        tu.b
    };
    if b.edge_target(back) != h || out != NONE && b.edge_target(out) == h {
        return false;
    }
    let hb = b.blocks[h as usize];
    let mut es = Vector::<u32>::new();
    // The pointers, per counted index of a base from outside the loop; per loop instruction its pointer.
    let mut ps = StaticVector::<Piv, PIV_MAX>::new();
    let mut of = Vector::<u32>::new();
    of.resize_default(hb.len as usize);
    for i in hb.start..hb.start + hb.len {
        of[(i - hb.start) as usize] = NONE;
        let t = b.insts[i as usize];
        if t.op != O_PTRADD || !piv_param(hb, t.b) || t.a == VNONE || piv_param(hb, t.a) || piv_inst(hb, t.a) {
            continue;
        }
        let q = (t.b & ~VPARAM) - hb.param_start;
        let k = counter_step(b, h, back, q, single);
        if k == 0 {
            continue;
        }
        let mut g = NONE;
        for x in 0..ps.len() {
            if ps[x].base == t.a && ps[x].q == q && ps[x].scale == (t.aux & PTR_SCALE) {
                g = x as u32;
            }
        }
        if g == NONE && ps.len() < PIV_MAX {
            g = ps.len() as u32;
            ps.push(Piv { base: t.a, q: q, scale: t.aux & PTR_SCALE, k: k, bias: 0, size: 0, n: 0 });
        }
        of[(i - hb.start) as usize] = g;
    }
    // Each pointer's accesses: the last access or pair (two adjacent accesses of one kind and size at
    // consecutive offsets, from the first on) gives the bias. Per pointer, an access the next may pair
    // with (NONE: none).
    let mut pend = StaticVector::<u32, PIV_MAX>::new();
    for _ in 0..ps.len() {
        pend.push(NONE);
    }
    for i in hb.start..hb.start + hb.len {
        let t = b.insts[i as usize];
        if t.op != O_LOAD && t.op != O_STORE || !piv_inst(hb, t.a) || of[(t.a - hb.start) as usize] == NONE {
            continue;
        }
        let g = of[(t.a - hb.start) as usize] as usize;
        let size = type_bytes(
            if t.op == O_LOAD {
                t.ty
            } else {
                b.type_of(t.b)
            },
            8,
        );
        let off = (b.insts[t.a as usize].c as i32) as i64 + (t.c as i32) as i64;
        let pv = pend[g];
        if pv != NONE && pv + 1 == i && b.insts[pv as usize].op == t.op && ps[g].size == size && ps[g].bias + size as i64 == off && (size == 4 || size == 8 || size == 16) {
            pend[g] = NONE;
        } else {
            ps[g].bias = off;
            ps[g].size = size;
            pend[g] = i;
        }
        ps[g].n += 1;
    }
    // The exit test the pointers of the first counter with an access take over: an unsigned or equality
    // `icmp` of that counter's next value with a bound from before the loop, which the branch alone reads,
    // when the counter steps up and only that test, its step and its pointers' addresses read it. The
    // counter then goes, so even a pointer of one access pays.
    let mut first = NONE;
    for x in 0..ps.len() {
        if first == NONE && ps[x].n != 0 {
            first = x as u32;
        }
    }
    let mut test = VNONE;
    let mut bound = VNONE;
    let mut tq = NONE;
    if first != NONE && single {
        let f = ps[first as usize];
        let c = VPARAM | hb.param_start + f.q;
        let n = b.edge_arg(back, f.q);
        if f.k > 0 && f.scale > 0 && piv_inst(hb, th.a) && b.insts[th.a as usize].op == O_ICMP {
            let ct = b.insts[th.a as usize];
            let other = if ct.a == n {
                ct.b
            } else if ct.b == n {
                ct.a
            } else {
                VNONE
            };
            let pred = ct.aux == C_EQ || ct.aux == C_NE || ct.aux >= C_ULT && ct.aux <= C_UGE;
            if pred && other != VNONE && other != n && (other & VFLAG) == 0 && !piv_inst(hb, other) && !piv_param(
                hb,
                other,
            ) {
                // The counter's readers: its step, then each address of a pointer of it.
                let mut mc: u32 = 1;
                for i in hb.start..hb.start + hb.len {
                    let g = of[(i - hb.start) as usize];
                    mc += (g != NONE && ps[g as usize].q == f.q) as u32;
                }
                let (uc, un, ut) = piv_uses(cnt, ni, npar, c, n, th.a);
                if uc == mc && un == 2 && ut == 1 {
                    test = th.a;
                    bound = other;
                    tq = f.q;
                }
            }
        }
    }
    // The entry edge. A constant address of a slot lies in it (`lir::verify`): where the first pointer's
    // first value or its value past the last iteration would not (`piv_in_slot`; with its bias, the end of
    // a loop over a slot's elements lies past it), the counter keeps its exit test.
    let ee = if te.op == O_JMP {
        te.a
    } else if b.edge_target(te.b) == h {
        te.b
    } else {
        te.c
    };
    if test != VNONE {
        let f = ps[first as usize];
        if !piv_in_slot(b, f, bound) || !piv_in_slot(b, f, b.edge_arg(ee, f.q)) {
            test = VNONE;
            tq = NONE;
        }
    }
    // Per pointer, its parameter after the loop's own (NONE: no pointer): one of two or more accesses, or
    // of the counter whose exit test the first takes over, whose first value lies in its slot.
    let mut used = StaticVector::<u32, PIV_MAX>::new();
    let mut np: u32 = 0;
    for x in 0..ps.len() {
        if (ps[x].n >= 2 || ps[x].q == tq) && piv_in_slot(b, ps[x], b.edge_arg(ee, ps[x].q)) {
            used.push(np);
            np += 1;
        } else {
            used.push(NONE);
        }
    }
    if np == 0 {
        return false;
    }
    // The reads of the blocks it changes go, and come back once changed.
    piv_count(b, h, cnt, ni, npar, false, &mut es);
    piv_count(b, e, cnt, ni, npar, false, &mut es);
    if !single {
        piv_count(b, u, cnt, ni, npar, false, &mut es);
    }
    let last = hb.start + hb.len - 1;
    // The new preheader: each pointer's initial value from the entry edge's counter, then the loop with
    // the entry edge's arguments and those.
    let none: []u8 = [];
    let pre = b.add_block(none);
    push_count(b, e);
    b.begin(pre);
    let mut args = Vector::<Value>::new();
    for q in 0..b.edge_nargs(ee) {
        args.push(b.edge_arg(ee, q));
    }
    for x in 0..ps.len() {
        if used[x] != NONE {
            let p = ps[x];
            let v = piv_at(b, p, b.edge_arg(ee, p.q), hb.start);
            args.push(v);
        }
    }
    // The first pointer's value past the last iteration, for the exit test.
    let end = if test != VNONE {
        piv_at(b, ps[first as usize], bound, test)
    } else {
        VNONE
    };
    let to_h = b.edge(h, &args);
    let _ = piv_put(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: to_h, b: 0, c: 0 }, last);
    // The entry edge enters the new preheader.
    piv_retarget_entry(b, e, te, ee, pre);
    // The loop's parameters: its own, then the pointers. Per old instruction and parameter, its new value
    // (NONE: the same).
    let start = b.params.len() as u32;
    for q in 0..hb.param_len as u32 {
        let pt = b.params[(hb.param_start + q) as usize];
        b.params.push(pt);
    }
    for _ in 0..np {
        b.params.push(T_PTR);
    }
    for q in 0..hb.param_len as u32 {
        map[ni + (hb.param_start + q) as usize] = VPARAM | start + q;
    }
    let p0 = start + hb.param_len as u32;
    b.blocks.index_mut(h as usize).param_start = start;
    b.blocks.index_mut(h as usize).param_len = hb.param_len + np as u16;
    // The loop again: each access through an address of a pointer at its offset from it (the address
    // stays for its other readers), each pointer's step, the terminator.
    b.begin(h);
    for i in hb.start..last {
        if i == test {
            continue;
        }
        let s = b.insts[i as usize];
        let g = of[(i - hb.start) as usize];
        let mut t = if g != NONE && used[g as usize] != NONE {
            let off = (s.c as i32) as i64 - ps[g as usize].bias;
            Inst {
                op: O_PTRADD,
                ty: T_PTR,
                aux: 0,
                a: VPARAM | p0 + used[g as usize],
                b: VNONE,
                c: (off as i32) as u32,
            }
        } else {
            piv_mapped(b, s, map, ni, npar, &mut es)
        };
        if (s.op == O_LOAD || s.op == O_STORE) && piv_inst(hb, s.a) {
            let ga = of[(s.a - hb.start) as usize];
            if ga != NONE && used[ga as usize] != NONE {
                let off = (b.insts[s.a as usize].c as i32) as i64 - ps[ga as usize].bias + (s.c as i32) as i64;
                if off >= -0x80000000 && off <= 0x7FFFFFFF {
                    t.a = VPARAM | p0 + used[ga as usize];
                    t.c = (off as i32) as u32;
                }
            }
        }
        map[i as usize] = piv_put(b, t, i);
    }
    let mut steps = Vector::<Value>::new();
    for x in 0..ps.len() {
        if used[x] != NONE {
            let step = (ps[x].k * ps[x].scale as i64) as i32;
            steps.push(
                piv_put(
                    b,
                    Inst { op: O_PTRADD, ty: T_PTR, aux: 0, a: VPARAM | p0 + used[x], b: VNONE, c: step as u32 },
                    last,
                ),
            );
        }
    }
    args.truncate(0);
    for q in 0..b.edge_nargs(back) {
        args.push(piv_map(b.edge_arg(back, q), map, ni, npar));
    }
    args.extend_from_slice(&steps);
    let nback = b.edge(h, &args);
    if !single {
        // The first block ends as it did; the block that jumps back passes the stepped pointers.
        let tt = piv_mapped(b, th, map, ni, npar, &mut es);
        let _ = piv_put(b, tt, last);
        let uk = b.blocks[u as usize];
        let ui = (uk.start + uk.len - 1) as usize;
        if tu.op == O_JMP {
            b.insts.index_mut(ui).a = nback;
        } else if back == tu.b {
            b.insts.index_mut(ui).b = nback;
        } else {
            b.insts.index_mut(ui).c = nback;
        }
        piv_count(b, h, cnt, ni, npar, true, &mut es);
        piv_count(b, e, cnt, ni, npar, true, &mut es);
        piv_count(b, u, cnt, ni, npar, true, &mut es);
        piv_count(b, pre, cnt, ni, npar, true, &mut es);
        return true;
    }
    args.truncate(0);
    for q in 0..b.edge_nargs(out) {
        args.push(piv_map(b.edge_arg(out, q), map, ni, npar));
    }
    let nout = b.edge(b.edge_target(out), &args);
    let mut tt = th;
    tt.a = if test != VNONE {
        let ct = b.insts[test as usize];
        let sf = steps[used[first as usize] as usize];
        let (x, y) = if ct.a == b.edge_arg(back, tq) {
            (sf, end)
        } else {
            (end, sf)
        };
        piv_put(b, Inst { op: O_ICMP, ty: ct.ty, aux: ct.aux, a: x, b: y, c: VNONE }, test)
    } else {
        piv_map(th.a, map, ni, npar)
    };
    if back == th.b {
        tt.b = nback;
        tt.c = nout;
    } else {
        tt.b = nout;
        tt.c = nback;
    }
    let _ = piv_put(b, tt, last);
    piv_count(b, h, cnt, ni, npar, true, &mut es);
    piv_count(b, e, cnt, ni, npar, true, &mut es);
    piv_count(b, pre, cnt, ni, npar, true, &mut es);
    return true;
}

// At the end of the block begun last, with instruction `from`'s location: pointer `p`'s base plus index
// `x` times its scale plus its bias, the index folded into the offset when a constant the offset holds
// (the base itself for 0).
// Whether `piv_at(b, p, x, _)` lies in the slot `p.base` points into, where that gives a constant address
// of a slot (`x` a constant, `p.base` a slot's address plus constants): its offset from 0 to the slot's
// size. True for any other.
const fn piv_in_slot(b: &Body, p: Piv, x: Value) bool {
    if x == VNONE || (x & (VPARAM | VFLAG)) != 0 || b.insts[x as usize].op != O_ICONST {
        return true;
    }
    let k = raw_const(b, x) as i64;
    if k <= -0x80000000 || k >= 0x80000000 {
        return true;
    }
    let mut off = k * p.scale as i64 + p.bias;
    let mut v = p.base;
    // Each step reads one constant offset: at most one per instruction.
    for _ in 0..b.insts.len() {
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 || b.insts[v as usize].op != O_PTRADD || b.insts[v as usize].b != VNONE {
            break;
        }
        off += b.insts[v as usize].c as i32;
        v = b.insts[v as usize].a;
    }
    if v == VNONE || (v & VFLAG) != 0 {
        return true;
    }
    if (v & VPARAM) != 0 {
        let ep = entry_param(b, v);
        if ep == NONE {
            return true;
        }
        let mut sz: i64 = 0;
        if ep as usize < b.refs.len() {
            sz = b.refs[ep as usize] & REF_BYTES;
        }
        if sz == 0 && b.sig != NONE && ep < b.pool[b.sig as usize] {
            let pt = b.pool[(b.sig + 3 + ep) as usize];
            if (pt & AGG) != 0 {
                sz = b.pool[(pt & ~AGG) as usize];
            }
        }
        return sz == 0 || off >= 0 && off <= sz;
    }
    if b.insts[v as usize].op != O_SLOTADDR {
        return true;
    }
    return off >= 0 && off <= b.slots[b.insts[v as usize].a as usize].size as i64;
}

fn piv_at(b: &mut Body, p: Piv, x: Value, from: u32) Value {
    if x != VNONE && (x & (VPARAM | VFLAG)) == 0 && b.insts[x as usize].op == O_ICONST {
        let k = raw_const(b, x) as i64;
        if k > -0x80000000 && k < 0x80000000 {
            let off = k * p.scale as i64 + p.bias;
            if off == 0 {
                return p.base;
            }
            if off >= -0x80000000 && off <= 0x7FFFFFFF {
                return piv_put(
                    b,
                    Inst { op: O_PTRADD, ty: T_PTR, aux: 0, a: p.base, b: VNONE, c: (off as i32) as u32 },
                    from,
                );
            }
        }
    }
    return piv_put(b, Inst { op: O_PTRADD, ty: T_PTR, aux: p.scale, a: p.base, b: x, c: (p.bias as i32) as u32 }, from);
}

// Whether `v` is a parameter of block `hb`.
const fn piv_param(hb: Block, v: Value) bool {
    return v != VNONE && (v & VFLAG) == 0 && (v & VPARAM) != 0 && (v & ~VPARAM) >= hb.param_start && (v & ~VPARAM) < hb.param_start + hb.param_len as u32;
}

// Whether `v` is an instruction of block `hb`.
const fn piv_inst(hb: Block, v: Value) bool {
    return v != VNONE && (v & (VPARAM | VFLAG)) == 0 && v >= hb.start && v < hb.start + hb.len;
}

// Instruction `t` at the end of the block begun last, with instruction `from`'s location; its value.
fn piv_put(b: &mut Body, t: Inst, from: u32) Value {
    let v = b.push_at(t, from);
    let k = b.current();
    b.blocks.index_mut(k as usize).len += 1;
    return v;
}

/// The counted form of each loop that steps a pointer and no counter (`while p < end`, `while p != end`): a
/// header that tests a pointer parameter `p` against an end from before the loop and enters a body block
/// that it alone enters, which steps `p` by a constant `k` (an in-bounds `ptradd p + k`) and jumps back,
/// branches back and out (an early exit), or branches out and into a latch block that jumps back. The
/// header takes a counter `i` from 0 by 1 and tests it against the iterations `n`: `m` for an end
/// `p0 + m * k` (`p0` the entry value), else `ceil((end - p0) / k)` (for `!=`, `end - p0` when `k` is 1);
/// for `<`, 0 where `p0 <u end` fails. The body, and an exit block the body alone enters, read each pointer
/// that steps by a positive constant at `p0 + i * k`. A pointer that steps down (`while p > begin` or
/// `p != begin`, `ptradd p - k`) takes a counter from `n` down while `i >u 0` (`i != 0`), `n` the
/// iterations from `begin` up to `p0` alike, each pointer stepping down at `r0 - (n - i) * k` (for the tested
/// one of a start `begin + m * k`, `begin + i * k`). The loop is then the counted shape the vectorizer
/// and the other loop transforms read; `pointer_ivs` steps the pointers of a loop that stays scalar again.
/// Whether it changed a loop; the caller's rebuild drops the pointers no instruction reads any more. `pa`,
/// `ps`: the body's predecessor lists (`Opt`'s `pred_at`, `preds`); `map` is scratch.
pub(package) fn pointer_counts(b: &mut Body, ptr: u32, pa: []u32, ps: []u32, map: &mut Vector<Value>) bool {
    let mut any = false;
    for h in 1..b.blocks.len() as u32 {
        if pc_in(pa, h) == 2 && pc_loop(b, h, ptr, pa, ps, map) {
            any = true;
        }
    }
    return any;
}

// The edges into block `k` of the predecessor lists `pa`, `ps` (`Opt`'s, of the body before
// `pointer_counts` changed it; 0 for a block made since), and its first and last predecessors.
const fn pc_in(pa: []u32, k: u32) u32 {
    return if k as usize + 1 < pa.len() {
        pa[k as usize + 1] - pa[k as usize]
    } else {
        0
    };
}

const fn pc_first(pa: []u32, ps: []u32, k: u32) u32 {
    return ps[pa[k as usize] as usize];
}

const fn pc_last(pa: []u32, ps: []u32, k: u32) u32 {
    return ps[pa[k as usize + 1] as usize - 1];
}

// The body and the latch of loop header `h` through its successor `s` (`pointer_counts`), `(NONE, NONE)`
// for none: `s` when it is a predecessor of `h` that only `h` enters; else `s`, only `h` entering it,
// and the block it branches to that only it enters and that jumps to `h` alone.
const fn pc_body(b: &Body, h: u32, s: u32, pa: []u32, ps: []u32) (u32, u32) {
    if s == h || pc_in(pa, s) != 1 {
        return (NONE, NONE);
    }
    if pc_first(pa, ps, h) == s || pc_last(pa, ps, h) == s {
        return (s, s);
    }
    let ts = term(b, s);
    if ts.op != O_BR {
        return (NONE, NONE);
    }
    for side in 0..2u32 {
        let t = b.edge_target(ast::pick(side == 0, ts.b, ts.c));
        let o = b.edge_target(ast::pick(side == 0, ts.c, ts.b));
        let tt = term(b, t);
        let back = pc_first(pa, ps, h) == t || pc_last(pa, ps, h) == t;
        if t != h && t != s && o != h && o != s && o != t && pc_in(pa, t) == 1 && back && tt.op == O_JMP && b.edge_target(
            tt.a,
        ) == h {
            return (s, t);
        }
    }
    return (NONE, NONE);
}

// `pointer_counts` of header `h` (`pa`, `ps`: the predecessor lists): whether it changed its loop.
fn pc_loop(b: &mut Body, h: u32, ptr: u32, pa: []u32, ps: []u32, map: &mut Vector<Value>) bool {
    let hb = b.blocks[h as usize];
    let th = term(b, h);
    if hb.len != 2 || th.op != O_BR || th.a != hb.start || b.insts[th.a as usize].op != O_ICMP {
        return false;
    }
    let (sb, sc) = (b.edge_target(th.b), b.edge_target(th.c));
    if sb == sc {
        return false;
    }
    let (u0, l0) = pc_body(b, h, sb, pa, ps);
    let (u, lat) = if u0 != NONE {
        (u0, l0)
    } else {
        pc_body(b, h, sc, pa, ps)
    };
    if u == NONE {
        return false;
    }
    // The header's exit enters none of the loop's blocks; the entry block is its other predecessor.
    let x = ast::pick(u == sb, sc, sb);
    let e = ast::pick(pc_first(pa, ps, h) == lat, pc_last(pa, ps, h), pc_first(pa, ps, h));
    if x == h || x == lat || e == lat || e == h || e == u {
        return false;
    }
    let ub = b.blocks[u as usize];
    let lb = b.blocks[lat as usize];
    let tu = term(b, u);
    let back = if lat == u {
        pc_edge(b, tu, h, u)
    } else {
        term(b, lat).a
    };
    let te = term(b, e);
    let ee = pc_edge(b, te, h, h);
    if back == NONE || ee == NONE {
        return false;
    }
    // The test with the pointer parameter on the left, on the side into the body: `p <u end` or
    // `p != end` for a pointer stepping up, `p >u begin` or `p != begin` for one stepping down.
    let ct = b.insts[th.a as usize];
    let p = if pc_ptr(b, hb, ub, lb, back, ct.a) {
        ct.a
    } else if pc_ptr(b, hb, ub, lb, back, ct.b) {
        ct.b
    } else {
        VNONE
    };
    if p == VNONE {
        return false;
    }
    let mut rel = ast::pick(p == ct.a, ct.aux, mirror(ct.aux));
    if sb != u {
        rel = opposite(rel);
    }
    let q = (p & ~VPARAM) - hb.param_start;
    let ks = pc_step(b, ub, lb, p, b.edge_arg(back, q));
    let down = ks < 0;
    let k = ast::pick(down, 0i64 - ks, ks);
    let ne = rel == C_NE;
    if !ne && rel != ast::pick(down, C_UGT, C_ULT) {
        return false;
    }
    let end = ast::pick(p == ct.a, ct.b, ct.a);
    let inside = piv_param(hb, end) || piv_param(ub, end) || piv_param(lb, end) || piv_inst(hb, end) || piv_inst(
        ub,
        end,
    ) || piv_inst(lb, end);
    if end == VNONE || (end & VFLAG) != 0 || inside {
        return false;
    }
    let p0 = b.edge_arg(ee, q);
    let cty = ast::pick(ptr == 8, T_I64, T_I32);
    // The higher and the lower address the pointer runs between; a higher one `lo + m * k`: `m` iterations.
    let (hi, lo) = if down {
        (p0, end)
    } else {
        (end, p0)
    };
    let et = if (hi & (VPARAM | VFLAG)) == 0 {
        b.insts[hi as usize]
    } else {
        th
    };
    let direct = et.op == O_PTRADD && et.a == lo && et.b != VNONE && (et.aux & PTR_SCALE) as i64 == k && et.c == 0 && (et.aux & PTR_INBOUNDS) != 0 && b.type_of(
        et.b,
    ) == cty;
    if !direct && ne && k != 1 {
        return false;
    }
    let ni = b.insts.len();
    let npar = b.params.len();
    // The new preheader: the iterations, then the loop with the entry edge's arguments and the counter's 0.
    let none: []u8 = [];
    let pre = b.add_block(none);
    push_count(b, e);
    b.begin(pre);
    let zero = piv_put(b, iconst(cty, 0), th.a);
    let cnt = if direct {
        et.b
    } else {
        // The bytes from `p0` to the end: of an end in bounds of `p0`, its index times its scale plus its
        // offset.
        let near = et.op == O_PTRADD && et.a == lo && (et.aux & PTR_INBOUNDS) != 0 && (et.b == VNONE || b.type_of(et.b) == cty);
        let d = if near {
            let off = piv_put(b, iconst(cty, ((et.c as i32) as i64) as u64), th.a);
            if et.b == VNONE {
                off
            } else {
                let sv = piv_put(b, iconst(cty, et.aux & PTR_SCALE), th.a);
                let m = piv_put(b, Inst { op: O_MUL, ty: cty, aux: 0, a: et.b, b: sv, c: 0 }, th.a);
                piv_put(b, Inst { op: O_ADD, ty: cty, aux: 0, a: m, b: off, c: 0 }, th.a)
            }
        } else {
            let pe = piv_put(b, Inst { op: O_PTRTOINT, ty: cty, aux: 0, a: hi, b: VNONE, c: VNONE }, th.a);
            let ps = piv_put(b, Inst { op: O_PTRTOINT, ty: cty, aux: 0, a: lo, b: VNONE, c: VNONE }, th.a);
            piv_put(b, Inst { op: O_SUB, ty: cty, aux: 0, a: pe, b: ps, c: 0 }, th.a)
        };
        if k == 1 {
            d
        } else {
            // The quotient by `k`, plus 1 for a remainder: no sum that may wrap.
            let kv = piv_put(b, iconst(cty, k as u64), th.a);
            let qu = piv_put(b, Inst { op: O_UDIV, ty: cty, aux: 0, a: d, b: kv, c: 0 }, th.a);
            let re = piv_put(b, Inst { op: O_UREM, ty: cty, aux: 0, a: d, b: kv, c: 0 }, th.a);
            let nz = piv_put(b, Inst { op: O_ICMP, ty: T_I8, aux: C_NE, a: re, b: zero, c: 0 }, th.a);
            let up = piv_put(b, Inst { op: O_ZEXT, ty: cty, aux: 0, a: nz, b: VNONE, c: VNONE }, th.a);
            piv_put(b, Inst { op: O_ADD, ty: cty, aux: 0, a: qu, b: up, c: 0 }, th.a)
        }
    };
    // An end `p0 + m * k` in bounds is `m * k` bytes past `p0`, a signed offset: `p <u end` is `i <s m`.
    // Counting down, `i` from `n` while `i >u 0`.
    let n = if ne || direct && !down {
        cnt
    } else {
        let ent = piv_put(b, Inst { op: O_ICMP, ty: T_I8, aux: C_ULT, a: lo, b: hi, c: 0 }, th.a);
        piv_put(b, Inst { op: O_SELECT, ty: cty, aux: 0, a: ent, b: cnt, c: zero }, th.a)
    };
    let one = piv_put(b, iconst(cty, 1), th.a);
    // Counting down, each pointer stepping down by `kr` from `r0` is at `r0 - (n - i) * kr`: its base
    // `r0 - n * kr` (the bound itself for the tested pointer of a higher address `lo + m * k`).
    let mut bases = Vector::<Value>::new();
    for y in 0..hb.param_len as u32 {
        let r = VPARAM | hb.param_start + y;
        let kr = if down && b.params[(hb.param_start + y) as usize] == T_PTR {
            pc_step(b, ub, lb, r, b.edge_arg(back, y))
        } else {
            0i64
        };
        let v = if kr >= 0 {
            VNONE
        } else if direct && y == q {
            lo
        } else {
            let kv = piv_put(b, iconst(cty, (0i64 - kr) as u64), th.a);
            let nk = piv_put(b, Inst { op: O_MUL, ty: cty, aux: 0, a: n, b: kv, c: 0 }, th.a);
            let neg = piv_put(b, Inst { op: O_SUB, ty: cty, aux: 0, a: zero, b: nk, c: 0 }, th.a);
            piv_put(b, Inst { op: O_PTRADD, ty: T_PTR, aux: 1, a: b.edge_arg(ee, y), b: neg, c: 0 }, th.a)
        };
        bases.push(v);
    }
    let mut args = Vector::<Value>::new();
    for y in 0..b.edge_nargs(ee) {
        args.push(b.edge_arg(ee, y));
    }
    args.push(ast::pick(down, n, zero));
    let to_h = b.edge(h, &args);
    let _ = piv_put(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: to_h, b: 0, c: 0 }, th.a);
    piv_retarget_entry(b, e, te, ee, pre);
    // The header's parameters: its own, then the counter. Per old instruction and parameter, its new value
    // (NONE: the same).
    let start = b.params.len() as u32;
    for y in 0..hb.param_len as u32 {
        let pt = b.params[(hb.param_start + y) as usize];
        b.params.push(pt);
    }
    b.params.push(cty);
    fill(map, ni + npar, NONE);
    for y in 0..hb.param_len as u32 {
        map[ni + (hb.param_start + y) as usize] = VPARAM | start + y;
    }
    let ci = VPARAM | start + hb.param_len as u32;
    b.blocks.index_mut(h as usize).param_start = start;
    b.blocks.index_mut(h as usize).param_len = hb.param_len + 1;
    // The header tests the counter, in place: signed against an end in bounds; counting down, against 0.
    let mut nt = ct;
    if direct && !ne && !down {
        nt.aux = ct.aux - C_ULT + C_SLT;
    }
    let bound = ast::pick(down, zero, n);
    if p == ct.a {
        nt.a = ci;
        nt.b = bound;
    } else {
        nt.a = bound;
        nt.b = ci;
    }
    b.insts[th.a as usize] = nt;
    let mut es = Vector::<u32>::new();
    let hbr = piv_mapped(b, th, map, ni, npar, &mut es);
    b.insts[(hb.start + 1) as usize] = hbr;
    // The body again: each pointer that steps by a positive constant at its address from the counter, its
    // instructions; then the latch's, the counter's step and the jump back.
    b.begin(u);
    let mut addrs = Vector::<Value>::new();
    for y in 0..hb.param_len as u32 {
        let r = VPARAM | hb.param_start + y;
        let kr = if b.params[(hb.param_start + y) as usize] == T_PTR {
            pc_step(b, ub, lb, r, b.edge_arg(back, y))
        } else {
            0i64
        };
        let a = if kr > 0 && !down {
            piv_put(
                b,
                Inst { op: O_PTRADD, ty: T_PTR, aux: kr as u16 | PTR_INBOUNDS, a: b.edge_arg(ee, y), b: ci, c: 0 },
                ub.start,
            )
        } else if kr < 0 && down {
            // In bounds from the bound itself; another base may lie before its object.
            let ib = ast::pick(bases[y as usize] == lo && y == q, PTR_INBOUNDS, 0u16);
            piv_put(
                b,
                Inst { op: O_PTRADD, ty: T_PTR, aux: (0i64 - kr) as u16 | ib, a: bases[y as usize], b: ci, c: 0 },
                ub.start,
            )
        } else {
            VPARAM | start + y
        };
        addrs.push(a);
        map[ni + (hb.param_start + y) as usize] = a;
    }
    for i in ub.start..ub.start + ub.len - 1 {
        let t = piv_mapped(b, b.insts[i as usize], map, ni, npar, &mut es);
        map[i as usize] = piv_put(b, t, i);
    }
    let lu = lb.start + lb.len - 1;
    if lat != u {
        let t = piv_mapped(b, tu, map, ni, npar, &mut es);
        let _ = piv_put(b, t, ub.start + ub.len - 1);
        b.begin(lat);
        for i in lb.start..lu {
            let t = piv_mapped(b, b.insts[i as usize], map, ni, npar, &mut es);
            map[i as usize] = piv_put(b, t, i);
        }
    }
    let inc = piv_put(b, Inst { op: ast::pick(down, O_SUB, O_ADD), ty: cty, aux: 0, a: ci, b: one, c: 0 }, lu);
    args.truncate(0);
    for y in 0..b.edge_nargs(back) {
        args.push(piv_map(b.edge_arg(back, y), map, ni, npar));
    }
    args.push(inc);
    let nback = b.edge(h, &args);
    let mut tt = tu;
    if lat != u || tu.op == O_JMP {
        tt = Inst { op: O_JMP, ty: T_NONE, aux: 0, a: nback, b: 0, c: 0 };
    } else {
        let out = ast::pick(back == tu.b, tu.c, tu.b);
        args.truncate(0);
        for y in 0..b.edge_nargs(out) {
            args.push(piv_map(b.edge_arg(out, y), map, ni, npar));
        }
        let nout = b.edge(b.edge_target(out), &args);
        tt.a = piv_map(tu.a, map, ni, npar);
        tt.b = ast::pick(back == tu.b, nback, nout);
        tt.c = ast::pick(back == tu.b, nout, nback);
    }
    let _ = piv_put(b, tt, lu);
    // The other blocks read the body's new values; an exit block only the body enters, the pointers'
    // addresses; the others, the header's new parameters.
    for k in 0..b.blocks.len() as u32 {
        if k == h || k == u || k == lat || k == pre {
            continue;
        }
        let quit = pc_in(pa, k) == 1 && pc_first(pa, ps, k) == u;
        for y in 0..hb.param_len as u32 {
            map[ni + (hb.param_start + y) as usize] = ast::pick(quit, addrs[y as usize], VPARAM | start + y);
        }
        let bk = b.blocks[k as usize];
        for i in bk.start..bk.start + bk.len {
            let t = piv_mapped(b, b.insts[i as usize], map, ni, npar, &mut es);
            b.insts[i as usize] = t;
        }
    }
    return true;
}

// The edge of terminator `t` (a jump or a branch) into block `h`; NONE when none, or when the other edge of a
// branch enters `h` or `u` too.
const fn pc_edge(b: &Body, t: Inst, h: u32, u: u32) u32 {
    if t.op == O_JMP {
        return ast::pick(b.edge_target(t.a) == h, t.a, NONE);
    }
    if t.op != O_BR {
        return NONE;
    }
    let (x, y) = (b.edge_target(t.b), b.edge_target(t.c));
    return if x == h && y != h && y != u {
        t.b
    } else if y == h && x != h && x != u {
        t.c
    } else {
        NONE
    };
}

// Whether `v` is a pointer parameter of header `hb` (body `ub`, latch `lb`, back edge `back`) that steps by a
// constant (`pc_step`).
const fn pc_ptr(b: &Body, hb: Block, ub: Block, lb: Block, back: u32, v: Value) bool {
    return piv_param(hb, v) && b.params[(v & ~VPARAM) as usize] == T_PTR && pc_step(
        b,
        ub,
        lb,
        v,
        b.edge_arg(back, (v & ~VPARAM) - hb.param_start),
    ) != 0;
}

// The step of pointer parameter `r` when `v`, its value on the back edge, is an in-bounds `ptradd r + k` of
// block `ub` or `lb` with `k` not 0 and a scale's size at most; else 0.
const fn pc_step(b: &Body, ub: Block, lb: Block, r: Value, v: Value) i64 {
    if !piv_inst(ub, v) && !piv_inst(lb, v) {
        return 0;
    }
    let t = b.insts[v as usize];
    let k = (t.c as i32) as i64;
    return ast::pick(
        t.op == O_PTRADD && t.a == r && t.b == VNONE && (t.aux & PTR_INBOUNDS) != 0 && k != 0 && k >= -(PTR_SCALE as i64) && k <= PTR_SCALE as i64,
        k,
        0i64,
    );
}

// The step of counter parameter `q` of loop `h` (back edge `back`): the constant its next value in the
// loop adds, between -0xFFFF and 0xFFFF; 0 for none. The next value is an instruction of `h` in a loop
// of one block (`single`), of any block else.
fn counter_step(b: &Body, h: u32, back: u32, q: u32, single: bool) i64 {
    let hb = b.blocks[h as usize];
    let c = VPARAM | hb.param_start + q;
    let n = b.edge_arg(back, q);
    if b.params[(hb.param_start + q) as usize] != T_I64 || n == VNONE || (n & (VPARAM | VFLAG)) != 0 || single && !piv_inst(
        hb,
        n,
    ) {
        return 0;
    }
    let t = b.insts[n as usize];
    let kc = |v: Value| v != VNONE && (v & (VPARAM | VFLAG)) == 0 && b.insts[v as usize].op == O_ICONST;
    let k = if t.op == O_ADD && t.a == c && kc(t.b) {
        raw_const(b, t.b) as i64
    } else if t.op == O_ADD && t.b == c && kc(t.a) {
        raw_const(b, t.a) as i64
    } else if t.op == O_SUB && t.a == c && kc(t.b) {
        0i64.wrapping_sub(raw_const(b, t.b) as i64)
    } else {
        0i64
    };
    return ast::pick(k > -0x10000 && k < 0x10000, k, 0);
}

// How many times the instructions and edges of the body read `x`, `y` and `z`, values before the first
// change (`cnt`, `piv_count`).
const fn piv_uses(cnt: &Vector<u32>, ni: usize, npar: usize, x: Value, y: Value, z: Value) (u32, u32, u32) {
    return (piv_reads(cnt, ni, npar, x), piv_reads(cnt, ni, npar, y), piv_reads(cnt, ni, npar, z));
}

// `piv_uses` of one value: 0 for a flag or a value made since.
const fn piv_reads(cnt: &Vector<u32>, ni: usize, npar: usize, v: Value) u32 {
    if v == VNONE || (v & VFLAG) != 0 {
        return 0;
    }
    if (v & VPARAM) != 0 {
        let p = (v & ~VPARAM) as usize;
        return if p < npar {
            cnt[ni + p]
        } else {
            0u32
        };
    }
    return if v as usize < ni {
        cnt[v as usize]
    } else {
        0u32
    };
}

// Value `v` renumbered by `map` (`ni` instructions, `npar` parameters before `pointer_ivs`).
const fn piv_map(v: Value, map: &Vector<Value>, ni: usize, npar: usize) Value {
    if v == VNONE {
        return v;
    }
    if (v & VPARAM) != 0 {
        let p = (v & ~VPARAM) as usize;
        return if p < npar && map[ni + p] != NONE {
            map[ni + p]
        } else {
            v
        };
    }
    let x = (v & ~VFLAG) as usize;
    return if x < ni && map[x] != NONE {
        map[x] | v & VFLAG
    } else {
        v
    };
}

// Instruction `t` with its operands, lists and edges' arguments renumbered by `map` (`piv_map`); the
// lists and edges in place (`es`: scratch).
pub(package) fn piv_mapped(b: &mut Body, t0: Inst, map: &Vector<Value>, ni: usize, npar: usize, es: &mut Vector<u32>) Inst {
    let mut t = t0;
    let f = op_form(t.op);
    if lv::operand_a(f) {
        t.a = piv_map(t.a, map, ni, npar);
    }
    if lv::operand_b(f) {
        t.b = piv_map(t.b, map, ni, npar);
    }
    if lv::operand_c(f) {
        t.c = piv_map(t.c, map, ni, npar);
    }
    if f == F_CALL || f == F_CALLIND {
        for q in 0..t.aux as u32 {
            b.pool[(t.c + q) as usize] = piv_map(b.pool[(t.c + q) as usize], map, ni, npar);
        }
    } else if f == F_VOP || f == F_ASM {
        for q in 0..t.b {
            b.pool[(t.a + q) as usize] = piv_map(b.pool[(t.a + q) as usize], map, ni, npar);
        }
    } else if f == F_JMP || f == F_BR || f == F_SWITCH {
        b.succ_edges(t, es);
        for x in 0..es.len() {
            let e = es[x];
            for q in 0..b.edge_nargs(e) {
                b.pool[(e + 2 + q) as usize] = piv_map(b.edge_arg(e, q), map, ni, npar);
            }
        }
    }
    return t;
}

// The last instruction of block `k` that reads or writes memory or calls when it is a store, else NONE.
const fn last_store(b: &Body, k: u32) u32 {
    let bk = b.blocks[k as usize];
    let mut i = bk.start + bk.len - 1;
    while i > bk.start {
        i -= 1;
        let t = b.insts[i as usize];
        if t.op == O_STORE {
            return i;
        }
        if !cf_pure(b, t) {
            return NONE;
        }
    }
    return NONE;
}

// Whether the operands of `t` are `x` and `y`, in either order (`t.a`, `t.b`; a select's `t.b`, `t.c`).
const fn of_pair(t: Inst, x: Value, y: Value) bool {
    let (p, q) = if t.op == O_SELECT {
        (t.b, t.c)
    } else {
        (t.a, t.b)
    };
    return p == x && q == y || p == y && q == x;
}

// The place of bit operation `op`'s lane sizes in `LoopOpt.vbits`: `clz`, `popcnt`, `bswap`.
const fn bit_shift(op: u8) u32 {
    return ast::pick(op == O_CLZ, 0u32, ast::pick(op == O_POPCNT, 8u32, 16u32));
}

// The lane operation (`core::SIMD_*`) of bit operation `op`.
const fn bit_code(op: u8) u8 {
    return ast::pick(op == O_CLZ, core::SIMD_CLZ, ast::pick(op == O_POPCNT, core::SIMD_POPCNT, core::SIMD_BSWAP));
}

/// The `O_VOP` code of lane operation `f` (`lane_fn`): a min or max as C's (VOP_NUM).
const fn lane_code(f: u8) u16 {
    return (core::OP_SIMD + f as u32) as u16 | ast::pick(f == core::SIMD_MIN || f == core::SIMD_MAX, VOP_NUM, 0u16);
}

/// `lane_fn` of `round`, which rounds halfway away from zero: no lane operation, but the truncation of
/// `x + copysign(0.5 - ulp, x)` (`LoopOpt::vround_away`), exact for every `x`.
pub(package) const ROUND_AWAY: u8 = 0xFF;

/// The vector operation (`core::SIMD_*`) a call of C float function `name` computes per lane, 0 for none:
/// `fabs`, `floor`, `ceil`, `trunc`, `round` (ROUND_AWAY), `fma`, `fmin` and `fmax` (which ignore a NaN
/// operand, as the lanes' SIMD_MIN and SIMD_MAX do), and their `f` forms, which set no `errno`
/// (`Package.vfloat`).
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

// The two vectors whose even (`odd` 0) or odd (1) lanes `v` of `b` is (`vunzip`): (VNONE, VNONE) for
// another value.
const fn unzipped(b: &Body, v: Value, odd: u16) (Value, Value) {
    if (v & (VPARAM | VFLAG)) != 0 || v == VNONE || b.insts[v as usize].op != O_VUNZIP || b.insts[v as usize].aux != odd {
        return (VNONE, VNONE);
    }
    return (b.insts[v as usize].a, b.insts[v as usize].b);
}

// Whether lane operation `o` of two vectors has no effect but its lanes': an integer or float sum,
// difference or product, a bitwise `and`, `or` or `xor`.
const fn lane_wise(o: u8) bool {
    return o >= O_ADD && o <= O_MUL || o >= O_AND && o <= O_XOR || o >= O_FADD && o <= O_FMUL;
}

// Whether `x` and `y` of `b` are one value or two loads of one type, address, offset and flags.
const fn same_access(b: &Body, x: Value, y: Value) bool {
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

// The elements an unbounded scan tests one at a time before its aligned vectors, in copies of its loop
// (`aligned_scan`): those of a short string cost no vector test.
const SCAN_FIRST: u32 = 4;

// An unbounded scan's facts (`aligned_scan`): its header `h`, the address `ptradd` (`pa`, NONE for a
// pointer counter) and load `ld` of an element, the base `ba`, the elements' bytes `e` and offset `off`,
// whether the header stays on its test's true side (`stay_b`), the vector and mask types, the aligned
// loads' flags (`aux`), the test the header branches on, the pointers' bytes, the block its vectors
// leave to (`to`: the loop's exit or its preheader) with the counter `nargs` times.
struct ScanLane {
    h: u32,
    pa: u32,
    ld: u32,
    ba: Value,
    e: u32,
    off: i64,
    stay_b: bool,
    vt: u8,
    mt: u8,
    aux: u16,
    test: Value,
    ptr: u32,
    to: u32,
    nargs: u32,
}

// The instruction that ends block `k` of `b`.
const fn tp_at(b: &Body, k: u32) u32 {
    let bk = b.blocks[k as usize];
    return bk.start + bk.len - 1;
}

// Keep `b.counts` aligned after appending one block whose execution count follows block `src`.
fn push_count(b: &mut Body, src: u32) {
    if b.counts.len() + 1 == b.blocks.len() {
        let c = if src as usize < b.counts.len() {
            b.counts[src as usize]
        } else {
            0u64
        };
        b.counts.push(c);
    }
}

// ---- Formal legality proofs ----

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

// Wrap-free bound limit for ascending loops (`cf_test`): when `bound <= hi - c + 1 - ns1`, any counter
// value `x` in `[lo, hi]` passing the test steps by `+c` without wrapping past `hi`.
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

// Wrap-free bound limit for descending loops (`cf_test`): when `bound >= lo + c - 1 + ns1`, any counter
// value `x` in `[lo, hi]` passing the test steps by `-c` without wrapping below `lo`.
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

// Exact trip-count formula for ascending loops with unit or constant stride `c` (`cf_count`, `vectorize`,
// `unroll_guard`): every iteration `0 <= j < trips` passes the test, and `j == trips` exits.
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

// Exact trip-count formula for descending loops with unit or constant stride `c` (`cf_count`).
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

// Unit-stride `!=` exit tests (`cf_count`, `counted_by`): ascending `bound - x0` and descending `x0 - bound`
// hit `bound` on iteration `t` and no earlier iteration `j < t`.
lemma trip_count_ne_unit(x0: u64, bound: u64, j: u64)
    ensures x0.wrapping_add(bound.wrapping_sub(x0)) == bound
    ensures j < bound.wrapping_sub(x0) ==> x0.wrapping_add(j) != bound
    ensures x0.wrapping_sub(x0.wrapping_sub(bound)) == bound
    ensures j < x0.wrapping_sub(bound) ==> x0.wrapping_sub(j) != bound
{}

// Signed countdown `i >s 0` stepping by -1 (`counted_by` / `vectorize`): runs `max(i0, 0)` iterations with
// strictly positive counter values `1 <= i0 - j <= i0` and exits at `<= 0`.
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

// Non-negative signed counter start from `top_of` bound (`vplan_with`): when the masked bits are at most
// `type_max(w, true)`, the sign bit is clear so `sign_extend(x, w) >= 0`.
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

// Bit-count loop termination steps (`bit_count`): both `x & (x - 1)` and `x >> 1` strictly decrease nonzero `x`.
lemma bit_count_steps_decrease(x: u64)
    requires x != 0
    ensures (x & x - 1) < x
    ensures x >> 1 < x
{}

// Alias-disjointness of two memory streams `[b1, b1 + n * s1)` and `[b2, b2 + n * s2)` (`vchecks`, `vrange`,
// `apart_guard`): when the intervals are disjoint, no byte accessed in any iteration of stream 1 equals any
// byte accessed in any iteration of stream 2.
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

// Exact byte range for reversed accesses `VK_RADDR` (`base + (k - i) * scale + off` for `i in [i0, vn)`)
// used by `vrange` and `vchecks` runtime alias-check versioning.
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

// Exact byte range for modulo accesses `VK_MADDR` (`base + (i % k) * scale + off`) used by `vrange`.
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

// Modulo-stride non-overlap (`distance_ok`): if `d = q * step + r` with `sz_s <= r <= step - sz_o`, then
// store `[base + i * step, base + i * step + sz_s)` and access `[base + j * step + d, base + j * step + d + sz_o)`
// never share a byte for any iterations `i, j`.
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

// Backward-carried dependence distance (`distance_ok`): when `-d >= w * step`, a load at lane `i` of vector
// chunk `[v, v + w)` reads strictly before the chunk's first stored address `base + v * step`.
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

// Forward-carried anti-dependence (`distance_ok`): when `d > 0`, no store at iteration `j <= i` can write
// the address `base + i * step + d` read by a load running before the store.
lemma forward_dep_no_conflict(base: int, step: int, d: int, i: int, j: int)
    requires step > 0 && d > 0 && j <= i
    ensures base + j * step < base + i * step + d
{
    arith::mul_le(j, i, step);
}

// Modulo address vector alignment (`vmodk`): when `w` divides both `k` and `i0`, a vector of `w` consecutive
// iterations starting at `i0 + v * w` never wraps modulo `k`.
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

// Vector-width / unroll remainder split (`vectorize`, `unroll_guard`): `trips == (trips / w) * w + trips % w`
// with remainder strictly below `w`, and power-of-two masking equals `(trips / w) * w`.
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

// Zero-overflow guarantee for vector loop counter stepping (`vectorize`, `unroll_guard`): every vector
// iteration `0 <= v < main / w` starts strictly below `n` and advances by `w * c` within `i0 + main * c`.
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

// Exactness of `mul_split` (`vclass` / `mul_by_halves`): multiplying by `2^p`, `2^p + 2^q`, or `2^p - 2^q`
// matches shifts plus at most one add or subtract, and `mul_split`'s bit-count decomposition recovers `k`.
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

// Newton's 2-adic lifting step for `inverse_of` (used by `cf_value` exact binomial division): if `x * y - 1`
// is a multiple of `m`, then `x * (y * (2 - x * y)) - 1` is a multiple of `m * m` (quadratic convergence:
// 5 iterations lift mod 2^2 to mod 2^64).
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

// Exact associativity, commutativity, identity and idempotence of 64-bit integer reductions (`vplan_with`,
// `reduction`, `identity`).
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

// Equivalence of subtraction reductions and conditional subtraction reductions (`vplan_with`, `cond_red`, `red_op`):
// accumulating `-x` per lane and adding the horizontal sum to `r0` equals repeated scalar subtraction.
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

// IEEE-754 float reduction identities (`identity`: -0.0 for fadd, 1.0 for fmul) and strict non-associativity
// witnesses justifying the `FM_ASSOC` gate in `vplan_with`, `cond_red`, and `reduction`.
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

// Vector lane-mask boolean homomorphism (`VK_MASK` in `vclass`, `vbody`, `flag_bytes`): mapping `false -> 0`
// and `true -> ~0` preserves `AND`, `OR`, `XOR`, `NOT` (bitwise `~`), and negation recovers `0`/`1`.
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

// Hierarchical DAG predication (`linearize_dag`): branch edge masks partition their block mask
// disjointly, and a 3-way if / else-if / else cascade partitions `true` into pairwise-disjoint masks.
lemma dag_mask_partition(m: bool, c: bool, c1: bool, c2: bool)
    ensures !(m && c && (m && !c))
    ensures (m && c || m && !c) == m
    ensures !(c1 && (!c1 && c2))
    ensures !(c1 && (!c1 && !c2))
    ensures !(!c1 && c2 && (!c1 && !c2))
    ensures c1 || !c1 && c2 || !c1 && !c2
{}

// DAG phi `O_SELECT` chain (`linearize_dag` + `dag_phi_select`): on any pairwise-disjoint 3-way
// partition `(m0, m1, m2)` covering `true`, the nested select yields the unique active arm, and
// short-circuit boolean selects fold losslessly into `&&`/`||`/`!`.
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

// Safe speculative load from a fixed-size stack slot (`side_counted`, `counted_at`, `counted_down`):
// when `off + n * eb <= slot_sz`, every iteration `0 <= i < n` reads strictly inside `[0, slot_sz)`.
lemma spec_load_slot_safe(off: int, n: int, eb: int, slot_sz: int, i: int)
    requires off >= 0 && n > 0 && eb > 0
    requires off + n * eb <= slot_sz
    requires 0 <= i && i < n
    ensures off + i * eb >= 0
    ensures off + i * eb + eb <= slot_sz
{
    arith::mul_le(i + 1, n, eb);
}

// Safe speculative load covered by an unconditional access at the same base address (`every_iteration`):
// every byte in `[t_off, t_off + t_sz)` lies in `[s_off, s_off + s_sz)`.
lemma spec_load_uncond_cover_safe(s_off: int, s_sz: int, t_off: int, t_sz: int, b: int)
    requires s_sz > 0 && t_sz > 0
    requires s_off <= t_off && t_off + t_sz <= s_off + s_sz
    requires t_off <= b && b < t_off + t_sz
    ensures s_off <= b && b < s_off + s_sz
{}

// Check-first multi-exit vectorization (`linearize_dag` + `vexit_test`): combining exit conditions
// `e0 || e1` across a 4-lane vector chunk guarantees no lane exits when the combined OR is false, and
// guarantees a unique first exiting lane when the combined OR is true.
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

// `arg_pair` / `arg_exit` tie-breaking: both first-wins (`<`) and last-wins (`<=`) lexicographic merges
// are associative on distinct indices, and for last-wins with `init_k <= i0 <= xk`, an updated lane
// with `xk > init_k` always beats an untouched lane holding `(init_v, init_k)`.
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

// Last-match carried select (`last_match`, `VK_LM`): unsigned max-position merge is associative with
// identity `(r0, 0)`, and for any unsigned loop iteration `i < n <= u64::MAX`, `i + 1 >= 1` never wraps.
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

// Dead-flag `O_ADDO` / `O_SUBO` lowering (`vclass`, `vbody`): when the overflow flag is unread,
// `addo`/`subo` produces the exact wrapping sum/difference as `O_ADD`/`O_SUB`.
lemma addo_subo_dead_flag_equiv(a32: u32, b32: u32, a64: u64, b64: u64)
    ensures a32.wrapping_add(b32) == ((a32 as int + b32 as int) % 4294967296) as u32
    ensures a32.wrapping_sub(b32) == ((a32 as int - b32 as int + 4294967296) % 4294967296) as u32
    ensures a64.wrapping_add(b64) == a64.wrapping_add(b64)
    ensures a64.wrapping_sub(b64) == a64.wrapping_sub(b64)
{}

// Non-power-of-2 constant counter step (`vqk` in `1..=16` in `vectorize` & `ind_at`): using
// `cnt = (n - 1 - i0) / k` guarantees `i0 + cnt * k < n` (never wraps for any `n`), and
// `(i0 + m * k - i0) / k == m` recovers the exact iteration count.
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

// General `int_mask` extraction (`SIMD_CMP_LT | VOP_SIGNED` against zero vector): on any `VK_MASK`
// lane holding `0` (false) or `-1` (true), signed `< 0` is identical to `!= 0`.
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

// Constant trip-count copy clamping (`const_cap`): when `trips >= vlanes` and `1 <= c <= trips / vlanes`,
// the clamped vector step `c * vlanes` never exceeds `trips`, so the vector loop executes at least once.
lemma const_cap_executes_at_least_once(trips: int, vlanes: int, c: int)
    requires vlanes >= 1 && trips >= vlanes
    requires 1 <= c && c <= trips / vlanes
    ensures vlanes <= c * vlanes && c * vlanes <= trips
{
    arith::div_mod(trips, vlanes);
    arith::mul_le(1, c, vlanes);
    arith::mul_le(c, trips / vlanes, vlanes);
}

// Proved divisibility (`assumed_divisible`, `exact_div`): when `step | n`, the vector loop leaves a zero
// remainder (`n - (n / step) * step == 0`), and for power-of-2 steps masking by `~mask` is the identity.
lemma divisible_zero_tail(n: int, step: int, n_u: u64, mask: u64)
    requires n >= 0 && step >= 1 && n % step == 0
    requires mask > 0 && mask < u64::MAX && (mask & mask + 1) == 0 && (n_u & mask) == 0
    ensures n == 0 || n >= step
    ensures n - n / step * step == 0
    ensures (n_u & ~mask) == n_u
{
    arith::div_mod(n, step);
}

// Proved trip-count lower bounds (`assumed_trip_bounds`): `i0 < n` guarantees a positive trip count (no
// zero-trip guard), and `n - i0 >= step` guarantees at least one full vector iteration (no `n < vlanes` guard).
lemma trip_bounds_skip_guards(i0: int, n: int, step: int)
    requires i0 < n && step >= 1 && n - i0 >= step
    ensures n - i0 >= 1
    ensures (n - i0) / step >= 1 && (n - i0) / step * step >= step
{
    arith::div_mod(n - i0, step);
    arith::mul_le(1, (n - i0) / step, step);
}

// Proved wrap-free induction step (`ARITH_NUW` / `ARITH_NSW`): a non-wrapping step `step >= 1` strictly
// advances the counter and stays bounded by `hi`, ensuring finite termination without a wrap guard.
lemma nuw_nsw_iv_no_wrap(i: int, step: int, n: int, hi: int)
    requires step >= 1 && i < n && n <= hi && i + step <= hi
    ensures i < i + step && i + step <= hi && n - (i + step) < n - i
{}
