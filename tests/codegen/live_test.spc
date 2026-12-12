// Register allocation facts over parsed LIR, including folded operand uses and the register plan.
import lir::ir as *;
import lir::parse as lparse;
import codegen::live as lv;
import target::a64 as a64;
import target::a64mir as a64mir;

// `Live::assign` over `b` with the callee-saved registers `xc`, the caller-saved ones `xs` and the ones
// that pass arguments too `xw`; no parameter arrives in a register.
fn plan(live: &mut lv::Live, b: &Body, want: &Vector<u8>, xc: u64, xs: u64, xw: u64) {
    plan_paired(live, b, want, xc, xs, xw, 0);
}

// `plan` where each register of `pair` is saved together with the next one.
fn plan_paired(live: &mut lv::Live, b: &Body, want: &Vector<u8>, xc: u64, xs: u64, xw: u64, pair: u64) {
    let mut arr = Vector::<u64>::new();
    arr.resize_default(b.blocks[0].param_len as usize + 1);
    let n = (xc | xs | xw).count_ones() as u32;
    live.assign(
        b,
        want,
        lv::Caps { xc: xc.count_ones() as u32, xs: xs.count_ones() as u32, xj: n.max(1), vc: 0, vs: 0, vj: 0, vu: 0 },
        lv::Sets { xc: xc, xs: xs, xw: xw, vc: 0, vs: 0, xa: 0, vu: 0, first: 0, pair: pair },
        &arr,
        0,
    );
}

// The register the plan gives value index `x` in block `k`; `REG_NONE` when it holds none there.
const fn reg_in(live: &lv::Live, x: usize, k: usize) u8 {
    let s = live.seg_of(x as u32, live.pos[k]);
    return if s == NONE {
        lv::REG_NONE
    } else {
        live.seg_r[s as usize]
    };
}

// One register holds the values that are live at no common position: a loop counter's first value, the
// header parameter the entry passes it to, and the step the back edge passes (which reads the parameter
// last), so no edge moves anything. A value live with them has no register.
@test
fn a_counter_its_entry_value_and_its_step_share_one_register() {
    let mut err = String::new();
    let p = lparse::parse(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = add.i64 v0, v0
  jmp b1(v1)
b1(v3: i64):
  v4 = iconst.i64 1
  v5 = add.i64 v3, v4
  v6 = icmp.ult v5, v2
  br v6, b1(v5), b2
b2:
  v7 = add.i64 v5, v2
  ret v7
)",
        &mut err,
    ).unwrap();
    let b = &p.bodies[0];
    let mut live = lv::Live::new();
    live.run(b);
    let ni = b.insts.len();
    let mut want = Vector::<u8>::new();
    want.resize_default(live.end.len());
    // Instruction 0 is the first value, instruction 4 the step; the header's parameter is the second one.
    assert(b.insts[4].op == O_ADD && b.insts[1].op == O_ADD, "the step and the bound");
    want[0] = lv::WANT_SCRATCH;
    want[4] = lv::WANT_SCRATCH;
    want[ni + 1] = lv::WANT_SCRATCH;
    want[1] = lv::WANT_SCRATCH;
    plan(&mut live, b, &want, 0, 1 << 9, 0);
    assert_eq(reg_in(&live, 0, 0), 9);
    assert_eq(reg_in(&live, ni + 1, 1), 9);
    assert_eq(reg_in(&live, 4, 1), 9);
    assert_eq(reg_in(&live, 4, 2), 9);
    assert(!live.seg_val(1), "the bound, live with the counter, has no register");
    // A second register holds the bound over all of its blocks.
    plan(&mut live, b, &want, 0, 3 << 9, 0);
    assert_eq(reg_in(&live, 4, 1), reg_in(&live, ni + 1, 1));
    assert(reg_in(&live, 1, 0) != lv::REG_NONE && reg_in(&live, 1, 0) == reg_in(&live, 1, 2), "the bound's");
    assert(reg_in(&live, 1, 1) != reg_in(&live, 4, 1), "two registers");
}

// A value that lives through a loop's call and has no callee-saved register takes a caller-saved one over
// the blocks that do not call (`Live::spans`): the call's block is out, and the value keeps a stack home.
@test
fn a_value_without_a_home_holds_a_register_between_calls() {
    let mut err = String::new();
    let p = lparse::parse(
        M"(lir ptr 8
sym @g fn global
sym @f fn global
fn @f
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = add.i64 v0, v0
  jmp b1(v0)
b1(v3: i64):
  v4 = add.i64 v3, v2
  v5 = icmp.ult v4, v1
  br v5, b2, b3
b2:
  v6 = call.i64 @g(v4) : (i64) -> i64
  jmp b1(v6)
b3:
  v7 = add.i64 v4, v2
  ret v7
)",
        &mut err,
    ).unwrap();
    let b = &p.bodies[0];
    let mut live = lv::Live::new();
    live.run(b);
    let np = live.order.len();
    let mut want = Vector::<u8>::new();
    want.resize_default(live.end.len());
    want[0] = lv::WANT_CALLEE | lv::WANT_SCRATCH;
    // The call is instruction 5, in block 2.
    fill(&mut live.cfirst, np, NONE);
    fill(&mut live.clast, np, NONE);
    live.cfirst[live.pos[2] as usize] = 5;
    live.clast[live.pos[2] as usize] = 5;
    plan(&mut live, b, &want, 0, 1 << 9, 0);
    assert(live.seg_val(0), "the value has a segment");
    assert_eq(reg_in(&live, 0, 0), 9);
    assert_eq(reg_in(&live, 0, 1), 9);
    assert_eq(reg_in(&live, 0, 2), lv::REG_NONE);
    assert_eq(reg_in(&live, 0, 3), 9);
    assert(live.seg_mem[0], "the call's block reads it from its stack home");
    // A block that nothing writes the argument registers in may hold it in one of them, when the narrow
    // class has no register.
    fill(&mut live.wfirst, np, NONE);
    fill(&mut live.wlast, np, NONE);
    live.wfirst[live.pos[2] as usize] = 5;
    live.wlast[live.pos[2] as usize] = 5;
    fill(&mut live.scap, np, 4);
    plan(&mut live, b, &want, 0, 0, 1 << 1);
    assert_eq(reg_in(&live, 0, 1), 1);
    assert_eq(reg_in(&live, 0, 2), lv::REG_NONE);
}

// A loop header's parameter takes its entry value's register only where the block's joint cap leaves it
// one: `v2` holds one in `b0` (cap 2) beside `v0`, and the loop (cap 1) holds one of `v0` and `v3`.
@test
fn a_shared_register_keeps_the_joint_cap_of_the_sharers_blocks() {
    let mut err = String::new();
    let p = lparse::parse(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig (i64) -> i64
b0(v0: i64):
  v1 = add.i64 v0, v0
  v2 = add.i64 v1, v0
  jmp b1(v2)
b1(v3: i64):
  v4 = add.i64 v3, v0
  v5 = icmp.ult v4, v0
  br v5, b1(v4), b2
b2:
  ret v4
)",
        &mut err,
    ).unwrap();
    let b = &p.bodies[0];
    let ni = b.insts.len();
    let mut live = lv::Live::new();
    live.run(b);
    let np = live.order.len();
    let mut want = Vector::<u8>::new();
    want.resize_default(live.end.len());
    want[ni] = lv::WANT_CALLEE;
    want[1] = lv::WANT_CALLEE;
    want[ni + 1] = lv::WANT_CALLEE;
    fill(&mut live.jcap, np, 1);
    live.jcap[live.pos[0] as usize] = 2;
    plan(&mut live, b, &want, 1 << 3 | 1 << 5, 0, 0);
    assert(reg_in(&live, 1, 0) != lv::REG_NONE, "the entry value holds a register");
    assert_eq((reg_in(&live, ni, 1) != lv::REG_NONE) as u32 + (reg_in(&live, ni + 1, 1) != lv::REG_NONE) as u32, 1);
}

@test
fn next_uses_follow_folded_operands_and_repeated_reads() {
    let mut err = String::new();
    let p = lparse::parse(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig (ptr, f64) -> f64
b0(v0: ptr, v1: f64):
  v2 = load.f64 v0 align 0
  v3 = fmul.f64 v1, v2
  v4 = fadd.f64 v3, v3
  ret v4
)",
        &mut err,
    ).unwrap();
    let b = &p.bodies[0];
    let mut live = lv::Live::new();
    live.fold_max = 8;
    live.fold_ops = lv::FOLD_LDOP;
    live.run(b);
    let ptr = b.insts.len();
    assert(live.pfold[0], "the load is folded");
    assert_eq(live.next[ptr], 1);
    live.advance(b, 0);
    assert_eq(live.next[ptr], 1);
    live.advance(b, 1);
    assert_eq(live.next[ptr], NONE);
    assert_eq(live.next[1], 2);
    live.advance(b, 2);
    assert_eq(live.next[1], NONE);
}

// A select side that truncates a 64-bit value, on a condition over that value: the free truncation fold
// takes only 16- and 32-bit operands, so it stays (and sizing the operand's type does not overflow).
@test
fn a_select_side_truncating_64_bits_stays() {
    let mut err = String::new();
    let p = lparse::parse(
        M"(lir ptr 4
sym @f fn global
fn @f
  sig (i64) -> i8
b0(v0: i64):
  v1 = iconst.i64 200
  v2 = icmp.ult v0, v1
  v3 = trunc.i8 v0
  v4 = iconst.i8 0
  v5 = select.i8 v2, v3, v4
  ret v5
)",
        &mut err,
    ).unwrap();
    let b = &p.bodies[0];
    let mut live = lv::Live::new();
    live.fold_max = 8;
    live.fold_ops = lv::FOLD_FREE_ZEXT;
    live.run(b);
    assert(!live.pfold[2], "the truncation stays");
}

// One callee-saved register, a value read three times per iteration of a first loop and once after a
// second loop, and a lighter value that the second loop reads across its call: the plan gives the
// register to the first value over all of its blocks, then takes it out of the blocks where the second
// value lives, which the first is idle in (`Live::evict`): the first value holds the register through
// the first loop and after the second (the edge out of that loop loads it), the second value holds it in
// the block that enters the second loop and in the loop. With two registers each value keeps one over
// all of its blocks.
@test
fn a_holder_idle_in_a_loop_gives_its_register_to_the_loops_value() {
    let mut err = String::new();
    let p = lparse::parse(
        M"(lir ptr 8
sym @g fn global
sym @f fn global
fn @f
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = add.i64 v0, v0
  jmp b1(v0)
b1(v3: i64):
  v4 = add.i64 v3, v2
  v5 = add.i64 v4, v2
  v6 = add.i64 v5, v2
  v7 = icmp.ult v6, v1
  br v7, b1(v6), b2
b2:
  v8 = add.i64 v1, v1
  jmp b3(v0)
b3(v9: i64):
  v10 = add.i64 v9, v8
  v11 = call.i64 @g(v10) : (i64) -> i64
  v12 = icmp.ult v11, v8
  br v12, b3(v11), b4
b4:
  v13 = add.i64 v11, v2
  ret v13
)",
        &mut err,
    ).unwrap();
    let b = &p.bodies[0];
    let mut live = lv::Live::new();
    live.run(b);
    let np = live.order.len();
    let mut want = Vector::<u8>::new();
    want.resize_default(live.end.len());
    // Instruction 0 is the first value, instruction 7 the second.
    want[0] = lv::WANT_CALLEE;
    want[7] = lv::WANT_CALLEE;
    // The call is instruction 10, in block 3.
    fill(&mut live.cfirst, np, NONE);
    fill(&mut live.clast, np, NONE);
    live.cfirst[live.pos[3] as usize] = 10;
    live.clast[live.pos[3] as usize] = 10;
    plan(&mut live, b, &want, 1 << 19, 0, 0);
    assert(live.seg_val(0) && live.seg_mem[0], "the first value has a segment and a stack home");
    assert_eq(reg_in(&live, 0, 0), 19);
    assert_eq(reg_in(&live, 0, 1), 19);
    assert_eq(reg_in(&live, 0, 2), lv::REG_NONE);
    assert_eq(reg_in(&live, 0, 3), lv::REG_NONE);
    assert_eq(reg_in(&live, 0, 4), 19);
    assert_eq(reg_in(&live, 7, 2), 19);
    assert_eq(reg_in(&live, 7, 3), 19);
    assert(!live.seg_mem[7], "the second value holds it over all of its blocks");
    plan(&mut live, b, &want, 3 << 19, 0, 0);
    assert(!live.seg_mem[0] && !live.seg_mem[7], "a register for each");
    assert(reg_in(&live, 0, 3) != lv::REG_NONE && reg_in(&live, 0, 3) != reg_in(&live, 7, 3), "two registers");
}

// A block parameter without a home that the block after its own reads first (that block continues the
// parameter's: no other block enters it) is loaded there, as the edges into the parameter's block store
// it: a register over the two blocks saves that load (`Live::spans`), so the parameter holds one.
@test
fn a_parameter_first_read_past_its_block_holds_a_register() {
    let mut err = String::new();
    let p = lparse::parse(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = add.i64 v1, v1
  jmp b1(v0)
b1(v3: i64):
  v4 = icmp.ult v2, v1
  br v4, b2, b3
b2:
  v5 = add.i64 v3, v2
  v6 = add.i64 v5, v2
  jmp b1(v6)
b3:
  ret v2
)",
        &mut err,
    ).unwrap();
    let b = &p.bodies[0];
    let mut live = lv::Live::new();
    live.run(b);
    let np = live.order.len();
    let x = b.insts.len() + 2;
    let mut want = Vector::<u8>::new();
    want.resize_default(live.end.len());
    // The sum holds the one home; the loop's parameter asks one too.
    want[0] = lv::WANT_SCRATCH;
    want[x] = lv::WANT_SCRATCH;
    fill(&mut live.cfirst, np, NONE);
    fill(&mut live.clast, np, NONE);
    fill(&mut live.wfirst, np, NONE);
    fill(&mut live.wlast, np, NONE);
    fill(&mut live.scap, np, 2);
    plan(&mut live, b, &want, 0, 1 << 9, 1 << 1);
    assert_eq(reg_in(&live, 0, 0), 9);
    assert_eq(reg_in(&live, 0, 3), 9);
    assert(live.seg_val(x as u32), "the parameter has a segment");
    assert_eq(reg_in(&live, x, 1), 1);
    assert_eq(reg_in(&live, x, 2), 1);
}

// A block past a chain of branches longer than the entry's count has halvings still runs (`Live::
// frequencies`: a share of at least 1), and a loop there runs more: a value without a home that the loop
// reads gains from a register over it. With a frequency of 0 no span would gain.
@test
fn a_loop_past_a_long_chain_of_branches_still_weighs() {
    let mut err = String::new();
    let p = lparse::parse(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = icmp.eq v0, v1
  v3 = add.i64 v1, v1
  br v2, b1, b26
b1:
  br v2, b2, b26
b2:
  br v2, b3, b26
b3:
  br v2, b4, b26
b4:
  br v2, b5, b26
b5:
  br v2, b6, b26
b6:
  br v2, b7, b26
b7:
  br v2, b8, b26
b8:
  br v2, b9, b26
b9:
  br v2, b10, b26
b10:
  br v2, b11, b26
b11:
  br v2, b12, b26
b12:
  br v2, b13, b26
b13:
  br v2, b14, b26
b14:
  br v2, b15, b26
b15:
  br v2, b16, b26
b16:
  br v2, b17, b26
b17:
  br v2, b18, b26
b18:
  br v2, b19, b26
b19:
  br v2, b20, b26
b20:
  br v2, b21, b26
b21:
  br v2, b22, b26
b22:
  br v2, b23, b26
b23:
  v4 = add.i64 v0, v3
  jmp b24(v0)
b24(v5: i64):
  v6 = add.i64 v5, v4
  v7 = icmp.ult v6, v1
  br v7, b25, b26
b25:
  jmp b24(v6)
b26:
  ret v3
)",
        &mut err,
    ).unwrap();
    let b = &p.bodies[0];
    let mut live = lv::Live::new();
    live.run(b);
    let np = live.order.len();
    // `v3` is instruction 1; `v4`, after the entry's three instructions and the chain's 22 branches, 25.
    let x: usize = 25;
    assert(b.insts[x].op == O_ADD && b.insts[x + 1].op == O_JMP, "the value the loop reads");
    let mut want = Vector::<u8>::new();
    want.resize_default(live.end.len());
    want[1] = lv::WANT_SCRATCH;
    want[x] = lv::WANT_SCRATCH;
    fill(&mut live.cfirst, np, NONE);
    fill(&mut live.clast, np, NONE);
    fill(&mut live.wfirst, np, NONE);
    fill(&mut live.wlast, np, NONE);
    fill(&mut live.scap, np, 2);
    plan(&mut live, b, &want, 0, 1 << 9, 1 << 1);
    assert(live.seg_val(1) && !live.seg_mem[1], "the first value's register");
    assert(live.seg_val(x as u32), "the value has a segment over the loop");
    assert_eq(reg_in(&live, x, 24), 1);
}

// A conversion between integers takes the register of its operand when that ends there (`over_inst`): a
// loaded 32-bit value and its extension, live in turn, hold the one register.
@test
fn an_extension_takes_its_operands_register() {
    let mut err = String::new();
    let p = lparse::parse(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i32 v0 align 2
  jmp b1
b1:
  v2 = zext.i64 v1
  jmp b2
b2:
  v3 = add.i64 v2, v2
  ret v3
)",
        &mut err,
    ).unwrap();
    let b = &p.bodies[0];
    let mut live = lv::Live::new();
    live.run(b);
    let mut want = Vector::<u8>::new();
    want.resize_default(live.end.len());
    // Instruction 0 is the load, instruction 2 the extension.
    assert(b.insts[2].op == O_ZEXT, "the extension");
    want[0] = lv::WANT_SCRATCH;
    want[2] = lv::WANT_SCRATCH;
    plan(&mut live, b, &want, 0, 1 << 9, 0);
    assert_eq(reg_in(&live, 0, 0), 9);
    assert_eq(reg_in(&live, 0, 1), 9);
    assert_eq(reg_in(&live, 2, 1), 9);
    assert_eq(reg_in(&live, 2, 2), 9);
}

// A pointer plus a constant and a widening sum write their result over their first operand (`over_inst`):
// with one register of each kind, a loaded pointer and its step hold the one, the accumulator and the sum
// the other.
@test
fn a_pointer_step_and_a_widening_sum_take_their_operands_registers() {
    let mut err = String::new();
    let p = lparse::parse(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.ptr v0 align 3
  v2 = load.v4i32 v0+16 align 2
  jmp b1
b1:
  v3 = load.v16i8 v1 align 0
  v4 = ptradd v1+16
  v5 = vsumw.v4i32 v2, v3
  jmp b2
b2:
  v6 = load.i32 v4 align 2
  v7 = vop.reduce_add.i32 (v5)
  v8 = add.i32 v6, v7
  ret v8
)",
        &mut err,
    ).unwrap();
    let b = &p.bodies[0];
    let mut live = lv::Live::new();
    live.run(b);
    let mut want = Vector::<u8>::new();
    want.resize_default(live.end.len());
    // Instructions 0 and 1 are the loads of the entry, 4 the step, 5 the sum.
    assert(b.insts[4].op == O_PTRADD && b.insts[5].op == O_VSUMW, "the step and the sum");
    want[0] = lv::WANT_SCRATCH;
    want[4] = lv::WANT_SCRATCH;
    want[1] = lv::WANT_SCRATCH | lv::WANT_V;
    want[5] = lv::WANT_SCRATCH | lv::WANT_V;
    let mut arr = Vector::<u64>::new();
    arr.resize_default(2);
    live.assign(
        b,
        &want,
        lv::Caps { xc: 0, xs: 1, xj: 1, vc: 0, vs: 1, vj: 1, vu: 0 },
        lv::Sets { xc: 0, xs: 1 << 9, xw: 0, vc: 0, vs: 1 << 48, xa: 0, vu: 0, first: 0, pair: 0 },
        &arr,
        0,
    );
    assert_eq(reg_in(&live, 0, 1), 9);
    assert_eq(reg_in(&live, 4, 1), 9);
    assert_eq(reg_in(&live, 4, 2), 9);
    assert_eq(reg_in(&live, 1, 1), 48);
    assert_eq(reg_in(&live, 5, 1), 48);
    assert_eq(reg_in(&live, 5, 2), 48);
}

// `sel`: a comparison of two loaded values and the select of them, which reads the first loaded value
// last, as its false side; the select's result is read in the next block.
fn sel_body(err: &mut String) Package {
    return lparse::parse(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i64 v0 align 3
  v2 = load.i64 v0+8 align 3
  jmp b1
b1:
  v3 = icmp.ult v1, v2
  v4 = select.i64 v3, v2, v1
  jmp b2
b2:
  v5 = add.i64 v4, v4
  ret v5
)",
        err,
    ).unwrap();
}

// On a target that reads every operand before it writes the result (`Live.three`), a result takes the
// register of any operand that ends at its instruction: a select and its false side hold the one register.
// Without it only the first operand gives its register (`over_inst`), and one of the two has none there.
@test
fn on_a_three_address_target_a_result_takes_any_ending_operands_register() {
    let mut err = String::new();
    let p = sel_body(&mut err);
    let b = &p.bodies[0];
    // Instruction 0 is the first load, instruction 4 the select.
    assert(b.insts[4].op == O_SELECT, "the select");
    for three in 0..2u32 {
        let mut live = lv::Live::new();
        live.three = three == 1;
        live.run(b);
        let mut want = Vector::<u8>::new();
        want.resize_default(live.end.len());
        want[0] = lv::WANT_SCRATCH;
        want[4] = lv::WANT_SCRATCH;
        plan(&mut live, b, &want, 0, 1 << 9, 0);
        let both = reg_in(&live, 0, 1) == 9 && reg_in(&live, 4, 1) == 9;
        assert_eq(both, three == 1);
    }
}

// A register one value alone holds in a block, which no edge out of the block writes, is the block's
// `solo` (a temporary may take it when the value ends): the loaded value's in the entry, the select's in
// the last block; in the block between both hold it in turn.
@test
fn a_register_one_value_holds_in_a_block_is_solo() {
    let mut err = String::new();
    let p = sel_body(&mut err);
    let b = &p.bodies[0];
    let mut live = lv::Live::new();
    live.three = true;
    live.run(b);
    let mut want = Vector::<u8>::new();
    want.resize_default(live.end.len());
    want[0] = lv::WANT_SCRATCH;
    want[4] = lv::WANT_SCRATCH;
    plan(&mut live, b, &want, 0, 1 << 9, 0);
    assert_eq(live.solo[live.pos[0] as usize], 1 << 9);
    assert_eq(live.solo[live.pos[1] as usize], 0);
    assert_eq(live.solo[live.pos[2] as usize], 1 << 9);
    assert_eq(live.bmask[live.pos[1] as usize], 1 << 9);
}

// A load of one part of an aggregate the body takes in registers is in its part's register when it is
// made (`Live.part_in`): the plan leaves it there. Without that the registers the aggregate arrives in
// are held to its last load, and the first load takes another.
@test
fn a_load_of_a_part_stays_in_the_register_it_arrives_in() {
    let mut err = String::new();
    let p = lparse::parse(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i64 v0 align 3
  v2 = load.i64 v0+8 align 3
  jmp b1
b1:
  v3 = add.i64 v1, v2
  ret v3
)",
        &mut err,
    ).unwrap();
    let b = &p.bodies[0];
    for known in 0..2u32 {
        let mut live = lv::Live::new();
        live.run(b);
        let mut want = Vector::<u8>::new();
        want.resize_default(live.end.len());
        want[0] = lv::WANT_SCRATCH;
        want[1] = lv::WANT_SCRATCH;
        // The aggregate arrives in registers 0 and 1.
        let mut arr = Vector::<u64>::new();
        arr.push(3);
        arr.push(0);
        if known == 1 {
            fill(&mut live.part_in, live.end.len(), lv::REG_NONE);
            live.part_in[0] = 0;
            live.part_in[1] = 1;
        }
        live.assign(
            b,
            &want,
            lv::Caps { xc: 0, xs: 4, xj: 4, vc: 0, vs: 0, vj: 0, vu: 0 },
            lv::Sets { xc: 0, xs: 15, xw: 0, vc: 0, vs: 0, xa: 0, vu: 0, first: 0, pair: 0 },
            &arr,
            0,
        );
        assert_eq(reg_in(&live, 0, 0) == 0, known == 1);
        if known == 1 {
            assert_eq(reg_in(&live, 1, 0), 1);
        }
    }
}

// A loop's parameter lives across a call; its step, made after the call, is read more often (three times
// in the loop, the parameter twice). The
// parameter is ordered no later than the step that replaces it, so it takes the callee-saved register
// first and the step follows it there: the back edge moves nothing.
@test
fn a_step_heavier_than_its_parameter_follows_it() {
    let mut err = String::new();
    let p = lparse::parse(
        M"(lir ptr 8
sym @fib fn global
fn @fib
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 0
  jmp b1(v0, v1)
b1(v2: i32, v3: i32):
  v4 = iconst.i32 1
  v5 = sub.i32 v2, v4
  v6 = call.i32 @fib(v5) : (i32) -> i32
  v7 = iconst.i32 2
  v8 = sub.i32 v2, v7
  v9 = add.i32 v3, v6
  v10 = add.i32 v9, v8
  v11 = xor.i32 v10, v8
  v12 = icmp.uge v8, v7
  br v12, b1(v8, v11), b2
b2:
  v13 = add.i32 v11, v8
  ret v13
)",
        &mut err,
    ).unwrap();
    let b = &p.bodies[0];
    let mut live = lv::Live::new();
    live.run(b);
    let np = live.order.len();
    let ni = b.insts.len();
    let mut want = Vector::<u8>::new();
    want.resize_default(live.end.len());
    // The call is instruction 4, the step instruction 6; the loop's first parameter is value `ni + 1`.
    assert(b.insts[4].op == O_CALL && b.insts[6].op == O_SUB, "the call and the step");
    want[ni + 1] = lv::WANT_CALLEE | lv::WANT_SCRATCH;
    want[6] = lv::WANT_CALLEE | lv::WANT_SCRATCH;
    fill(&mut live.cfirst, np, NONE);
    fill(&mut live.clast, np, NONE);
    live.cfirst[live.pos[1] as usize] = 4;
    live.clast[live.pos[1] as usize] = 4;
    plan(&mut live, b, &want, 1 << 19, 1 << 9, 0);
    assert_eq(reg_in(&live, ni + 1, 1), 19);
    assert_eq(reg_in(&live, 6, 1), 19);
}

// A loop's parameter and the step that replaces it, which reads no parameter and weighs more, with no
// call: the heaviest value takes the first register while the parameter lives, and ends before the step.
// The parameter is ordered no later than the step, so it takes the second register and the step follows
// it there. The step placed first would take the first register, which the parameter cannot hold, and
// the back edge would copy it.
@test
fn a_step_that_reads_no_parameter_follows_its_parameter() {
    let mut err = String::new();
    let p = lparse::parse(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  jmp b1(v0)
b1(v2: i64):
  v3 = add.i64 v1, v1
  v4 = add.i64 v3, v3
  v5 = xor.i64 v2, v3
  v6 = mul.i64 v5, v4
  v7 = icmp.ult v6, v1
  br v7, b1(v6), b2
b2:
  ret v6
)",
        &mut err,
    ).unwrap();
    let b = &p.bodies[0];
    let mut live = lv::Live::new();
    live.run(b);
    let ni = b.insts.len();
    let mut want = Vector::<u8>::new();
    want.resize_default(live.end.len());
    // Instruction 1 is the heaviest value, instruction 4 the step; the loop's parameter is value `ni + 2`.
    assert(b.insts[1].op == O_ADD && b.insts[4].op == O_MUL, "the heaviest value and the step");
    want[1] = lv::WANT_SCRATCH;
    want[4] = lv::WANT_SCRATCH;
    want[ni + 2] = lv::WANT_SCRATCH;
    plan(&mut live, b, &want, 0, 3 << 9, 0);
    assert_eq(reg_in(&live, 1, 1), 9);
    assert_eq(reg_in(&live, ni + 2, 1), 10);
    assert_eq(reg_in(&live, 4, 1), 10);
}

// A callee-saved register the body does not save yet costs two entries (`SAVE_COST`); the other register
// of a pair the body saves costs nothing (`Sets.pair`). A value made and read twice on one side of an
// even branch (one and a half entries), live there with a heavier value that holds x19: it takes x20
// where x19 and x20 are saved together, and no register where each is saved alone.
@test
fn a_value_takes_the_other_register_of_a_saved_pair() {
    for paired in 0..2u32 {
        let mut err = String::new();
        let p = lparse::parse(
            M"(lir ptr 8
sym @g fn global
sym @f fn global
fn @f
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = add.i64 v0, v1
  call @g() : () -> void
  v3 = icmp.ult v2, v1
  br v3, b1, b2
b1:
  v4 = add.i64 v2, v2
  call @g() : () -> void
  v5 = add.i64 v4, v2
  v6 = add.i64 v5, v4
  ret v6
b2:
  ret v2
)",
            &mut err,
        ).unwrap();
        let b = &p.bodies[0];
        let mut live = lv::Live::new();
        live.run(b);
        let mut want = Vector::<u8>::new();
        want.resize_default(live.end.len());
        // Instruction 0 is the heavier value, instruction 4 the lighter one; a call follows each.
        assert(b.insts[0].op == O_ADD && b.insts[1].op == O_CALL, "the heavier value and its call");
        assert(b.insts[4].op == O_ADD && b.insts[5].op == O_CALL, "the lighter value and its call");
        want[0] = lv::WANT_CALLEE;
        want[4] = lv::WANT_CALLEE;
        plan_paired(&mut live, b, &want, 3 << 19, 0, 0, paired as u64 << 19);
        assert_eq(reg_in(&live, 0, 1), 19);
        let r = if paired == 1 {
            20u8
        } else {
            lv::REG_NONE
        };
        assert_eq(reg_in(&live, 4, 1), r);
    }
}

// The frame a generator sets up on the edges into the blocks it lays out last (`set_after`) pays when
// those edges run less often than the entry (`after_into`, `frame_pays`): on one side of an even branch
// it does, also with one value saved around the call there (`around_cost`), not with three; with values
// in callee-saved registers there it does for any count (`frame_keeps`, `frame_half`), and no longer
// when the edges run more often, or when the code goes back out to the other blocks as often
// (`after_out`: a jump and moves there too). Not when the entry block is one of those blocks, nor when
// the block is in a loop the entry runs into: the frame stays up through the loop, and through the
// blocks only it reaches.
@test
fn a_frame_on_a_path_pays_when_its_edges_run_less_often_than_the_entry() {
    let texts: [str; 4] = [
        M"(lir ptr 8
sym @g fn global
sym @f fn global
fn @f
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = icmp.eq v0, v1
  br v2, b2, b1
b1:
  v3 = call.i64 @g(v0) : (i64) -> i64
  v4 = add.i64 v3, v0
  ret v4
b2:
  ret v1
)",
        M"(lir ptr 8
sym @g fn global
sym @f fn global
fn @f
  sig (i64) -> i64
b0(v0: i64):
  v1 = call.i64 @g(v0) : (i64) -> i64
  ret v1
)",
        M"(lir ptr 8
sym @g fn global
sym @f fn global
fn @f
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  jmp b1(v1)
b1(v2: i64):
  v3 = icmp.ult v2, v0
  br v3, b2, b4
b2:
  v4 = iconst.i64 1
  v5 = add.i64 v2, v4
  v6 = and.i64 v2, v4
  v7 = icmp.eq v6, v1
  br v7, b3, b1(v5)
b3:
  v8 = call.i64 @g(v5) : (i64) -> i64
  jmp b1(v8)
b4:
  ret v2
)",
        M"(lir ptr 8
sym @g fn global
sym @f fn global
fn @f
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = icmp.eq v0, v1
  br v2, b2(v1), b1
b1:
  v3 = call.i64 @g(v0) : (i64) -> i64
  jmp b2(v3)
b2(v4: i64):
  v5 = add.i64 v4, v0
  ret v5
)",
    ];
    // Per body, the block that holds the call.
    let blocks: [usize; 4] = [1, 0, 3, 1];
    for k in 0..4usize {
        let mut err = String::new();
        let p = lparse::parse(texts[k], &mut err).unwrap();
        let b = &p.bodies[0];
        let mut live = lv::Live::new();
        live.run(b);
        let mut framed = Vector::<bool>::new();
        framed.resize_default(b.blocks.len());
        framed[blocks[k]] = true;
        // The call is its block's first instruction; in the first body the parameter lives past it.
        let call = b.blocks[blocks[k]].start;
        assert(b.insts[call as usize].op == O_CALL, "the call");
        let around = live.around_cost(blocks[k] as u32, live.lives_across(&p, b, blocks[k] as u32, call), 1);
        live.set_after(b, &framed);
        let into = live.after_into(b);
        assert_eq(live.frame_pays(into, 0), k == 0 || k == 3);
        if k == 0 {
            assert(around != 0, "the parameter is saved around the call");
            assert(live.frame_pays(into, around), "one value saved around the call");
            assert(!live.frame_pays(into, 3 * around), "three values saved around the call");
            assert_eq(live.after_out(b), 0);
            assert(live.frame_half(into, 0) && live.frame_keeps(into, 0, 5, 2), "five values in callee-saved registers");
            assert(live.frame_keeps(into + into / 4, 0, 1, 2), "one value, edges that run five times in eight");
            assert(
                !live.frame_keeps(into + into / 4, 0, 2, 2) && !live.frame_half(into + into / 4, 0),
                "two values there",
            );
            assert(!live.frame_keeps(2 * into, 0, 0, 2), "edges that run as often as the entry");
            assert(live.frame_keeps(into, 0, 2, 2) && !live.frame_keeps(into, into, 2, 2), "two values, a way back out");
            assert(!live.frame_half(into, into), "a way back out that runs as often as the way in");
        }
        if k == 2 {
            assert(!live.after[0] && live.after[1] && live.after[2] && live.after[3], "the loop of the call");
            assert_eq(live.after_out(b), 0);
        }
        if k == 3 {
            assert(!live.after[2] && live.after_out(b) == into, "the block after the call's is the other side's too");
        }
    }
}

// In a body that sets its frame up in the call's block alone, a value made before it has no stack home
// in the other blocks (`frame_put`). Past three calls it holds a caller-saved register in those blocks
// and a callee-saved one in the call's block, which the frame's setup saves: the edge between them
// moves it. Past one call a caller-saved register over all of its blocks costs less: the call saves it
// around itself (`seg_past`). A parameter that arrives in a register nothing writes outside the call's
// block stays there (`quiet_out`), also past one call: the entry moves nothing.
@test
fn a_value_made_before_the_frame_holds_a_callee_saved_register_in_the_framed_blocks() {
    let mut err = String::new();
    let p = lparse::parse(
        M"(lir ptr 8
sym @g fn global
sym @f fn global
fn @f
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = icmp.eq v0, v2
  br v3, b2, b1
b1:
  v4 = call.i64 @g(v0) : (i64) -> i64
  v5 = call.i64 @g(v4) : (i64) -> i64
  v6 = call.i64 @g(v5) : (i64) -> i64
  v7 = add.i64 v6, v1
  ret v7
b2:
  ret v1
)",
        &mut err,
    ).unwrap();
    let b = &p.bodies[0];
    let ni = b.insts.len();
    // The second parameter.
    let x = ni + 1;
    // Per case: the calls counted, whether the parameter arrives in x0, its register outside the call's
    // block and in it.
    let cases: [(u32, bool, u8, u8); 3] = [(3, false, 9, 19), (1, false, 9, 9), (1, true, 0, 19)];
    for (c, arrives, outside, inside) in cases {
        let mut live = lv::Live::new();
        live.run(b);
        let mut framed = Vector::<bool>::new();
        framed.resize_default(b.blocks.len());
        framed[1] = true;
        live.set_after(b, &framed);
        live.relayout(b);
        let np = live.order.len();
        let mut want = Vector::<u8>::new();
        want.resize_default(live.end.len());
        want[x] = lv::WANT_CALLEE | lv::WANT_SCRATCH;
        // The calls a generator counts: the first `c` of instructions 3 to 5, in block 1.
        fill(&mut live.cfirst, np, NONE);
        fill(&mut live.clast, np, NONE);
        live.cfirst[live.pos[1] as usize] = 3;
        live.clast[live.pos[1] as usize] = 2 + c;
        fill(&mut live.ccount, ni + 1, 0);
        for i in 0..ni {
            live.ccount[i + 1] = live.ccount[i] + (i >= 3 && i < 3 + c as usize) as u32;
        }
        let mut arr = Vector::<u64>::new();
        arr.resize_default(3);
        if arrives {
            arr[1] = 1;
            live.quiet_out = 2;
        }
        live.assign(
            b,
            &want,
            lv::Caps { xc: 1, xs: 1, xj: 3, vc: 0, vs: 0, vj: 0, vu: 0 },
            lv::Sets { xc: 1 << 19, xs: 1 << 9, xw: 0, vc: 0, vs: 0, xa: 3, vu: 0, first: 0, pair: 0 },
            &arr,
            0,
        );
        assert_eq(reg_in(&live, x, 0), outside);
        assert_eq(reg_in(&live, x, 2), outside);
        assert_eq(reg_in(&live, x, 1), inside);
        assert_eq(live.seg_past[x], outside == inside);
        assert(!live.seg_mem[x], "no stack home");
    }
}

// A value too light for a callee-saved register the body does not save yet, which lives across a call:
// a caller-saved register over all of its blocks, which the call saves around itself (`past_put`), when
// that costs less than a stack home (its store, and a load in the block that joins the call's path).
// Not when the generator counts no calls. An argument register too, where calls alone write the
// argument registers (`calls_alone`).
@test
fn a_light_value_that_lives_across_a_call_is_saved_around_it() {
    let mut err = String::new();
    let p = lparse::parse(
        M"(lir ptr 8
sym @g fn global
sym @f fn global
fn @f
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = icmp.eq v0, v1
  br v2, b4, b1
b1:
  v3 = add.i64 v0, v0
  v4 = icmp.ult v0, v1
  br v4, b2, b3
b2:
  v5 = call.i64 @g(v1) : (i64) -> i64
  jmp b3
b3:
  v6 = add.i64 v3, v1
  ret v6
b4:
  ret v1
)",
        &mut err,
    ).unwrap();
    let b = &p.bodies[0];
    let ni = b.insts.len();
    let mut live = lv::Live::new();
    live.run(b);
    let np = live.order.len();
    let mut want = Vector::<u8>::new();
    want.resize_default(live.end.len());
    // The sum of block 1 is instruction 2; the call is instruction 5, in block 2.
    want[2] = lv::WANT_CALLEE | lv::WANT_SCRATCH;
    fill(&mut live.cfirst, np, NONE);
    fill(&mut live.clast, np, NONE);
    live.cfirst[live.pos[2] as usize] = 5;
    live.clast[live.pos[2] as usize] = 5;
    plan(&mut live, b, &want, 1 << 19, 1 << 9, 0);
    assert(!live.seg_val(2), "no register when no call is counted");
    fill(&mut live.ccount, ni + 1, 0);
    for i in 5..ni {
        live.ccount[i + 1] = 1;
    }
    plan(&mut live, b, &want, 1 << 19, 1 << 9, 0);
    for k in 1..4usize {
        assert_eq(reg_in(&live, 2, k), 9);
    }
    assert(live.seg_past[2] && !live.seg_mem[2], "saved around the call, no stack home");
    // An argument register: the call is the one instruction that writes them.
    fill(&mut live.wfirst, np, NONE);
    fill(&mut live.wlast, np, NONE);
    live.wfirst[live.pos[2] as usize] = 5;
    live.wlast[live.pos[2] as usize] = 5;
    fill(&mut live.scap, np, 4);
    live.wcount.truncate(0);
    live.wcount.extend_copy(&live.ccount);
    plan(&mut live, b, &want, 1 << 19, 0, 1 << 3);
    for k in 1..4usize {
        assert_eq(reg_in(&live, 2, k), 3);
    }
    assert(live.seg_past[2], "saved around the call");
    // Another instruction writes them before the call: no register.
    for i in 5..ni {
        live.wcount[i + 1] = 2;
    }
    plan(&mut live, b, &want, 1 << 19, 0, 1 << 3);
    assert(!live.seg_val(2), "an argument register another instruction writes");
}

// On a target whose instructions write over an operand (`Live.two`), a result takes the register of an
// operand that ends at its instruction only when the instruction may be written over it: the second
// operand of a sum (it commutes) gives its register, the second operand of a difference does not.
@test
fn on_a_two_address_target_only_an_operand_that_may_be_overwritten_gives_its_register() {
    for sum in 0..2u32 {
        let text = format(
            M"(lir ptr 8
sym @f fn global
fn @f
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.i64 v0 align 3
  v2 = load.i64 v0+8 align 3
  jmp b1
b1:
  v3 = {}.i64 v2, v1
  jmp b2
b2:
  v4 = add.i64 v3, v3
  ret v4
)",
            if sum == 1 {
                "add"
            } else {
                "sub"
            },
        );
        let mut err = String::new();
        let p = lparse::parse(&text, &mut err).unwrap();
        let b = &p.bodies[0];
        let mut live = lv::Live::new();
        live.three = true;
        live.two = true;
        live.run(b);
        let mut want = Vector::<u8>::new();
        want.resize_default(live.end.len());
        // Instruction 0 is the first load, instruction 3 the sum or the difference.
        want[0] = lv::WANT_SCRATCH;
        want[3] = lv::WANT_SCRATCH;
        plan(&mut live, b, &want, 0, 1 << 9, 0);
        let both = reg_in(&live, 0, 1) == 9 && reg_in(&live, 3, 1) == 9;
        assert_eq(both, sum == 1);
    }
}

// Under `FOLD_VIEW` a conversion that keeps its operand's bits is a view of the operand: a truncation, a
// pointer made an integer, a zero extension of a load, and a view of a view (of the first one's value).
// Each has its value's index, a read of it is a read of that value, and it reads nothing itself. A zero
// extension of a sum is none (the sum's register may hold bits above it), nor is a truncation of a
// constant (each use makes a constant again).
@test
fn a_conversion_that_keeps_its_operands_bits_is_a_view() {
    let mut err = String::new();
    let p = lparse::parse(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = load.i32 v0 align 2
  v3 = zext.i64 v2
  v4 = trunc.i32 v1
  v5 = trunc.i8 v4
  v6 = add.i32 v4, v2
  v7 = zext.i64 v6
  v8 = ptrtoint.i64 v0
  v9 = iconst.i64 300
  v10 = trunc.i8 v9
  v11 = add.i8 v5, v10
  v12 = zext.i64 v11
  v13 = add.i64 v3, v7
  v14 = add.i64 v13, v8
  v15 = add.i64 v14, v12
  ret v15
)",
        &mut err,
    ).unwrap();
    let b = &p.bodies[0];
    let ni = b.insts.len() as u32;
    let mut live = lv::Live::new();
    live.fold_ops = lv::FOLD_VIEW;
    live.run(b);
    // Instruction k is v(k + 2).
    assert_eq(live.seen(1), 0);
    assert_eq(live.seen(2), VPARAM | 1);
    assert_eq(live.seen(3), VPARAM | 1);
    assert_eq(live.seen(6), VPARAM | 0);
    assert_eq(live.seen(5), 5);
    assert_eq(live.seen(8), 8);
    assert_eq(live.seen(10), 10);
    assert_eq(live.vix(b, 3), ni + 1);
    assert(live.wide_at(0) && !live.wide_at(4), "the load holds zeros above its bits, the sum may not");
    // The sum of the two truncations' readers: the 64-bit parameter and the load.
    let us = live.uses_of(4);
    assert_eq(us.len(), 2);
    assert_eq(us[0], VPARAM | 1);
    assert_eq(us[1], 0);
    assert_eq(live.uses_of(2).len(), 0);
    // The parameter's reads: the two sums that read its truncations.
    assert_eq(live.uses[(ni + 1) as usize], 2);
    live.fold_ops = 0;
    live.run(b);
    assert_eq(live.seen(1), 1);
    assert_eq(live.vix(b, 3), 3);
}

// The frame offsets of slots by their spans (`Live::place_slots`): a slot of each side of a branch, each
// written then passed by value, shares bytes with the other (`s0`, `s1`); two live at once in one block
// keep apart (`s0`, `s5`); one written past the last access of another and passed to a call that keeps no
// pointer of it (`Sym.esc`) takes the other's bytes (`s3`, `s1`). A slot a call may keep a pointer of
// (`s2`) and one read first (`s4`) take bytes of their own, below the others. In `g`, a slot read in a
// second block through an offset from its address made in a block later in instruction order is read
// there: it takes bytes of its own.
@test
fn slots_of_disjoint_spans_share_frame_bytes() {
    let mut err = String::new();
    let mut p = lparse::parse(
        M"(lir ptr 8
sym @f fn global
sym @g fn global
sym @take fn global ext
sym @keep fn global ext
sym @look fn global ext
fn @f
  layout l0 size 32 align 3 [0 i64, 8 i64, 16 i64, 24 i64]
  sig (i64, i8) -> i64
  slot s0 size 32 align 3
  slot s1 size 32 align 3
  slot s2 size 32 align 3
  slot s3 size 32 align 3
  slot s4 size 8 align 3
  slot s5 size 32 align 3
b0(v0: i64, v1: i8):
  v2 = slotaddr s0
  v3 = slotaddr s1
  v4 = slotaddr s2
  v5 = slotaddr s3
  v6 = slotaddr s4
  v7 = slotaddr s5
  br v1, b1, b2
b1:
  store v0, v7 align 3
  store v0, v2 align 3
  call @take(v2) : (l0) -> void
  call @take(v7) : (l0) -> void
  ret v0
b2:
  store v0, v3 align 3
  call @take(v3) : (l0) -> void
  store v0, v4 align 3
  call @look(v4) : (ptr) -> void
  store v0, v5 align 3
  call @keep(v5) : (ptr) -> void
  v8 = load.i64 v6 align 3
  store v8, v6 align 3
  ret v8
fn @g
  layout l0 size 32 align 3 [0 i64, 8 i64, 16 i64, 24 i64]
  sig (i64) -> i64
  slot s0 size 32 align 3
  slot s1 size 32 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  store v0, v1+8 align 3
  jmp b2
b1:
  v3 = load.i64 v4 align 3
  ret v3
b2:
  v4 = ptradd v1+8
  store v0, v2 align 3
  call @take(v2) : (l0) -> void
  jmp b1
)",
        &mut err,
    ).unwrap();
    let keep = p.find_symbol("keep") as usize;
    p.syms.index_mut(keep).esc = 0;
    let b = &p.bodies[0];
    let mut live = lv::Live::new();
    live.run(b);
    fill(&mut live.slot_al, b.slots.len(), 8);
    let mut off = Vector::<u32>::new();
    let end = live.place_slots(&p, b, 0, &mut off);
    assert(off[2] == 0 && off[4] == 32, "the slots of their own bytes first, in slot order");
    assert(off[5] == 40 && off[0] == 72, "two slots live at once in one block keep apart");
    assert(off[1] == 40 && off[3] == 40, "the other block's slots, and one past another's span, share");
    assert_eq(end, 104);
    let g = &p.bodies[1];
    live.run(g);
    fill(&mut live.slot_al, g.slots.len(), 8);
    assert_eq(live.place_slots(&p, g, 0, &mut off), 64);
    assert(off[0] == 0 && off[1] == 32, "a slot read in two blocks keeps its bytes");
}

// PGO block counts (`Body.counts`) drive `Live::frequencies` and place the hotter successor first as
// fallthrough while preserving topological order.
@test
fn pgo_counts_guide_live_frequencies_and_hot_layout() {
    let mut err = String::new();
    let mut p = lparse::parse(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig (i8, i64) -> i64
b0(v0: i8, v1: i64):
  br v0, b1, b2
b1:
  v2 = iconst.i64 1
  v3 = add.i64 v1, v2
  jmp b3(v3)
b2:
  v4 = iconst.i64 2
  v5 = add.i64 v1, v4
  jmp b3(v5)
b3(v6: i64):
  ret v6
)",
        &mut err,
    ).unwrap();
    let b = p.bodies.index_mut(0);
    b.counts.push(1000);
    b.counts.push(5);
    b.counts.push(995);
    b.counts.push(1000);
    let mut live = lv::Live::new();
    live.run(b);
    assert(live.pos[2] == 1, "hot PGO successor b2 placed immediately after b0 as fallthrough");
    assert(live.pos[1] == 2, "cold PGO successor b1 placed after hot b2");
    assert(live.pos[3] > live.pos[1] && live.pos[3] > live.pos[2], "join b3 remains after both preds");
}

// With `Live.greedy` enabled (`-O2`/`-O3`), the allocator runs cleanly with active eviction enabled and
// keeps valid register assignments across loops.
@test
fn greedy_ra_allocates_loop_values_cleanly() {
    let mut err = String::new();
    let p = lparse::parse(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = add.i64 v0, v1
  v4 = sub.i64 v0, v2
  v5 = iconst.i64 0
  jmp b1(v5, v3)
b1(v6: i64, v7: i64):
  v8 = add.i64 v7, v4
  v9 = iconst.i64 1
  v10 = add.i64 v6, v9
  v11 = icmp.ult v10, v0
  br v11, b1(v10, v8), b2
b2:
  v12 = add.i64 v8, v3
  ret v12
)",
        &mut err,
    ).unwrap();
    let b = &p.bodies[0];
    let mut live = lv::Live::new();
    live.greedy = true;
    live.run(b);
    let mut want = Vector::<u8>::new();
    fill(&mut want, b.insts.len() + b.params.len(), lv::WANT_CALLEE | lv::WANT_SCRATCH);
    plan(&mut live, b, &want, 0b1100, 0, 0);
    let ni = b.insts.len();
    assert(
        reg_in(&live, ni + 3, 1) != lv::REG_NONE || reg_in(&live, ni + 4, 1) != lv::REG_NONE,
        "loop params get registers",
    );
}

// `FOLD_CCMP` folds integer and pointer comparisons (`T_PTR`) combined with `or`/`and` into one
// conditional-comparison chain instead of materializing `cset` + `orr` + `cbz`.
@test
fn ptr_icmp_conj_folds_for_ccmp() {
    let mut err = String::new();
    let p = lparse::parse(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig (ptr, ptr, i64) -> i64
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  v4 = inttoptr.ptr v3
  v5 = icmp.ne v0, v4
  v6 = icmp.ne v1, v4
  v7 = or.i8 v5, v6
  br v7, b1, b2
b1:
  v8 = iconst.i64 1
  ret v8
b2:
  v9 = icmp.ne v0, v4
  v10 = icmp.ugt v2, v3
  v11 = and.i8 v9, v10
  br v11, b3, b4
b3:
  v12 = iconst.i64 2
  ret v12
b4:
  ret v3
)",
        &mut err,
    ).unwrap();
    let b = &p.bodies[0];
    let mut live = lv::Live::new();
    live.fold_max = 16;
    live.fold_ops = lv::FOLD_CMP | lv::FOLD_CCMP | lv::FOLD_FJOIN;
    live.run(b);
    // `v7 = or.i8 v5, v6` is inst 4; `v11 = and.i8 v9, v10` is inst 10.
    assert(b.insts[4].op == O_OR && b.insts[10].op == O_AND, "conjunction ops");
    assert_eq(live.conj[4], 2);
    assert(live.pfold[4] && live.pfold[2] && live.pfold[3], "ptr || ptr folds into ccmp chain");
    assert_eq(live.conj[10], 2);
    assert(live.pfold[10] && live.pfold[8] && live.pfold[9], "ptr && int folds into ccmp chain");
}

// A loop-header parameter whose unplaced back-edge step lives across an inner loop avoids the
// register occupied in the inner loop (`back_busy`) so parameter and step coalesce with zero copies.
@test
fn greedy_loop_header_coalesces_across_inner_loop() {
    let mut err = String::new();
    let p = lparse::parse(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  jmp b1(v2)
b1(v3: i64):
  v4 = iconst.i64 1
  v5 = add.i64 v3, v4
  jmp b2(v2)
b2(v6: i64):
  v7 = add.i64 v6, v4
  v8 = icmp.ult v7, v0
  br v8, b2(v7), b3
b3:
  v9 = icmp.ult v5, v1
  br v9, b1(v5), b4
b4:
  ret v5
)",
        &mut err,
    ).unwrap();
    let b = &p.bodies[0];
    let mut live = lv::Live::new();
    live.greedy = true;
    live.run(b);
    let ni = b.insts.len();
    let mut want = Vector::<u8>::new();
    want.resize_default(live.end.len());
    // Outer header param `v3` = ni + 2; step `v5` = inst 3; inner header param `v6` = ni + 3; step `v7` = inst 5.
    assert(b.insts[3].op == O_ADD && b.insts[5].op == O_ADD, "outer and inner steps");
    want[ni + 2] = lv::WANT_SCRATCH;
    want[3] = lv::WANT_SCRATCH;
    want[ni + 3] = lv::WANT_SCRATCH;
    want[5] = lv::WANT_SCRATCH;
    plan(&mut live, b, &want, 0, 3 << 9, 0);
    assert_eq(reg_in(&live, ni + 3, 2), 9);
    assert_eq(reg_in(&live, 5, 2), 9);
    assert_eq(reg_in(&live, ni + 2, 1), 10);
    assert_eq(reg_in(&live, 3, 1), 10);
    assert_eq(reg_in(&live, 3, 3), 10);
}

// In a body with warm calls, a value that lives across only a cold `BLOCK_RARE` call keeps a
// caller-saved register instead of stealing an already-saved CSR pair partner from a value that
// genuinely lives across a warm call.
@test
fn cold_rare_call_preserves_csr_for_warm_call() {
    let mut err = String::new();
    let p = lparse::parse(
        M"(lir ptr 8
sym @warm fn global
sym @cold_fn fn global
sym @f fn global
fn @f
  sig (i64, i64, i64, i8) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i8):
  v4 = add.i64 v0, v1
  v5 = add.i64 v1, v2
  v6 = add.i64 v0, v2
  br v3, b1, b2
b1: cold
  v7 = call.i64 @cold_fn(v0) : (i64) -> i64
  v8 = add.i64 v7, v5
  jmp b3(v8)
b2:
  v9 = add.i64 v5, v5
  v10 = add.i64 v9, v5
  v11 = add.i64 v10, v5
  v12 = call.i64 @warm(v11) : (i64) -> i64
  v13 = add.i64 v12, v4
  v14 = add.i64 v13, v4
  v15 = add.i64 v14, v6
  jmp b3(v15)
b3(v16: i64):
  ret v16
)",
        &mut err,
    ).unwrap();
    let b = &p.bodies[0];
    let mut live = lv::Live::new();
    live.run(b);
    let np = live.order.len();
    // `v4` = inst 0 (heavy, crosses warm call), `v5` = inst 1 (heavier, crosses only cold call b1),
    // `v6` = inst 2 (lighter, crosses warm call). Warm call = inst 10 in b2; cold call = inst 4 in b1.
    assert(b.insts[4].op == O_CALL && b.insts[10].op == O_CALL, "cold and warm calls");
    fill(&mut live.cfirst, np, NONE);
    fill(&mut live.clast, np, NONE);
    live.cfirst[live.pos[2] as usize] = 10;
    live.clast[live.pos[2] as usize] = 10;
    fill(&mut live.rat, np + 1, 0);
    let rb = live.pos[1] as usize;
    live.rcall.push(4);
    for q in rb + 1..np + 1 {
        live.rat[q] = 1;
    }
    let mut want = Vector::<u8>::new();
    want.resize_default(live.end.len());
    want[0] = lv::WANT_CALLEE | lv::WANT_SCRATCH;
    want[1] = lv::WANT_CALLEE | lv::WANT_SCRATCH;
    want[2] = lv::WANT_CALLEE | lv::WANT_SCRATCH;
    // One paired CSR pair (x19, x20) and one caller-saved reg (x9).
    plan_paired(&mut live, b, &want, 3 << 19, 1 << 9, 0, 1 << 19);
    assert_eq(reg_in(&live, 1, 0), 9);
    assert(reg_in(&live, 0, 0) == 19 || reg_in(&live, 0, 0) == 20, "v4 gets CSR");
    assert(reg_in(&live, 2, 0) == 19 || reg_in(&live, 2, 0) == 20, "v6 gets remaining CSR instead of spilling");
    assert(reg_in(&live, 0, 0) != reg_in(&live, 2, 0), "distinct CSRs");
}

// A multi-block loop whose back-edge step is defined in a body block (before the latch) pairs its
// header parameter and step so the parameter takes a preheader-compatible register and the step
// coalesces with zero back-edge copy.
@test
fn greedy_multiblock_loop_step_coalesces_header_param() {
    let mut err = String::new();
    let p = lparse::parse(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = add.i64 v0, v1
  v4 = icmp.ne v3, v2
  br v4, b1(v2, v1), b5
b1(v5: i64, v6: i64):
  v7 = icmp.ult v5, v0
  br v7, b2, b4(v5)
b2:
  v8 = iconst.i64 1
  v9 = sub.i64 v5, v8
  v10 = icmp.ne v9, v2
  br v10, b3, b3
b3:
  v11 = add.i64 v6, v8
  v12 = icmp.ult v11, v0
  br v12, b1(v9, v11), b4(v9)
b4(v13: i64):
  v14 = add.i64 v13, v3
  ret v14
b5:
  ret v3
)",
        &mut err,
    ).unwrap();
    let b = &p.bodies[0];
    let mut live = lv::Live::new();
    live.greedy = true;
    live.three = true;
    live.run(b);
    let ni = b.insts.len();
    let mut want = Vector::<u8>::new();
    fill(&mut want, live.end.len(), lv::WANT_SCRATCH);
    // `v3` = inst 0 (live across b0->b4, takes a register in b0), `v5` = ni + 3 (header param),
    // `v9` = inst 6 (`sub.i64 v5, v8`, defined in b2, passed on back-edge from b3 to b1).
    assert(b.insts[6].op == O_SUB, "step sub in b2");
    plan(&mut live, b, &want, 0, 0xF << 9, 0);
    let rh = reg_in(&live, ni + 3, 1);
    assert(rh != lv::REG_NONE, "header param gets register");
    assert_eq(reg_in(&live, 6, 2), rh);
    assert_eq(reg_in(&live, 6, 3), rh);
}

// When an outer loop header param's unplaced step lives across an inner loop whose scratch cap is
// exhausted (`add_ok` allows only CSRs), the header param coalesces into an already-saved CSR
// (`cused`) rather than picking a scratch register that forces a back-edge copy every iteration.
@test
fn greedy_loop_header_uses_cused_when_inner_loop_fills_scratch() {
    let mut err = String::new();
    let p = lparse::parse(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = add.i64 v0, v1
  jmp b1(v0)
b1(v3: i64):
  v4 = iconst.i64 1
  v5 = add.i64 v3, v2
  v6 = sub.i64 v3, v4
  jmp b2(v5)
b2(v7: i64):
  v8 = add.i64 v7, v2
  v9 = icmp.ult v8, v1
  br v9, b2(v8), b3
b3:
  v10 = icmp.ne v6, v4
  br v10, b1(v6), b4
b4:
  v11 = add.i64 v6, v2
  ret v11
)",
        &mut err,
    ).unwrap();
    let b = &p.bodies[0];
    let mut live = lv::Live::new();
    live.greedy = true;
    live.three = true;
    live.run(b);
    let np = live.order.len();
    let ni = b.insts.len();
    // Force inner loop block `b2` to allow only 1 scratch home (taken by `v7`/`v8`), while a paired
    // CSR (`x19`, `x20`) has `x19` used by `v2` (read inside inner loop `b2`, so placed first) so
    // `x20` is already in `cused`.
    fill(&mut live.scap, np, 4);
    live.scap[live.pos[2] as usize] = 1;
    let mut want = Vector::<u8>::new();
    want.resize_default(live.end.len());
    // `v2` = inst 0, `v3` = ni + 2 (outer param), `v6` = inst 4 (`sub` step), `v7` = ni + 3 (inner param),
    // `v8` = inst 6 (inner step).
    assert(b.insts[4].op == O_SUB && b.insts[6].op == O_ADD, "outer sub and inner add");
    want[0] = lv::WANT_CALLEE;
    want[ni + 2] = lv::WANT_CALLEE | lv::WANT_SCRATCH;
    want[4] = lv::WANT_CALLEE | lv::WANT_SCRATCH;
    want[ni + 3] = lv::WANT_SCRATCH;
    want[6] = lv::WANT_SCRATCH;
    plan_paired(&mut live, b, &want, 3 << 19, 3 << 9, 0, 1 << 19);
    let rh = reg_in(&live, ni + 2, 1);
    assert(rh == 19 || rh == 20, "outer header param takes already-saved CSR");
    assert_eq(reg_in(&live, 4, 1), rh);
    assert_eq(reg_in(&live, 4, 3), rh);
}

// A multi-block loop step that crosses a call inside the loop body (while its header param does not)
// is placed before the header param so both coalesce into one call-safe register with zero copies.
@test
fn greedy_loop_step_crossing_call_coalesces_with_header() {
    let mut err = String::new();
    let p = lparse::parse(
        M"(lir ptr 8
sym @g fn global
sym @f fn global
fn @f
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  jmp b1(v0)
b1(v2: i64):
  v3 = iconst.i64 1
  v4 = add.i64 v2, v3
  jmp b2
b2:
  v5 = call.i64 @g(v1) : (i64) -> i64
  v6 = icmp.ult v4, v5
  br v6, b1(v4), b3
b3:
  ret v4
)",
        &mut err,
    ).unwrap();
    let b = &p.bodies[0];
    let mut live = lv::Live::new();
    live.greedy = true;
    live.three = true;
    live.run(b);
    let np = live.order.len();
    let ni = b.insts.len();
    // Call `v5` is inst 4 in `b2`; `v2` = ni + 2 (header param), `v4` = inst 2 (step).
    assert(b.insts[2].op == O_ADD && b.insts[4].op == O_CALL, "step add and body call");
    fill(&mut live.cfirst, np, NONE);
    fill(&mut live.clast, np, NONE);
    live.cfirst[live.pos[2] as usize] = 4;
    live.clast[live.pos[2] as usize] = 4;
    let mut want = Vector::<u8>::new();
    want.resize_default(live.end.len());
    want[ni + 2] = lv::WANT_CALLEE | lv::WANT_SCRATCH;
    want[2] = lv::WANT_CALLEE | lv::WANT_SCRATCH;
    plan(&mut live, b, &want, 1 << 19, 1 << 9, 0);
    assert_eq(reg_in(&live, 2, 1), 19);
    assert_eq(reg_in(&live, 2, 2), 19);
    assert_eq(reg_in(&live, ni + 2, 1), 19);
}

// ARM64 MIR peepholes:
// 1. `ands rd, rn, #(1<<k); b.eq/b.ne` and `and rd, rn, #(1<<k); cbz/cbnz rd` -> `tbz`/`tbnz`
//    when `rd` is provably dead and the target fits 14-bit range (preserving live `rd` and far targets).
// 2. `tst wR, #0xff; b.eq/b.ne` -> `cbz`/`cbnz` when an earlier instruction proves upper 24 bits zero
//    (and preserving `tst` when upper bits are unknown or clobbered).
@test
fn a64_mir_ands_tbz_and_tst_mask_cbz_peepholes() {
    let mut buf = a64mir::MirBuf::new();
    let mut out = Vector::<u32>::new();
    let mut remap = Vector::<u32>::new();
    let imm_bit0_32 = a64::logical_imm(1, false);
    let imm_bit3_32 = a64::logical_imm(8, false);
    let imm_bit40_64 = a64::logical_imm(1u64 << 40, true);
    let imm_ff_32 = a64::logical_imm(0xFF, false);
    let imm_7f_32 = a64::logical_imm(0x7F, false);

    // 1. `ldrb w0, [x5]; ands w1, w0, #1; b.ne +12; mov w1, #0; ret; mov w1, #2; ret`
    // `w1` is overwritten before any read on both successors -> `tbnz w0, #0`.
    let c1: [u32; 7] = [
        a64::ldst_uimm(a64::M_B, true, 0, 5, 0),
        a64::logic_imm(false, 3, 1, 0, imm_bit0_32),
        a64::bcond(a64::NE, 12),
        a64::movw(false, 2, 1, 0, 0),
        a64::RET,
        a64::movw(false, 2, 1, 2, 0),
        a64::RET,
    ];
    let f1: [u8; 7] = [0, 0, 2, 0, 2, 1, 2];
    remap.resize_default(8);
    buf.fix_tgt.truncate(0);
    assert(a64mir::optimize(&mut buf, c1[0..7], f1[0..7], &mut out, &mut remap), "ands bit0 fused");
    assert_eq(out.len(), 6);
    assert_eq(out[1] & 0xFFF8001F, 0x37000000); // tbnz w0, #0

    // 2. 64-bit `ands x9, x0, #(1<<40); b.eq +8; ret; ret` (`x9` caller-saved dead at ret) -> `tbz x0, #40`.
    let c2: [u32; 4] = [a64::logic_imm(true, 3, 9, 0, imm_bit40_64), a64::bcond(a64::EQ, 8), a64::RET, a64::RET];
    let f2: [u8; 4] = [0, 2, 2, 3];
    remap.resize_default(5);
    assert(a64mir::optimize(&mut buf, c2[0..4], f2[0..4], &mut out, &mut remap), "64-bit ands bit40 fused");
    assert_eq(out.len(), 3);
    assert_eq(out[0] & 0xFFF8001F, 0xB6400000); // tbz x0, #40 (b5=1, b40=8)

    // 3. Negative: `w1` is LIVE on fallthrough (`mov w0, w1`) -> MUST NOT delete `ands`.
    let c3: [u32; 7] = [
        a64::ldst_uimm(a64::M_B, true, 0, 5, 0),
        a64::logic_imm(false, 3, 1, 0, imm_bit0_32),
        a64::bcond(a64::NE, 12),
        a64::mov_reg(false, 0, 1),
        a64::RET,
        a64::movw(false, 2, 1, 2, 0),
        a64::RET,
    ];
    let f3: [u8; 7] = [0, 0, 2, 0, 2, 1, 2];
    remap.resize_default(8);
    assert(!a64mir::optimize(&mut buf, c3[0..7], f3[0..7], &mut out, &mut remap), "live rd keeps ands");

    // 4. `and w9, w0, #8; cbnz w9, +12; mov w0, #1; ret; mov w0, #2; ret` -> `tbnz w0, #3`.
    let c4: [u32; 6] = [
        a64::logic_imm(false, 0, 9, 0, imm_bit3_32),
        a64::cbz(false, true, 9, 12),
        a64::movw(false, 2, 0, 1, 0),
        a64::RET,
        a64::movw(false, 2, 0, 2, 0),
        a64::RET,
    ];
    let f4: [u8; 6] = [0, 2, 0, 2, 1, 2];
    remap.resize_default(7);
    assert(a64mir::optimize(&mut buf, c4[0..6], f4[0..6], &mut out, &mut remap), "and+cbnz fused to tbnz");
    assert_eq(out.len(), 5);
    assert_eq(out[0] & 0xFFF8001F, 0x37180000); // tbnz w0, #3

    // 5. Negative: 14-bit range guard — `b.ne` target > 8000 words away MUST NOT become `tbnz`.
    let c5: [u32; 4] = [
        a64::logic_imm(false, 3, a64::ZR, 0, imm_bit0_32),
        a64::bcond(a64::NE, 9000 * 4),
        a64::RET,
        a64::RET,
    ];
    let f5: [u8; 4] = [0, 2, 2, 3];
    remap.resize_default(5);
    assert(!a64mir::optimize(&mut buf, c5[0..4], f5[0..4], &mut out, &mut remap), "far b.ne stays b.ne");

    // 6. `ldrb w1, [x0]; tst w1, #0xff; b.eq +12; ...` -> `cbz w1`.
    let c6: [u32; 7] = [
        a64::ldst_uimm(a64::M_B, true, 1, 0, 0),
        a64::logic_imm(false, 3, a64::ZR, 1, imm_ff_32),
        a64::bcond(a64::EQ, 12),
        a64::movw(false, 2, 0, 1, 0),
        a64::RET,
        a64::movw(false, 2, 0, 2, 0),
        a64::RET,
    ];
    let f6: [u8; 7] = [0, 0, 2, 0, 2, 1, 2];
    remap.resize_default(8);
    assert(a64mir::optimize(&mut buf, c6[0..7], f6[0..7], &mut out, &mut remap), "ldrb + tst 0xff fused");
    assert_eq(out.len(), 6);
    assert_eq(out[1] & 0xFF00001F, 0x34000001); // cbz w1

    // 7. `uxtb w1, w2; tst w1, #0xff; b.ne +12; ...` -> `cbnz w1`.
    let c7: [u32; 7] = [
        a64::uxt(1, 2, 8),
        a64::logic_imm(false, 3, a64::ZR, 1, imm_ff_32),
        a64::bcond(a64::NE, 12),
        a64::movw(false, 2, 0, 1, 0),
        a64::RET,
        a64::movw(false, 2, 0, 2, 0),
        a64::RET,
    ];
    let f7: [u8; 7] = [0, 0, 2, 0, 2, 1, 2];
    remap.resize_default(8);
    assert(a64mir::optimize(&mut buf, c7[0..7], f7[0..7], &mut out, &mut remap), "uxtb + tst 0xff fused");
    assert_eq(out.len(), 6);
    assert_eq(out[1] & 0xFF00001F, 0x35000001); // cbnz w1

    // 8. `and w1, w2, #0x7f; tst w1, #0xff; b.eq +12; ...` -> `ands w1, w2, #0x7f; b.eq +12` (Case 2 + Case 4).
    let c8: [u32; 7] = [
        a64::logic_imm(false, 0, 1, 2, imm_7f_32),
        a64::logic_imm(false, 3, a64::ZR, 1, imm_ff_32),
        a64::bcond(a64::EQ, 12),
        a64::movw(false, 2, 0, 1, 0),
        a64::RET,
        a64::movw(false, 2, 0, 2, 0),
        a64::RET,
    ];
    let f8: [u8; 7] = [0, 0, 2, 0, 2, 1, 2];
    remap.resize_default(8);
    assert(a64mir::optimize(&mut buf, c8[0..7], f8[0..7], &mut out, &mut remap), "and 0x7f + tst 0xff fused");
    assert_eq(out.len(), 6);
    assert_eq(out[0], a64::logic_imm(false, 3, 1, 2, imm_7f_32)); // ands w1, w2, #0x7f
    assert_eq(out[1] & 0xFF00001F, 0x54000000); // b.eq

    // 9. `cset w1, eq; tst w1, #0xff; b.ne +12; ...` -> `cset w1, eq; b.eq +12` (reuses flags directly).
    let c9: [u32; 7] = [
        a64::cset(false, 1, a64::EQ),
        a64::logic_imm(false, 3, a64::ZR, 1, imm_ff_32),
        a64::bcond(a64::NE, 12),
        a64::movw(false, 2, 0, 1, 0),
        a64::RET,
        a64::movw(false, 2, 0, 2, 0),
        a64::RET,
    ];
    let f9: [u8; 7] = [0, 0, 2, 0, 2, 1, 2];
    remap.resize_default(8);
    assert(a64mir::optimize(&mut buf, c9[0..7], f9[0..7], &mut out, &mut remap), "cset + tst 0xff fused");
    assert_eq(out.len(), 6);
    assert_eq(out[1] & 0xFF00001F, 0x54000000 | a64::EQ); // b.eq

    // 9b. `cset w1, eq; adds w0, w2, #1; tst w1, #0xff; b.ne +12; ...` -> `cbnz w1` (live flag clobber).
    let c9b: [u32; 8] = [
        a64::cset(false, 1, a64::EQ),
        a64::addsub_imm(false, 0, true, 0, 2, 1, false),
        a64::logic_imm(false, 3, a64::ZR, 1, imm_ff_32),
        a64::bcond(a64::NE, 12),
        a64::add_imm(false, 0, 0, 1),
        a64::RET,
        a64::add_imm(false, 0, 0, 2),
        a64::RET,
    ];
    let f9b: [u8; 8] = [0, 0, 0, 2, 0, 2, 1, 2];
    remap.resize_default(9);
    assert(a64mir::optimize(&mut buf, c9b[0..8], f9b[0..8], &mut out, &mut remap), "cset + adds + tst 0xff -> cbnz");
    assert_eq(out.len(), 7);
    assert_eq(out[2] & 0xFF00001F, 0x35000001); // cbnz w1

    // 10. `movz w1, #0x42; tst w1, #0xff; b.eq +12; ...` -> `cbz w1`.
    let c10: [u32; 7] = [
        a64::movw(false, 2, 1, 0x42, 0),
        a64::logic_imm(false, 3, a64::ZR, 1, imm_ff_32),
        a64::bcond(a64::EQ, 12),
        a64::movw(false, 2, 0, 1, 0),
        a64::RET,
        a64::movw(false, 2, 0, 2, 0),
        a64::RET,
    ];
    let f10: [u8; 7] = [0, 0, 2, 0, 2, 1, 2];
    remap.resize_default(8);
    assert(a64mir::optimize(&mut buf, c10[0..7], f10[0..7], &mut out, &mut remap), "movz + tst 0xff fused");
    assert_eq(out.len(), 6);
    assert_eq(out[1] & 0xFF00001F, 0x34000001); // cbz w1

    // 11. Negative: `ldr w1, [x0]; tst w1, #0xff; b.eq +12` (upper 24 bits unknown) -> MUST NOT fuse.
    let c11: [u32; 7] = [
        a64::ldst_uimm(a64::M_W, true, 1, 0, 0),
        a64::logic_imm(false, 3, a64::ZR, 1, imm_ff_32),
        a64::bcond(a64::EQ, 12),
        a64::movw(false, 2, 0, 1, 0),
        a64::RET,
        a64::movw(false, 2, 0, 2, 0),
        a64::RET,
    ];
    let f11: [u8; 7] = [0, 0, 2, 0, 2, 1, 2];
    remap.resize_default(8);
    assert(!a64mir::optimize(&mut buf, c11[0..7], f11[0..7], &mut out, &mut remap), "32-bit ldr keeps tst");

    // 12. Negative: intervening `add w1, w1, #1` clobbers `ldrb` upper-zero guarantee -> MUST NOT fuse.
    let c12: [u32; 8] = [
        a64::ldst_uimm(a64::M_B, true, 1, 0, 0),
        a64::add_imm(false, 1, 1, 1),
        a64::logic_imm(false, 3, a64::ZR, 1, imm_ff_32),
        a64::bcond(a64::EQ, 12),
        a64::movw(false, 2, 0, 1, 0),
        a64::RET,
        a64::movw(false, 2, 0, 2, 0),
        a64::RET,
    ];
    let f12: [u8; 8] = [0, 0, 0, 2, 0, 2, 1, 2];
    remap.resize_default(9);
    assert(!a64mir::optimize(&mut buf, c12[0..8], f12[0..8], &mut out, &mut remap), "clobbered zbits keeps tst");
}

// A loop-header counter decremented in a pre-body tick check (`p_tick -> v_next -> p_tick2 -> p_tick`)
// places the body parameter before the header parameter and single-block step so all three coalesce
// into one register even when the body's hotter values take the lowest scratch register.
@test
fn greedy_tick_step_forward_edge_coalesces_with_body_param() {
    let mut err = String::new();
    let p = lparse::parse(
        M"(lir ptr 8
sym @tick fn global
sym @f fn global
fn @f
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i32 2048
  v3 = iconst.i64 0
  jmp b1(v2, v3)
b1(v4: i32, v5: i64):
  v6 = icmp.ult v5, v0
  br v6, b2, b5
b2:
  v7 = iconst.i32 1
  v8 = sub.i32 v4, v7
  v9 = iconst.i32 0
  v10 = icmp.eq v8, v9
  br v10, b3, b4(v8) odds 1
b3: cold
  v11 = call.i32 @tick() : () -> i32
  jmp b4(v11)
b4(v12: i32):
  v13 = add.i64 v5, v1
  v14 = add.i64 v13, v13
  v15 = add.i64 v14, v13
  v16 = add.i64 v15, v13
  v17 = iconst.i64 1
  v18 = add.i64 v5, v17
  v19 = icmp.ne v16, v0
  br v19, b1(v12, v18), b5
b5:
  ret v5
)",
        &mut err,
    ).unwrap();
    let b = &p.bodies[0];
    let mut live = lv::Live::new();
    live.greedy = true;
    live.three = true;
    live.run(b);
    let ni = b.insts.len();
    // `v4` = ni + 2 (header tick), `v8` = inst 6 (`sub.i32`), `v12` = ni + 4 (body tick), `v13` = inst 12 (hot body val).
    assert(b.insts[6].op == O_SUB && b.insts[12].op == O_ADD, "tick sub and body value");
    let mut want = Vector::<u8>::new();
    want.resize_default(live.end.len());
    want[ni + 2] = lv::WANT_CALLEE | lv::WANT_SCRATCH;
    want[ni + 3] = lv::WANT_CALLEE | lv::WANT_SCRATCH;
    want[ni + 4] = lv::WANT_CALLEE | lv::WANT_SCRATCH;
    want[6] = lv::WANT_CALLEE | lv::WANT_SCRATCH;
    want[12] = lv::WANT_SCRATCH;
    want[17] = lv::WANT_CALLEE | lv::WANT_SCRATCH;
    plan(&mut live, b, &want, 0, 0xF << 9, 0);
    let r_body = reg_in(&live, ni + 4, 4);
    assert(r_body != lv::REG_NONE, "body tick gets register");
    assert_eq(reg_in(&live, ni + 2, 1), r_body);
    assert_eq(reg_in(&live, 6, 2), r_body);
}

// A 4-node loop tick chain (`p_tick -> v_next -> p_tick2 [crosses call] -> p_tick3 [latch] -> p_tick`)
// coalesces all four into the same callee-saved register with zero per-iteration copies, even when
// `p_tick` is also live on the loop exit edge.
@test
fn greedy_tick_chain_across_call_and_latch_coalesces() {
    let mut err = String::new();
    let p = lparse::parse(
        M"(lir ptr 8
sym @tick fn global
sym @g fn global
sym @f fn global
fn @f
  sig (i64, i64) -> i32
b0(v0: i64, v1: i64):
  v2 = iconst.i32 2048
  v3 = iconst.i64 0
  jmp b1(v2, v3)
b1(v4: i32, v5: i64):
  v6 = icmp.ult v5, v0
  br v6, b2, b6(v4)
b2:
  v7 = iconst.i32 1
  v8 = sub.i32 v4, v7
  v9 = iconst.i32 0
  v10 = icmp.eq v8, v9
  br v10, b3, b4(v8) odds 1
b3: cold
  v11 = call.i32 @tick() : () -> i32
  jmp b4(v11)
b4(v12: i32):
  v13 = call.i64 @g(v5) : (i64) -> i64
  v14 = icmp.ne v13, v1
  br v14, b5(v12), b6(v12)
b5(v15: i32):
  v16 = iconst.i64 1
  v17 = add.i64 v5, v16
  jmp b1(v15, v17)
b6(v18: i32):
  ret v18
)",
        &mut err,
    ).unwrap();
    let b = &p.bodies[0];
    let mut live = lv::Live::new();
    live.greedy = true;
    live.three = true;
    live.run(b);
    let np = live.order.len();
    let ni = b.insts.len();
    // `v4` = ni + 2 (header tick), `v8` = inst 6 (sub), `v12` = ni + 4 (body tick), `v13` = inst 12 (call),
    // `v15` = ni + 5 (latch tick).
    assert(b.insts[6].op == O_SUB && b.insts[12].op == O_CALL, "tick sub and body call");
    fill(&mut live.cfirst, np, NONE);
    fill(&mut live.clast, np, NONE);
    live.cfirst[live.pos[4] as usize] = 12;
    live.clast[live.pos[4] as usize] = 12;
    let mut want = Vector::<u8>::new();
    want.resize_default(live.end.len());
    want[ni + 2] = lv::WANT_CALLEE | lv::WANT_SCRATCH;
    want[ni + 3] = lv::WANT_CALLEE | lv::WANT_SCRATCH;
    want[ni + 4] = lv::WANT_CALLEE | lv::WANT_SCRATCH;
    want[ni + 5] = lv::WANT_CALLEE | lv::WANT_SCRATCH;
    want[6] = lv::WANT_CALLEE | lv::WANT_SCRATCH;
    want[16] = lv::WANT_CALLEE | lv::WANT_SCRATCH;
    plan(&mut live, b, &want, 3 << 19, 3 << 9, 0);
    let r = reg_in(&live, ni + 4, 4);
    assert(r == 19 || r == 20, "body tick crosses call so takes CSR");
    assert_eq(reg_in(&live, ni + 5, 5), r);
    assert_eq(reg_in(&live, ni + 2, 1), r);
    assert_eq(reg_in(&live, 6, 2), r);
}

// A multi-instruction loop-invariant `WANT_REMAT` constant keeps a partial register segment in its
// outer loop even when a nested inner loop fills all registers (`all == 0`, `any != 0`), with
// `seg_mem == true` so outside the segment it rematerializes without a stack slot.
@test
fn greedy_remat_const_gets_partial_loop_segment_when_inner_blocks_all() {
    let mut err = String::new();
    let p = lparse::parse(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 1311768467463790320
  v3 = iconst.i64 0
  jmp b1(v3)
b1(v4: i64):
  v5 = lshr.i64 v2, v4
  v6 = iconst.i64 1
  v7 = and.i64 v5, v6
  v8 = icmp.ne v7, v3
  br v8, b2, b4
b2:
  jmp b3(v3)
b3(v9: i64):
  v10 = add.i64 v9, v6
  v11 = icmp.ult v10, v1
  br v11, b3(v10), b4
b4:
  v12 = add.i64 v4, v6
  v13 = icmp.ult v12, v0
  br v13, b1(v12), b5
b5:
  ret v12
)",
        &mut err,
    ).unwrap();
    let b = &p.bodies[0];
    let mut live = lv::Live::new();
    live.greedy = true;
    live.three = true;
    live.run(b);
    let np = live.order.len();
    let ni = b.insts.len();
    // `v2` = inst 0 (64-bit loop-invariant constant), `v4` = ni + 2 (outer param), `v9` = ni + 3 (inner param),
    // `v10` = inst 9 (inner step). Inner loop `b3` fills the only CSR (`v4` in `x19`) and only scratch reg
    // (`v9`/`v10` in `x9`), so `all == 0` for `v2` while `x9` is free across `b0`, `b1`, `b4`.
    assert(b.insts[0].op == O_ICONST && b.insts[9].op == O_ADD, "wide constant and inner step");
    fill(&mut live.scap, np, 2);
    live.scap[live.pos[3] as usize] = 1;
    let mut want = Vector::<u8>::new();
    want.resize_default(live.end.len());
    want[0] = lv::WANT_CALLEE | lv::WANT_SCRATCH | lv::WANT_REMAT;
    want[ni + 2] = lv::WANT_CALLEE;
    want[ni + 3] = lv::WANT_SCRATCH;
    want[9] = lv::WANT_SCRATCH;
    want[12] = lv::WANT_CALLEE;
    plan(&mut live, b, &want, 1 << 19, 1 << 9, 0);
    assert_eq(reg_in(&live, 0, 1), 9);
    assert_eq(reg_in(&live, 0, 3), lv::REG_NONE);
    assert(live.seg_mem[0], "partial remat segment marks seg_mem");
    assert_eq(reg_in(&live, ni + 3, 3), 9);
}

// Under tight register pressure where a hotter non-remat loop value needs the only register, a
// `WANT_REMAT` constant falls back cleanly to rematerialization instead of evicting the real value.
@test
fn greedy_remat_const_falls_back_under_pressure() {
    let mut err = String::new();
    let p = lparse::parse(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 1311768467463790320
  v3 = add.i64 v0, v1
  v4 = iconst.i64 0
  jmp b1(v4)
b1(v5: i64):
  v6 = add.i64 v5, v3
  v7 = add.i64 v6, v3
  v8 = add.i64 v7, v3
  v9 = lshr.i64 v2, v8
  v10 = iconst.i64 1
  v11 = add.i64 v5, v10
  v12 = icmp.ult v11, v9
  br v12, b1(v11), b2
b2:
  ret v3
)",
        &mut err,
    ).unwrap();
    let b = &p.bodies[0];
    let mut live = lv::Live::new();
    live.greedy = true;
    live.three = true;
    live.run(b);
    // `v2` = inst 0 (remat const), `v3` = inst 1 (hot non-remat value read 3x in loop). Only 1 register `x9`.
    assert(b.insts[0].op == O_ICONST && b.insts[1].op == O_ADD, "const and hot value");
    let mut want = Vector::<u8>::new();
    want.resize_default(live.end.len());
    want[0] = lv::WANT_SCRATCH | lv::WANT_REMAT;
    want[1] = lv::WANT_SCRATCH;
    plan(&mut live, b, &want, 0, 1 << 9, 0);
    assert_eq(reg_in(&live, 1, 1), 9);
    assert_eq(reg_in(&live, 0, 1), lv::REG_NONE);
}

// In a shrink-wrapped body (`after` false in `b0`, true in loop `b1`), a `WANT_REMAT` constant
// defined in `b0` gets a framed callee-saved segment inside `after` when `all == 0`, stays out of
// `b0`, and never triggers `homeless`.
@test
fn shrink_wrap_remat_const_not_homeless_and_framed() {
    let mut err = String::new();
    let p = lparse::parse(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1311768467463790320
  v2 = iconst.i64 0
  v3 = icmp.eq v0, v2
  br v3, b2, b1(v2)
b1(v4: i64):
  v5 = lshr.i64 v1, v4
  v6 = iconst.i64 1
  v7 = add.i64 v4, v6
  v8 = icmp.ult v7, v0
  br v8, b1(v7), b3(v5)
b2:
  ret v2
b3(v9: i64):
  ret v9
)",
        &mut err,
    ).unwrap();
    let b = &p.bodies[0];
    let mut live = lv::Live::new();
    live.greedy = true;
    live.three = true;
    let mut framed = Vector::<bool>::new();
    framed.resize_default(b.blocks.len());
    framed[1] = true;
    framed[3] = true;
    live.run(b);
    live.set_after(b, &framed);
    live.run(b);
    // `v1` = inst 0 (`O_ICONST` in unframed `b0`, used in framed loop `b1`). Only CSR `x19` exists (`all == 0`,
    // `any == 1 << 19` in `b1` alone).
    assert(b.insts[0].op == O_ICONST, "wide constant in b0");
    let mut want = Vector::<u8>::new();
    want.resize_default(live.end.len());
    want[0] = lv::WANT_CALLEE | lv::WANT_SCRATCH | lv::WANT_REMAT;
    plan(&mut live, b, &want, 1 << 19, 0, 0);
    assert(!live.homeless(&want), "remat constant is never homeless");
    assert_eq(reg_in(&live, 0, 0), lv::REG_NONE);
    assert_eq(reg_in(&live, 0, 1), 19);
    let s = live.seg_of(0, live.pos[1]);
    assert(s != NONE && live.seg_framed(s), "callee-saved segment stays strictly inside after");
}

// Multi-use `O_PTRADD` folding under `FOLD_XIDX`: folds a scaled-index `ptradd` with 2..=4 matching
// load/store uses across blocks when base and index are shared, and refuses when a non-mem use exists.
@test
fn fold_xidx_multi_use_ptradd_same_and_cross_block() {
    let mut err = String::new();
    let p = lparse::parse(
        M"(lir ptr 8
sym @f fn global
fn @f
  sig (ptr, i32, i64) -> i64
b0(v0: ptr, v1: i32, v2: i64):
  v3 = zext.i64 v1
  v4 = ptradd v0, v3 * 8
  v5 = load.i64 v4 align 3
  v6 = iconst.i64 0
  v7 = icmp.ne v5, v6
  br v7, b1, b2
b1:
  store v2, v4 align 3
  ret v5
b2:
  ret v6
)",
        &mut err,
    ).unwrap();
    let b = &p.bodies[0];
    let mut live = lv::Live::new();
    live.fold_max = 8;
    live.fold_ops = lv::FOLD_XIDX;
    live.run(b);
    assert(live.pfold[0], "zext folded into multi-use ptradd");
    assert(live.pfold[1], "multi-use ptradd folded");
    assert(live.fold[2], "load folds multi-use ptradd");
    assert(live.fold[6], "cross-block store folds multi-use ptradd");

    let p2 = lparse::parse(
        M"(lir ptr 8
sym @g fn global
fn @g
  sig (ptr, i32, i64) -> ptr
b0(v0: ptr, v1: i32, v2: i64):
  v3 = zext.i64 v1
  v4 = ptradd v0, v3 * 8
  store v2, v4 align 3
  ret v4
)",
        &mut err,
    ).unwrap();
    let b2 = &p2.bodies[0];
    let mut live2 = lv::Live::new();
    live2.fold_max = 8;
    live2.fold_ops = lv::FOLD_XIDX;
    live2.run(b2);
    assert(!live2.pfold[1], "ptradd returned as value must not fold");
    assert(!live2.fold[2], "store must not fold when ptradd escapes");
}

// Round 7 ARM64 MIR peepholes: `MO_CSEL` zbits, cross-fallthrough `pass3_segment` forwarding/CSE,
// `cset -> orr/and -> cbz/cbnz` `ccmp` fusion with `PF_NORET`, and `fix_tgt` distance in `tbz_fits`.
@test
fn a64_mir_round7_peepholes() {
    let mut buf = a64mir::MirBuf::new();
    let mut out = Vector::<u32>::new();
    let mut remap = Vector::<u32>::new();
    let imm_ff = a64::logical_imm(0xFF, false);
    let imm_1 = a64::logical_imm(1, false);

    // 1. `ldrb w1, [x5]; ldrb w2, [x6]; cmp w0, #0; csel w3, w1, w2, ne; tst w3, #0xff; b.ne +8; ret; ret`
    // Both `csel` operands have zbits == 8 -> `tst w3, #0xff; b.ne` fuses to `cbnz w3`.
    let c1: [u32; 8] = [
        a64::ldst_uimm(a64::M_B, true, 1, 5, 0),
        a64::ldst_uimm(a64::M_B, true, 2, 6, 0),
        a64::cmp_imm(false, 0, 0),
        a64::csel(false, 0, 0, 3, 1, 2, a64::NE),
        a64::logic_imm(false, 3, a64::ZR, 3, imm_ff),
        a64::bcond(a64::NE, 8),
        a64::RET,
        a64::RET,
    ];
    let f1: [u8; 8] = [0, 0, 0, 0, 0, 2, 2, 3];
    remap.resize_default(9);
    buf.fix_tgt.truncate(0);
    assert(a64mir::optimize(&mut buf, c1[0..8], f1[0..8], &mut out, &mut remap), "csel zbits fuses tst #0xff");
    assert_eq(out.len(), 7);
    assert_eq(out[4] & 0xFF00001F, 0x35000003); // cbnz w3

    // 2. Cross-fallthrough `pass3_segment` store-to-load forwarding across a non-target `b.hs`:
    // `str x11, [sp, #0x10]; cmp w9, #10; b.hs +12; ldr x2, [sp, #0x10]; mov x0, x2; ret; ret`
    // -> `ldr x2, [sp, #0x10]` forwards from `x11` (and `mov x0, x2` simplifies to `mov x0, x11`).
    let c2: [u32; 7] = [
        a64::ldst_uimm(a64::M_X, false, 11, a64::SP, 16),
        a64::cmp_imm(false, 9, 10),
        a64::bcond(a64::HS, 16),
        a64::ldst_uimm(a64::M_X, true, 2, a64::SP, 16),
        a64::mov_reg(true, 0, 2),
        a64::RET,
        a64::RET,
    ];
    let f2: [u8; 7] = [0, 0, 2, 0, 0, 2, 3];
    remap.resize_default(8);
    buf.fix_tgt.truncate(0);
    buf.dead_at_ret = 0x3FFFEu64;
    assert(a64mir::optimize(&mut buf, c2[0..7], f2[0..7], &mut out, &mut remap), "cross-branch st-to-ld fwd");
    assert_eq(out[3], a64::mov_reg(true, 0, 11));

    // 3. `cset w2, hi; orr w4, w0, w2; cbnz w4, +8; mov w0, #1; ret; brk #1` (PF_NORET = 32 on target)
    // -> `ccmp w0, #0, #0, ls; b.ne +8`, deleting `cset`.
    let c3: [u32; 6] = [
        a64::cset(false, 2, a64::HI),
        0x2A020004u32, // orr w4, w0, w2
        a64::cbz(false, true, 4, 12),
        a64::movw(false, 2, 0, 1, 0),
        a64::RET,
        0xD4200020u32, // brk #1
    ];
    let f3: [u8; 6] = [0, 0, 2, 0, 2, 35]; // 1 | 2 | 32 (target + pin + noret)
    remap.resize_default(7);
    buf.fix_tgt.truncate(0);
    assert(a64mir::optimize(&mut buf, c3[0..6], f3[0..6], &mut out, &mut remap), "cset+orr+cbnz -> ccmp+b.ne");
    assert_eq(out.len(), 5);
    assert_eq(out[0], a64::ccmp(false, false, true, 0, 0, 0, a64::LS));
    assert_eq(out[1] & 0xFF00001F, 0x54000001); // b.ne

    // 4. Negative: `cset w2, hi; and w4, w0, w2; cbnz w4, +12; ...` with unknown `w0` MUST NOT use `ccmp`.
    let c4: [u32; 6] = [
        a64::cset(false, 2, a64::HI),
        0x0A020004u32, // and w4, w0, w2
        a64::cbz(false, true, 4, 12),
        a64::movw(false, 2, 0, 1, 0),
        a64::RET,
        0xD4200020u32,
    ];
    let f4: [u8; 6] = [0, 0, 2, 0, 2, 35];
    remap.resize_default(7);
    buf.fix_tgt.truncate(0);
    let _ = a64mir::optimize(&mut buf, c4[0..6], f4[0..6], &mut out, &mut remap);
    // `cset` must stay because `w0` could be 2 (even, non-zero -> `2 & 1 == 0`, whereas `w0 != 0`).
    assert_eq(out[0], c4[0]);

    // 5. Positive: `and w0, w5, #1; cset w2, hi; and w4, w0, w2; cbnz w4, +12` (zbits(w0) == 1) -> `ccmp w0, #0, #4, hi`.
    let c5: [u32; 7] = [
        a64::logic_imm(false, 0, 0, 5, imm_1),
        a64::cset(false, 2, a64::HI),
        0x0A020004u32, // and w4, w0, w2
        a64::cbz(false, true, 4, 12),
        a64::movw(false, 2, 0, 1, 0),
        a64::RET,
        0xD4200020u32,
    ];
    let f5: [u8; 7] = [0, 0, 0, 2, 0, 2, 35];
    remap.resize_default(8);
    buf.fix_tgt.truncate(0);
    assert(a64mir::optimize(&mut buf, c5[0..7], f5[0..7], &mut out, &mut remap), "zbits==1 cset+and+cbnz -> ccmp");
    assert_eq(out.len(), 6);
    assert_eq(out[1], a64::ccmp(false, false, true, 0, 0, 4, a64::HI));

    // 6. Negative 2B8: `cset w2, eq; cmp w13, #1; csinc w9, w2, wzr, ne; strb w2, [sp, #0x30]; cbnz w9, +12`
    // MUST NOT delete `cset w2, eq`, because `strb w2` between `csinc` and `cbnz` reads `w2`.
    let c6: [u32; 9] = [
        a64::cmp_imm(false, 13, 8),
        a64::cset(false, 2, a64::EQ),
        a64::cmp_imm(false, 13, 1),
        a64::csel(false, 0, 1, 9, 2, a64::ZR, a64::NE),
        0x3900C3E2u32, // strb w2, [sp, #0x30]
        a64::cbz(false, true, 9, 12),
        a64::movw(false, 2, 0, 1, 0),
        a64::RET,
        0xD4200020u32,
    ];
    let f6: [u8; 9] = [0, 0, 0, 0, 0, 2, 0, 2, 35];
    remap.resize_default(10);
    buf.fix_tgt.truncate(0);
    let _ = a64mir::optimize(&mut buf, c6[0..9], f6[0..9], &mut out, &mut remap);
    let mut has_cset_w2 = false;
    for k in 0..out.len() {
        if out[k] == a64::cset(false, 2, a64::EQ) {
            has_cset_w2 = true;
        }
    }
    assert(has_cset_w2, "2B8 must keep cset when r_arm is read before cbz/cbnz");

    // 7. Positive 2B8 (non-w0 r_arm): without the read of `w2`, fuses to `cmp w13, #8; ccmp w13, #1, #4, ne; b.eq`.
    let c7: [u32; 8] = [
        a64::cmp_imm(false, 13, 8),
        a64::cset(false, 2, a64::EQ),
        a64::cmp_imm(false, 13, 1),
        a64::csel(false, 0, 1, 9, 2, a64::ZR, a64::NE),
        a64::cbz(false, true, 9, 12),
        a64::movw(false, 2, 0, 1, 0),
        a64::RET,
        0xD4200020u32,
    ];
    let f7: [u8; 8] = [0, 0, 0, 0, 2, 0, 2, 35];
    remap.resize_default(9);
    buf.fix_tgt.truncate(0);
    assert(a64mir::optimize(&mut buf, c7[0..8], f7[0..8], &mut out, &mut remap), "2B8 fuses dead non-w0 cset");
    assert_eq(out.len(), 6);
    assert_eq(out[1], a64::ccmp(false, false, true, 13, 1, 4, a64::NE));
    assert_eq(out[2] & 0xFF00001F, 0x54000000); // b.eq
}
