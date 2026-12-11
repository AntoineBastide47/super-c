// Post-pass codegen verifier tests (`codegen::verify` and `codegen::place::resolve_moves`):
// exercises live-range non-interference, cross-block continuity, stack-slot alignment/non-overlap
// (single-block and multi-block coloring), and parallel-move conflict detection.
import lir::ir as *;
import lir::parse as lparse;
import lir::verify as lver;
import codegen::live as lv;
import codegen::place as pl;
import codegen::structure as st;
import codegen::verify as cgv;

fn parsed_body(text: str, sym: str) (Package, usize) {
    let mut err = String::new();
    let q = lparse::parse(text, &mut err);
    assert(q.is_some(), err.as_str());
    let p = q.unwrap();
    let mut v = lver::Verifier::new();
    for i in 0..p.syms.len() {
        let s = p.syms[i];
        if s.def != NONE && s.kind == SK_FUNC {
            assert(v.check(&p, p.spell(s.name), &p.bodies[s.def as usize]), v.err.as_str());
        }
    }
    let idx = p.syms[p.find_symbol(sym) as usize].def as usize;
    return (p, idx);
}

const fn default_sets() lv::Sets {
    return lv::Sets {
        xc: 0x0FF00000u64, // regs 20..27 (callee-saved)
        xs: 0x0000FE00u64, // regs 9..15 (caller-saved)
        xw: 0,
        vc: 0,
        vs: 0,
        xa: 0,
        vu: 0,
        first: 0,
        pair: 0,
    };
}

const fn default_caps() lv::Caps {
    return lv::Caps { xc: 8, xs: 7, xj: 15, vc: 0, vs: 0, vj: 0, vu: 0 };
}

@test
fn verify_reg_plan_accepts_valid_loop_and_rejects_injected_defects() {
    let src = M"(lir ptr 8
sym @sum fn global
fn @sum
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  jmp b1(v2, v0)
b1(v3: i64, v4: i64):
  v5 = icmp.ult v4, v1
  br v5, b2, b3
b2:
  v6 = add.i64 v3, v4
  v7 = iconst.i64 1
  v8 = add.i64 v4, v7
  jmp b1(v6, v8)
b3:
  ret v3
)";
    let (p, idx) = parsed_body(src, "sum");
    let b = &p.bodies[idx];
    let mut live = lv::Live::new();
    live.run(b);
    let n = live.end.len();
    let mut want = Vector::<u8>::new();
    fill(&mut want, n, lv::WANT_CALLEE | lv::WANT_SCRATCH);
    let arr = Vector::<u64>::new();
    let sets = default_sets();
    live.assign(b, &want, default_caps(), sets, &arr, 0);
    assert(live.seg_x.len() >= 2, "expected multiple allocated segments");
    assert_eq(cgv::verify_reg_plan(b, &live, sets), "");

    // Inject register interference: force two segments active in the loop header to share a register
    // (keeping `bmask` consistent across `seg_b`'s blocks so interference itself is tested).
    let q = live.pos[1] as usize;
    let s0 = live.sin_at[q] as usize;
    let s1 = live.sin_at[q + 1] as usize;
    assert(s1 - s0 >= 2, "expected at least two segments live in loop header");
    let seg_a = live.sin[s0] as usize;
    let seg_b = live.sin[s0 + 1] as usize;
    let saved_r = live.seg_r[seg_b];
    live.seg_r[seg_b] = live.seg_r[seg_a];
    for qq in live.seg_a[seg_b]..live.seg_b[seg_b] + 1 {
        live.bmask[qq as usize] |= 1u64 << live.seg_r[seg_a] as u64;
    }
    assert_eq(cgv::verify_reg_plan(b, &live, sets), "reg-interference");
    live.seg_r[seg_b] = saved_r;

    // Inject invalid register outside allowed sets.
    live.seg_r[seg_a] = 0;
    assert_eq(cgv::verify_reg_plan(b, &live, sets), "seg-reg-invalid");
    live.seg_r[seg_a] = live.seg_r[seg_b];
    // Restore valid reg for seg_a by re-running assign.
    live.assign(b, &want, default_caps(), sets, &arr, 0);
    assert_eq(cgv::verify_reg_plan(b, &live, sets), "");

    // Inject missing bmask bit.
    let saved_bm = live.bmask[q];
    live.bmask[q] = 0;
    assert_eq(cgv::verify_reg_plan(b, &live, sets), "bmask-missing-reg");
    live.bmask[q] = saved_bm;
    assert_eq(cgv::verify_reg_plan(b, &live, sets), "");

    // Inject duplicate value in the same block.
    let saved_x = live.seg_x[seg_b];
    live.seg_x[seg_b] = live.seg_x[seg_a];
    assert_eq(cgv::verify_reg_plan(b, &live, sets), "dup-value-in-block");
    live.seg_x[seg_b] = saved_x;
    assert_eq(cgv::verify_reg_plan(b, &live, sets), "");
}

@test
fn verify_slot_layout_accepts_and_rejects_single_and_multi_block_coloring() {
    // Single-block disjoint slots (s0 written+read before s1 written+read) share stack bytes.
    let single_src = M"(lir ptr 8
sym @single fn global
fn @single
  sig (i64) -> i64
  slot s0 size 8 align 3
  slot s1 size 8 align 3
b0(v0: i64):
  v1 = slotaddr s0
  store v0, v1 align 3
  v2 = load.i64 v1 align 3
  v3 = slotaddr s1
  store v2, v3 align 3
  v4 = load.i64 v3 align 3
  ret v4
)";
    let (p1, idx1) = parsed_body(single_src, "single");
    let b1 = &p1.bodies[idx1];
    let mut l1 = lv::Live::new();
    l1.run(b1);
    fill(&mut l1.slot_al, b1.slots.len(), 8);
    let mut off1 = Vector::<u32>::new();
    let top1 = l1.place_slots(&p1, b1, 16, &mut off1);
    assert_eq(cgv::verify_slot_layout(b1, &l1, 16, top1, &off1), "");

    // Misalign slot 0.
    let saved0 = off1[0];
    off1[0] = 17;
    assert_eq(cgv::verify_slot_layout(b1, &l1, 16, top1, &off1), "slot-align-or-bounds");
    off1[0] = saved0;

    // Force slot 0 to look escaped while overlapping slot 1.
    assert_eq(off1[0], off1[1]);
    l1.spans.esc[0] = true;
    assert_eq(cgv::verify_slot_layout(b1, &l1, 16, top1, &off1), "slot-overlap-dedicated");
    l1.spans.esc[0] = false;
    assert_eq(cgv::verify_slot_layout(b1, &l1, 16, top1, &off1), "");

    // Multi-block slot coloring: s0 lives across b0 -> b1, s1 lives only in b2; s0 and s1 may share,
    // while s2 lives across b0 -> b1 -> b2 and interferes with both.
    let multi_src = M"(lir ptr 8
sym @multi fn global
fn @multi
  sig (i8, i64) -> i64
  slot s0 size 8 align 3
  slot s1 size 8 align 3
  slot s2 size 8 align 3
b0(v0: i8, v1: i64):
  v2 = slotaddr s0
  store v1, v2 align 3
  v3 = slotaddr s2
  store v1, v3 align 3
  br v0, b1, b2
b1:
  v4 = load.i64 v2 align 3
  jmp b2
b2:
  v5 = slotaddr s1
  store v1, v5 align 3
  v6 = load.i64 v5 align 3
  v7 = load.i64 v3 align 3
  v8 = add.i64 v6, v7
  ret v8
)";
    let (p2, idx2) = parsed_body(multi_src, "multi");
    let b2 = &p2.bodies[idx2];
    let mut l2 = lv::Live::new();
    l2.run(b2);
    fill(&mut l2.slot_al, b2.slots.len(), 8);
    let mut off2 = Vector::<u32>::new();
    let top2 = l2.place_slots(&p2, b2, 0, &mut off2);
    assert(l2.spans.multi_colored, "expected multi-block coloring path");
    assert_eq(cgv::verify_slot_layout(b2, &l2, 0, top2, &off2), "");

    // Inject overlap between s2 and s0 (both live-out of b0), then isolate s0 to trigger in-block
    // overlap between s2 (live-in to b2) and s1 (touched in b2).
    let saved2 = off2[2];
    let saved0_2 = off2[0];
    off2[2] = off2[0];
    assert_eq(cgv::verify_slot_layout(b2, &l2, 0, top2, &off2), "slot-overlap-live-out");
    off2[0] = top2;
    off2[2] = off2[1];
    assert_eq(cgv::verify_slot_layout(b2, &l2, 0, top2 + 8, &off2), "slot-overlap-in-block");
    off2[0] = saved0_2;
    off2[2] = saved2;
    assert_eq(cgv::verify_slot_layout(b2, &l2, 0, top2, &off2), "");
}

@test
fn moves_conflict_detects_reg_base_and_mem_overlap() {
    assert(pl::moves_conflict(pl::lc_reg(3), 8, pl::lc_reg(3), 8), "same reg");
    assert(!pl::moves_conflict(pl::lc_reg(3), 8, pl::lc_reg(4), 8), "distinct reg");
    assert(pl::moves_conflict(pl::lc_reg(29), 8, pl::lc_mem(29, 16), 8), "reg overwrites mem base");
    assert(pl::moves_conflict(pl::lc_mem(31, 8), 8, pl::lc_mem(31, 12), 8), "overlapping mem");
    assert(!pl::moves_conflict(pl::lc_mem(31, 8), 8, pl::lc_mem(31, 16), 8), "adjacent mem");
    assert(!pl::moves_conflict(pl::lc_mem(31, 8), 8, pl::lc_mem(29, 8), 8), "different base reg");
}

@test
fn verify_shape_accepts_reducible_cfg_and_rejects_corrupted_idom() {
    let src = M"(lir ptr 8
sym @loop_fn fn global
fn @loop_fn
  sig (i64) -> i64
b0(v0: i64):
  jmp b1(v0)
b1(v1: i64):
  v2 = iconst.i64 0
  v3 = icmp.ugt v1, v2
  br v3, b2, b3
b2:
  v4 = iconst.i64 1
  v5 = sub.i64 v1, v4
  jmp b1(v5)
b3:
  ret v1
)";
    let (p, idx) = parsed_body(src, "loop_fn");
    let b = &p.bodies[idx];
    let mut live = lv::Live::new();
    live.run(b);
    let mut sh = st::Shape::new();
    sh.run(b, &live);
    assert_eq(sh.verify_shape(b, &live), "");

    // Corrupt idom to test both RPO-order violation and dominance-equation violation.
    let (hi_b, lo_b) = if sh.rpo[2] > sh.rpo[3] {
        (2usize, 3usize)
    } else {
        (3usize, 2usize)
    };
    let saved_lo = sh.idom[lo_b];
    sh.idom[lo_b] = hi_b as u32;
    assert_eq(sh.verify_shape(b, &live), "shape-idom-order");
    sh.idom[lo_b] = saved_lo;
    let saved_hi = sh.idom[hi_b];
    sh.idom[hi_b] = lo_b as u32;
    assert_eq(sh.verify_shape(b, &live), "shape-idom-pred");
    sh.idom[hi_b] = saved_hi;
    assert_eq(sh.verify_shape(b, &live), "");
}

@test
fn live_in_pos_matches_exact_cfg_liveness_across_sibling_branches() {
    let src = M"(lir ptr 8
sym @sib fn global
fn @sib
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = add.i64 v0, v1
  v3 = iconst.i64 0
  v4 = icmp.eq v0, v3
  br v4, b1, b2
b1:
  v5 = iconst.i64 7
  ret v5
b2:
  v6 = mul.i64 v2, v1
  ret v6
)";
    let (p, idx) = parsed_body(src, "sib");
    let b = &p.bodies[idx];
    let mut live = lv::Live::new();
    live.run(b);
    let mut want = Vector::<u8>::new();
    want.resize_default(live.end.len());
    want[0] = lv::WANT_CALLEE | lv::WANT_SCRATCH;
    let mut arr = Vector::<u64>::new();
    arr.resize_default(b.blocks[0].param_len as usize + 1);
    let sets = lv::Sets { xc: 1u64 << 19, xs: 1u64 << 9, xw: 0, vc: 0, vs: 0, xa: 0, vu: 0, first: 0, pair: 0 };
    live.assign(b, &want, lv::Caps { xc: 1, xs: 1, xj: 2, vc: 0, vs: 0, vj: 0, vu: 0 }, sets, &arr, 0);
    // `v2` (index 0) is live into `b2` and dead into sibling `b1`.
    let p1 = live.pos[1];
    let p2 = live.pos[2];
    assert(!live.live_in_pos(0, p1), "v2 is dead in sibling branch b1");
    assert(live.live_in_pos(0, p2), "v2 is live in reading branch b2");
    assert_eq(live.live_in_pos(0, p1), live.live_in(b, 0, 1));
    assert_eq(live.live_in_pos(0, p2), live.live_in(b, 0, 2));
}

@test
fn plan_seg_sink_sinks_cold_exit_store_and_passes_verifier() {
    let src = M"(lir ptr 8
sym @cold_callee fn global ext
sym @sink_fn fn global
fn @sink_fn
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = add.i64 v0, v1
  v3 = iconst.i64 0
  v4 = icmp.eq v0, v3
  br v4, b3, b1(v3, v0)
b1(v5: i64, v6: i64):
  v7 = add.i64 v5, v2
  v8 = iconst.i64 1
  v9 = sub.i64 v6, v8
  v10 = icmp.ugt v9, v3
  br v10, b1(v7, v9), b2(v7)
b2(v11: i64):
  ret v11
b3: cold
  call @cold_callee() : () -> void
  v12 = add.i64 v2, v0
  ret v12
)";
    let (p, idx) = parsed_body(src, "sink_fn");
    let b = &p.bodies[idx];
    let mut live = lv::Live::new();
    live.run(b);
    let np = live.order.len();
    live.cfirst.resize_default(np);
    live.clast.resize_default(np);
    for q in 0..np {
        live.cfirst[q] = lv::NONE;
        live.clast[q] = lv::NONE;
    }
    let pb3 = live.pos[3] as usize;
    live.cfirst[pb3] = b.blocks[3].start;
    live.clast[pb3] = b.blocks[3].start;
    let mut want = Vector::<u8>::new();
    want.resize_default(live.end.len());
    want[0] = lv::WANT_SCRATCH;
    let mut arr = Vector::<u64>::new();
    arr.resize_default(b.blocks[0].param_len as usize + 1);
    let sets = lv::Sets { xc: 0, xs: 1u64 << 9, xw: 0, vc: 0, vs: 0, xa: 0, vu: 0, first: 0, pair: 0 };
    live.assign(b, &want, lv::Caps { xc: 0, xs: 1, xj: 1, vc: 0, vs: 0, vj: 0, vu: 0 }, sets, &arr, 0);
    assert(live.seg_val(0), "v2 gets a partial scratch segment over b0 and b1 loop");
    assert(live.seg_mem[0], "v2 needs a stack home for the cold call block b3");
    assert(live.seg_sink_at(0), "v2 sinks its stack store onto the cold b0->b3 exit edge");
    assert(live.sunk_s.len() > 0, "cold exit edge carries sunk store");
    assert_eq(cgv::verify_reg_plan(b, &live, sets), "");
}
