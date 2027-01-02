// Unit tests for ARM64 virtual-register MIR (`target::a64vmir`), `greedy_ra` 64-reg allocation,
// `apply_ra`, `post_ra_opt`, and AArch64 word emission (`target::a64vmir_emit`).
import lir::ir as *;
import lir::parse as lparse;
import codegen::obj as ob;
import codegen::place as place;
import target::a64 as a;
import target::a64gen as a64gen;
import target::a64mir as a64mir;
import target::a64vmir as m;
import target::a64vmir_emit as aemit;
import codegen::greedy_ra as gra;

fn default_a64_cfg(apple: bool) m::MirCfg {
    let mut cpu = Package::new(8).cpu;
    cpu.vector = 16;
    cpu.lse = true;
    return m::MirCfg {
        sym: 0,
        apple: apple,
        elf: !apple,
        pm: false,
        cold_fn: false,
        frameless: true,
        sp_args: false,
        sc_wide_self: false,
        cpu: cpu,
        max_align: 16,
        out_size: 0,
        tail_ok: false,
        opt_tail: true,
        far: false,
        wide_jt: false,
        verify: true,
        dit_on: false,
        va_save: NONE,
    };
}

@test
fn a64vmir_post_ra_opt_diamond_cse_and_dead_spill_store() {
    // Diamond CFG: b0 loads a 64-bit constant into x1 and spills x1 -> slot 0, branches to b1/b2;
    // b3 re-materializes the same 64-bit constant into x2 (must become `AI_COPY x2, x1`), and
    // slot 0 is never reloaded anywhere (its spill store must be eliminated by Pass 2).
    let mut mf = m::MirFn::new();
    let imm_i = mf.add_imm(0x1122334455667788i64);
    mf.num_slots = 1;
    mf.slot_size.push(8);
    mf.slot_off.push(0);
    mf.spill_bytes = 8;

    let b0_lo = mf.insts.len() as u32;
    let mut i0 = m::minit(m::AI_MOVI, 8);
    i0.dst = 1;
    i0.imm_idx = imm_i;
    mf.insts.push(i0);
    let sp_idx = mf.insts.len();
    let mut i1 = m::minit(m::AI_SPILL_ST, 8);
    i1.src0 = 1;
    i1.base = m::MEM_SPILL;
    i1.disp = 0;
    mf.insts.push(i1);
    let mut i2 = m::minit(m::AI_CBZ, 8);
    i2.src0 = 0;
    i2.fl = m::AIF_64;
    i2.disp = 2;
    mf.insts.push(i2);
    let b0_hi = mf.insts.len() as u32;

    let b1_lo = mf.insts.len() as u32;
    let mut i3 = m::minit(m::AI_RAW, 8);
    i3.sub = m::RAW_RD | m::RAW_RN;
    i3.dst = 0;
    i3.src0 = 0;
    i3.imm_idx = a::add_imm(true, 0, 0, 1);
    mf.insts.push(i3);
    let mut i4 = m::minit(m::AI_JMP, 0);
    i4.disp = 3;
    mf.insts.push(i4);
    let b1_hi = mf.insts.len() as u32;

    let b2_lo = mf.insts.len() as u32;
    let mut i5 = m::minit(m::AI_RAW, 8);
    i5.sub = m::RAW_RD | m::RAW_RN;
    i5.dst = 0;
    i5.src0 = 0;
    i5.imm_idx = a::add_imm(true, 0, 0, 2);
    mf.insts.push(i5);
    let mut i6 = m::minit(m::AI_JMP, 0);
    i6.disp = 3;
    mf.insts.push(i6);
    let b2_hi = mf.insts.len() as u32;

    let b3_lo = mf.insts.len() as u32;
    let dup_idx = mf.insts.len();
    let mut i7 = m::minit(m::AI_MOVI, 8);
    i7.dst = 2;
    i7.imm_idx = imm_i;
    mf.insts.push(i7);
    let mut i8 = m::minit(m::AI_RAW, 8);
    i8.sub = m::RAW_RD | m::RAW_RN | m::RAW_RM;
    i8.dst = 0;
    i8.src0 = 0;
    i8.src1 = 2;
    i8.imm_idx = a::addsub_reg(true, 0, false, 0, 0, 0, 0, 0);
    mf.insts.push(i8);
    mf.insts.push(m::minit(m::AI_RET, 8));
    let b3_hi = mf.insts.len() as u32;

    mf.blocks.push(m::MBlock { lo: b0_lo, hi: b0_hi, succ0: 1, succ1: 2, lir_blk: 0, freq: 1, loop_depth: 0, flags: 0 });
    mf.blocks.push(
        m::MBlock { lo: b1_lo, hi: b1_hi, succ0: 3, succ1: m::NONE_BLK, lir_blk: 1, freq: 1, loop_depth: 0, flags: 0 },
    );
    mf.blocks.push(
        m::MBlock { lo: b2_lo, hi: b2_hi, succ0: 3, succ1: m::NONE_BLK, lir_blk: 2, freq: 1, loop_depth: 0, flags: 0 },
    );
    mf.blocks.push(
        m::MBlock {
            lo: b3_lo,
            hi: b3_hi,
            succ0: m::NONE_BLK,
            succ1: m::NONE_BLK,
            lir_blk: 3,
            freq: 1,
            loop_depth: 0,
            flags: 0,
        },
    );
    mf.ret_mask = 1u64; // x0

    let cfg = default_a64_cfg(true);
    aemit::post_ra_opt(&mut mf, &cfg);

    assert((mf.insts[sp_idx].fl & m::AIF_DEAD) != 0, "dead spill store must be eliminated by backward spill liveness");
    assert_eq(mf.insts[dup_idx].op, m::AI_COPY);
    assert_eq(mf.insts[dup_idx].dst, 2u32);
    assert_eq(mf.insts[dup_idx].src0, 1u32);

    // Emit to AArch64 words and verify emission succeeds cleanly.
    let src = M"(lir ptr 8
sym @dummy fn global
fn @dummy
  sig () -> i64
b0:
  v0 = iconst.i64 0
  ret v0
)";
    let mut err = String::new();
    let pk_opt = lparse::parse(src, &mut err);
    assert(pk_opt.is_some(), err.as_str());
    let pk = pk_opt.unwrap();
    let mut obj = ob::Obj::new();
    let mut cr = place::Core::new(&pk, &mut obj, 64);
    cr.bp = &pk.bodies[0];
    cr.blk_at.resize_default(4);
    let mut code = Vector::<u32>::new();
    let mut cjt_hdr = Vector::<u64>::new();
    let mut cjt_meta = Vector::<u64>::new();
    let mut cjt_ent = Vector::<u32>::new();
    let mut call_at = Vector::<u32>::new();
    let mut call_rd = Vector::<u64>::new();
    let mut call_clob = Vector::<u64>::new();
    let mut noret_rels = Vector::<u32>::new();
    let mut const_rels = Vector::<u64>::new();
    let mut const_argm = Vector::<u64>::new();
    let mut vol_ranges = Vector::<u64>::new();
    let mut no_ldp = Vector::<u32>::new();
    let mut mout = m::MirOut {
        called: false,
        warm_fall: false,
        used_fp_retaddr: false,
        used_csr: 0,
        warm_csr: 0,
        warm_uses_stack: false,
        spill_top: 0,
        frame_bytes: 0,
    };
    assert(
        aemit::emit(
            &mf,
            &mut cr,
            &mut code,
            &mut cjt_hdr,
            &mut cjt_meta,
            &mut cjt_ent,
            &mut call_at,
            &mut call_rd,
            &mut call_clob,
            &mut noret_rels,
            &mut const_rels,
            &mut const_argm,
            &mut vol_ranges,
            &mut no_ldp,
            &cfg,
            &mut mout,
        ),
        "a64vmir emit failed",
    );
    assert(code.len() > 0, "expected emitted AArch64 words");
}

fn compile_a64(src: str, fn_name: str, opt_tail: bool) (ob::Obj, u32) {
    let mut err = String::new();
    let pk_opt = lparse::parse(src, &mut err);
    assert(pk_opt.is_some(), err.as_str());
    let mut pk = pk_opt.unwrap();
    pk.tail = opt_tail;
    pk.omit_fp = opt_tail;
    let mut obj = ob::Obj::new();
    let mut g = a64gen::Gen::new(&pk, &mut obj, true, false);
    g.cr.cg_verify = true;
    // Compile all defined bodies in order so bottom-up IPRA populates callee masks.
    let mut target_spill: u32 = 0;
    let target_sym = pk.find_symbol(fn_name);
    for si in 0..pk.syms.len() {
        let s = si as u32;
        if pk.syms[si].kind == SK_FUNC && pk.syms[si].def != NONE {
            assert(g.func(s, false), g.cr.err.as_str());
            if s == target_sym {
                target_spill = g.cr.spill_top;
            }
        }
    }
    return (obj, target_spill);
}

@test
fn a64vmir_20_live_neon_vectors_zero_spills() {
    // 20 simultaneously live 128-bit NEON vectors (`v4f32`) fit in `v0..v31` with zero stack spills.
    let src = M"(lir ptr 8
sym @sum20 fn global
fn @sum20
  sig (ptr) -> v4f32
b0(v0: ptr):
  v1 = load.v4f32 v0 align 4
  v2 = load.v4f32 v0+16 align 4
  v3 = load.v4f32 v0+32 align 4
  v4 = load.v4f32 v0+48 align 4
  v5 = load.v4f32 v0+64 align 4
  v6 = load.v4f32 v0+80 align 4
  v7 = load.v4f32 v0+96 align 4
  v8 = load.v4f32 v0+112 align 4
  v9 = load.v4f32 v0+128 align 4
  v10 = load.v4f32 v0+144 align 4
  v11 = load.v4f32 v0+160 align 4
  v12 = load.v4f32 v0+176 align 4
  v13 = load.v4f32 v0+192 align 4
  v14 = load.v4f32 v0+208 align 4
  v15 = load.v4f32 v0+224 align 4
  v16 = load.v4f32 v0+240 align 4
  v17 = load.v4f32 v0+256 align 4
  v18 = load.v4f32 v0+272 align 4
  v19 = load.v4f32 v0+288 align 4
  v20 = load.v4f32 v0+304 align 4
  v21 = fadd.v4f32 v1, v20
  v22 = fadd.v4f32 v21, v2
  v23 = fadd.v4f32 v22, v19
  v24 = fadd.v4f32 v23, v3
  v25 = fadd.v4f32 v24, v18
  v26 = fadd.v4f32 v25, v4
  v27 = fadd.v4f32 v26, v17
  v28 = fadd.v4f32 v27, v5
  v29 = fadd.v4f32 v28, v16
  v30 = fadd.v4f32 v29, v6
  v31 = fadd.v4f32 v30, v15
  v32 = fadd.v4f32 v31, v7
  v33 = fadd.v4f32 v32, v14
  v34 = fadd.v4f32 v33, v8
  v35 = fadd.v4f32 v34, v13
  v36 = fadd.v4f32 v35, v9
  v37 = fadd.v4f32 v36, v12
  v38 = fadd.v4f32 v37, v10
  v39 = fadd.v4f32 v38, v11
  ret v39
)";
    let (obj, spill_top) = compile_a64(src, "sum20", true);
    assert_eq(spill_top, 0u32);
    assert(obj.secs[0].bytes.len() >= 80, "expected emitted vector instructions");
}

@test
fn a64vmir_i128_add_sub_and_cmp_pairs() {
    let src = M"(lir ptr 8
sym @i128_ops fn global
fn @i128_ops
  sig (i128, i128, i128) -> i128
b0(v0: i128, v1: i128, v2: i128):
  v3 = add.i128 v0, v1
  v4 = sub.i128 v3, v2
  v5 = icmp.eq v4, v0
  v6 = select.i128 v5, v3, v4
  ret v6
)";
    let (obj, spill_top) = compile_a64(src, "i128_ops", true);
    assert_eq(spill_top, 0u32);
    let text = &obj.secs[0].bytes;
    assert(text.len() >= 24 && text.len() % 4 == 0, "expected valid ARM64 code");
    // Must contain ADDS (0xAB000000 mask 0xFF200000) and ADC (0x9A000000 mask 0xFFE0FC00).
    let mut has_adds = false;
    let mut has_adc = false;
    let mut k: usize = 0;
    while k + 4 <= text.len() {
        let w = text[k] as u32 | text[k + 1] as u32 << 8 | text[k + 2] as u32 << 16 | text[k + 3] as u32 << 24;
        if (w & 0xFF200000u32) == 0xAB000000u32 {
            has_adds = true;
        }
        if (w & 0xFFE0FC00u32) == 0x9A000000u32 {
            has_adc = true;
        }
        k += 4;
    }
    assert(has_adds && has_adc, "expected ADDS + ADC for 128-bit addition");
}

@test
fn a64vmir_shrink_wrap_warm_exit_no_frame() {
    let src = M"(lir ptr 8
sym @ext_work fn global ext
sym @guarded fn global
fn @guarded
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  v3 = icmp.eq v0, v2
  br v3, b2, b1
b1: unlikely
  v4 = call.i64 @ext_work(v0) : (i64) -> i64
  v5 = add.i64 v4, v1
  ret v5
b2:
  v6 = add.i64 v1, v1
  ret v6
)";
    let (obj, spill_top) = compile_a64(src, "guarded", true);
    assert_eq(spill_top, 0u32);
    let text = &obj.secs[0].bytes;
    assert(text.len() >= 16, "expected shrink-wrapped code");
    let w0 = text[0] as u32 | text[1] as u32 << 8 | text[2] as u32 << 16 | text[3] as u32 << 24;
    // First instruction on warm path must be `cbz`/`cbnz x0` (no prologue `stp` at entry).
    assert((w0 & 0x7E00001Fu32) == 0x34000000u32, "warm entry must test x0 before setting up any frame");
}

@test
fn a64vmir_ipra_leaf_call_preserves_caller_saved_reg() {
    let src = M"(lir ptr 8
sym @leaf fn local
sym @caller fn global
fn @leaf
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 3
  v2 = add.i64 v0, v1
  ret v2
fn @caller
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = call.i64 @leaf(v0) : (i64) -> i64
  v3 = add.i64 v2, v1
  ret v3
)";
    let (obj, spill_top) = compile_a64(src, "caller", true);
    assert_eq(spill_top, 0u32);
    assert(obj.secs[0].bytes.len() >= 16, "expected emitted leaf + caller code");
}

@test
fn a64vmir_inline_asm_with_reg_operands() {
    let src = M"(lir ptr 8
sym @asm_add fn global
fn @asm_add
  sig (i64, i64) -> i64
  slot s0 size 8 align 8
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  asm "add %0, %1, %2" out["=r" i64] in["r", "r"] clobber[] (v2, v0, v1)
  v3 = load.i64 v2 align 3
  ret v3
)";
    let (obj, spill_top) = compile_a64(src, "asm_add", true);
    assert_eq(spill_top, 0u32);
    assert(obj.secs[0].bytes.len() >= 8, "expected emitted inline asm code");
}

@test
fn a64vmir_apply_ra_preserves_edits_on_dead_and_deleted_copies() {
    let mut mf = m::MirFn::new();
    let v0 = mf.new_vreg(false, 8);
    let v1 = mf.new_vreg(false, 8);
    mf.num_slots = 1;
    mf.slot_size.push(8);

    // inst 0: dead instruction that still carries an RA `EDIT_COPY` (e.g. edge/split edit).
    let mut i0 = m::minit(m::AI_NOP, 8);
    i0.fl |= m::AIF_DEAD;
    mf.insts.push(i0);

    // inst 1: coalesced copy marked `EDIT_DEL_COPY` that ALSO carries a post-instruction `EDIT_STORE`.
    let mut i1 = m::minit(m::AI_COPY, 8);
    i1.dst = v1;
    i1.src0 = v0;
    mf.insts.push(i1);

    // inst 2: `ret`
    let i2 = m::minit(m::AI_RET, 8);
    mf.insts.push(i2);
    mf.blocks.push(m::MBlock { lo: 0, hi: 3, succ0: NONE, succ1: NONE, flags: 0, lir_blk: 0 });

    let mut ra_res = gra::RaResult::new();
    for _ in 0..3usize {
        ra_res.inst_wr.push([0u8; 2]);
        ra_res.inst_rd.push([0u8; 4]);
    }
    ra_res.num_slots = 1;
    ra_res.slot_size.push(8);
    // Deliberately unsorted by `inst` (inst 1 before inst 0) to verify sorting + phase preservation.
    ra_res.edits.push(
        gra::RaEdit {
            inst: 1,
            kind: gra::EDIT_DEL_COPY,
            op_idx: 0,
            phys: 0,
            phys2: 0,
            is_fp: false,
            slot: NONE,
            vreg: 0,
        },
    );
    ra_res.edits.push(
        gra::RaEdit { inst: 1, kind: gra::EDIT_STORE, op_idx: 0, phys: 0, phys2: 0, is_fp: false, slot: 0, vreg: 0 },
    );
    ra_res.edits.push(
        gra::RaEdit { inst: 0, kind: gra::EDIT_COPY, op_idx: 0, phys: 0, phys2: 1, is_fp: false, slot: NONE, vreg: 0 },
    );

    let cfg = default_a64_cfg(true);
    assert(aemit::apply_ra(&mut mf, &ra_res, &cfg), "apply_ra should succeed on dead/del-copy edits");

    let mut saw_copy = false;
    let mut saw_store = false;
    for k in 0..mf.insts.len() {
        let ins = mf.insts[k];
        if (ins.fl & m::AIF_DEAD) != 0 {
            continue;
        }
        if ins.op == m::AI_COPY && ins.dst == 0 && ins.src0 == 1 {
            saw_copy = true;
        }
        if ins.op == m::AI_SPILL_ST && ins.src0 == 0 && ins.disp == 0 {
            saw_store = true;
        }
    }
    assert(saw_copy, "apply_ra dropped EDIT_COPY attached to an AIF_DEAD instruction");
    assert(saw_store, "apply_ra dropped EDIT_STORE attached to an EDIT_DEL_COPY instruction");
}

@test
fn a64_libcall_clobbers_ip0_ip1_across_plt() {
    // Regression test: `emit_libcall_i128` (used for large `memset`/`memcpy`/`memmove` and `i128`
    // helpers) must include `x16`/`x17`/`x30` in `clob_mask` because ELF AArch64 PLT stubs clobber
    // `x16` and `x17`, and `a64mir` must never fold `add x17, sp, #imm` across any `bl` call.
    let src = M"(lir ptr 8
sym @big_zero fn global
fn @big_zero
  sig (ptr, i64, i64) -> i64
  slot s0 size 2048 align 8
b0(v0: ptr, v1: i64, v2: i64):
  v3 = slotaddr s0
  store v1, v3+1800 align 8
  store v2, v3+1808 align 8
  v4 = iconst.i8 0
  v5 = iconst.i64 272
  memset v0, v4, v5
  v6 = load.i64 v3+1800 align 8
  v7 = load.i64 v3+1808 align 8
  v8 = add.i64 v6, v7
  ret v8
)";
    let mut err = String::new();
    let pk_opt = lparse::parse(src, &mut err);
    assert(pk_opt.is_some(), err.as_str());
    let mut pk = pk_opt.unwrap();
    pk.tail = true;
    pk.omit_fp = true;
    let mut obj = ob::Obj::new();
    let mut g = a64gen::Gen::new(&pk, &mut obj, false, true);
    g.cr.cg_verify = true;
    let s = pk.find_symbol("big_zero");
    assert(g.func(s, false), g.cr.err.as_str());

    // Decode the emitted ELF AArch64 code and verify `x17` is never read after a `bl` without a
    // fresh definition after that `bl`.
    let bytes = obj.secs[ob::S_TEXT as usize].bytes.as_slice();
    assert(bytes.len() >= 16 && (bytes.len() & 3) == 0, "expected emitted ELF a64 code");
    let nw = bytes.len() / 4;
    let mut x17_clobbered = false;
    let mut saw_bl = false;
    for k in 0..nw {
        let off = k * 4;
        let w = bytes[off] as u32 | bytes[off + 1] as u32 << 8 | bytes[off + 2] as u32 << 16 | bytes[off + 3] as u32 << 24;
        let mi = a64mir::decode_minst(w, k as u32, false);
        if (mi.fl & a64mir::MF_CALL) != 0 {
            saw_bl = true;
            x17_clobbered = true;
            continue;
        }
        if x17_clobbered {
            assert((mi.rd & 1u64 << 17) == 0, "x17 read after bl without being recomputed");
            if (mi.wr & 1u64 << 17) != 0 {
                x17_clobbered = false;
            }
        }
    }
    assert(saw_bl, "expected bl memset call in big_zero");

    // Also verify `a64mir::optimize` preserves `add x17, sp, #0x708` recomputation after `bl`
    // even if a caller supplies a partial `call_clob` mask missing `x16`/`x17`.
    let add_x17 = a::add_imm(true, a::IP1, a::SP, 0x708);
    let mut code = Vector::<u32>::new();
    code.push(add_x17);
    code.push(a::ldstp(a::M_X, false, 2, 2, 1, a::IP1, 0));
    code.push(a::bl(0));
    code.push(add_x17);
    code.push(a::ldstp(a::M_X, true, 2, 2, 1, a::IP1, 0));
    code.push(a::RET);
    let flags: [u8; 6] = [0, 0, 2, 0, 0, 0];
    let mut buf = a64mir::MirBuf::new();
    buf.dead_at_ret = 0x7FFFFu64 & ~0x7u64 | 0xFFFF00FFu64 << 32;
    buf.is_linux_x18 = true;
    for _ in 0..6usize {
        buf.fix_tgt.push(NONE);
        buf.call_rd.push(0x600701FFu64 | 0xFFu64 << 32);
        buf.call_clob.push(0u64);
    }
    buf.call_clob[2] = 0x4004FFFFu64;
    let mut out = Vector::<u32>::new();
    let mut remap = Vector::<u32>::new();
    let changed = a64mir::optimize(&mut buf, &code, flags[0..6], &mut out, &mut remap);
    let words: []u32 = if changed {
        out.as_slice()
    } else {
        code.as_slice()
    };
    let mut add_count: u32 = 0;
    for k in 0..words.len() {
        if words[k] == add_x17 {
            add_count += 1;
        }
    }
    assert_eq(add_count, 2u32);
}

@test
fn a64_multi_select_flags_arg_relays_slot_color_and_inline_sw_debug() {
    // 1. Multi-use `O_ICMP` and `O_FCMP` feeding two `O_SELECT`s share live NZCV without `cset`.
    // 2. Register-passed 16-byte aggregate call arg uses `arg_relays` without stack `stp`/`ldp`.
    // 3. Single-entry shrink-wrap cold prologue inlines even when `pk.debug = true` (no backward `b`).
    // 4. Two sequential field-initialized 24-byte non-escaping structs in a multi-block function
    //    color onto one 24-byte slot (`wmask` full-kill) and pass `cg_verify`.
    let src = M"(lir ptr 8
sym @sink fn global
sym @use_rec fn global
sym @multi_sel fn global
sym @relay_agg fn global
sym @sub_chk fn global
sym @color_two fn global
fn @multi_sel
  sig (i32, i64, i64, f64, f64) -> i64
b0(v0: i32, v1: i64, v2: i64, v3: f64, v4: f64):
  v5 = iconst.i32 128
  v6 = icmp.uge v0, v5
  v7 = select.i64 v6, v1, v2
  v8 = select.i64 v6, v2, v1
  v9 = fcmp.olt v3, v4
  v10 = select.f64 v9, v3, v4
  v11 = select.f64 v9, v4, v3
  v12 = fadd.f64 v10, v11
  v13 = fptosi.i64 v12
  v14 = add.i64 v7, v8
  v15 = add.i64 v14, v13
  ret v15
fn @relay_agg
  sig (i64, i64) -> i64
  layout l0 size 16 align 3 [0 i64, 8 i64]
  slot s0 size 16 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  store v0, v2 align 3
  store v1, v2+8 align 3
  v3 = call.i64 @sink(v2) : (l0) -> i64
  ret v3
fn @sub_chk
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 300
  v2, v3 = subo.s.i32 v0, v1
  br v3, b1, b2
b1:
  panic "ovf"
b2:
  ret v2
fn @color_two
  sig (i32, i64, i64, i64) -> i64
  slot s0 size 24 align 3
  slot s1 size 24 align 3
b0(v0: i32, v1: i64, v2: i64, v3: i64):
  v4 = slotaddr s0
  v5 = slotaddr s1
  store v1, v4 align 3
  store v2, v4+8 align 3
  store v3, v4+16 align 3
  v6 = iconst.i32 0
  v7 = icmp.ne v0, v6
  br v7, b1, b2
b1:
  call @use_rec(v4) : (ptr) -> void
  jmp b2
b2:
  store v2, v5 align 3
  store v3, v5+8 align 3
  store v1, v5+16 align 3
  call @use_rec(v5) : (ptr) -> void
  v8 = load.i64 v5 align 3
  ret v8
)";
    let mut err = String::new();
    let pk_opt = lparse::parse(src, &mut err);
    assert(pk_opt.is_some(), err.as_str());
    let mut pk = pk_opt.unwrap();
    pk.tail = true;
    pk.omit_fp = true;
    pk.debug = true;
    // Mark `@use_rec` param 0 non-escaping so `s0`/`s1` enter multi-block coloring.
    let ur = pk.find_symbol("use_rec");
    pk.syms.index_mut(ur as usize).esc = 0;

    // 1. Multi-select flag sharing: zero `cset` (`csinc rd, wzr, wzr, cc`).
    let mut obj1 = ob::Obj::new();
    let mut g1 = a64gen::Gen::new(&pk, &mut obj1, true, false);
    g1.cr.cg_verify = true;
    assert(g1.func(pk.find_symbol("multi_sel"), false), g1.cr.err.as_str());
    let b1 = obj1.secs[ob::S_TEXT as usize].bytes.as_slice();
    let mut cset_cnt: u32 = 0;
    let mut csel_cnt: u32 = 0;
    let mut fcsel_cnt: u32 = 0;
    for k in 0..b1.len() / 4 {
        let o = k * 4;
        let w = b1[o] as u32 | b1[o + 1] as u32 << 8 | b1[o + 2] as u32 << 16 | b1[o + 3] as u32 << 24;
        if (w & 0x7FE00FE0) == 0x1A9F07E0 {
            cset_cnt += 1;
        }
        if (w & 0x7FE00C00) == 0x1A800000 {
            csel_cnt += 1;
        }
        if (w & 0xFF200C00) == 0x1E200C00 {
            fcsel_cnt += 1;
        }
    }
    assert_eq(cset_cnt, 0u32);
    assert(csel_cnt >= 2u32, "expected shared-flag csel pair");
    assert(fcsel_cnt >= 2u32, "expected shared-flag fcsel pair");

    // 2. AArch64 `arg_relays`: 16-byte arg passed in x0/x1 without stack frame allocation.
    let mut obj2 = ob::Obj::new();
    let mut g2 = a64gen::Gen::new(&pk, &mut obj2, true, false);
    g2.cr.cg_verify = true;
    assert(g2.func(pk.find_symbol("relay_agg"), false), g2.cr.err.as_str());
    let b2 = obj2.secs[ob::S_TEXT as usize].bytes.as_slice();
    assert(b2.len() <= 24, "relay_agg should pass aggregate in x0/x1 without stack spill");

    // 3. Inline single-entry shrink-wrap cold prologue even when `pk.debug = true`.
    let mut obj3 = ob::Obj::new();
    let mut g3 = a64gen::Gen::new(&pk, &mut obj3, true, false);
    g3.cr.cg_verify = true;
    assert(g3.func(pk.find_symbol("sub_chk"), false), g3.cr.err.as_str());
    let b3 = obj3.secs[ob::S_TEXT as usize].bytes.as_slice();
    let mut uncond_b: u32 = 0;
    for k in 0..b3.len() / 4 {
        let o = k * 4;
        let w = b3[o] as u32 | b3[o + 1] as u32 << 8 | b3[o + 2] as u32 << 16 | b3[o + 3] as u32 << 24;
        if (w & 0xFC000000) == 0x14000000 {
            uncond_b += 1;
        }
    }
    assert_eq(uncond_b, 0u32);

    // 4. Multi-block `wmask` full-kill colors `s0` and `s1` onto the same 24-byte slot.
    let mut obj4 = ob::Obj::new();
    let mut g4 = a64gen::Gen::new(&pk, &mut obj4, true, false);
    g4.cr.cg_verify = true;
    assert(g4.func(pk.find_symbol("color_two"), false), g4.cr.err.as_str());
    assert_eq(g4.cr.slot_off[0], g4.cr.slot_off[1]);
}

@test
fn a64_relay_subword_zext_and_postreg_pair_bounce_call_bad() {
    // 1. `try_relay_agg_arg` zero-extends sub-32-bit GPR aggregate fields (`i8` -> `and w, w, #0xff`).
    // 2. `a64mir::pass3_postreg` pair-bounce preserves `stp d, d, [sp]` across a non-escaping call
    //    (`call_bad`) even when a second colored slot overwrites `[sp]` after the call.
    let src = M"(lir ptr 8
sym @sink_u8 fn global
sym @make_dw fn global
sym @use_dw fn global
sym @relay_u8 fn global
sym @hfa_call_color fn global
sym @mask_i64_const fn global
fn @relay_u8
  layout l0 size 1 align 0 [0 i8]
  sig (i32) -> i32
  slot s0 size 1 align 0
b0(v0: i32):
  v1 = trunc.i8 v0
  v2 = slotaddr s0
  store v1, v2 align 0
  v3 = call.i32 @sink_u8(v2) : (l0) -> i32
  ret v3
fn @hfa_call_color
  layout l0 size 16 align 3 [0 f64, 8 f64]
  sig () -> f64
  slot s0 size 16 align 3
  slot s1 size 16 align 3
b0:
  v0 = slotaddr s0
  v1 = slotaddr s1
  call @make_dw(v0) : () -> l0
  v2 = load.f64 v0 align 3
  v3 = load.f64 v0+8 align 3
  call @use_dw(v0) : (ptr) -> void
  store v2, v1 align 3
  store v3, v1+8 align 3
  call @use_dw(v1) : (ptr) -> void
  v4 = fadd.f64 v2, v3
  ret v4
fn @mask_i64_const
  sig () -> i64
b0:
  v0 = iconst.i64 9178991868523372827
  v1 = iconst.i64 4294967295
  v2 = and.i64 v0, v1
  ret v2
)";
    let mut err = String::new();
    let pk_opt = lparse::parse(src, &mut err);
    assert(pk_opt.is_some(), err.as_str());
    let mut pk = pk_opt.unwrap();
    pk.tail = true;
    pk.omit_fp = true;
    let ud = pk.find_symbol("use_dw");
    pk.syms.index_mut(ud as usize).esc = 0;

    // 1. Sub-word aggregate relay must emit `uxtb wd, wn` (`ubfm wd, wn, #0, #7` = `0x53001C00`).
    let mut obj1 = ob::Obj::new();
    let mut g1 = a64gen::Gen::new(&pk, &mut obj1, true, false);
    g1.cr.cg_verify = true;
    assert(g1.func(pk.find_symbol("relay_u8"), false), g1.cr.err.as_str());
    let b1 = obj1.secs[ob::S_TEXT as usize].bytes.as_slice();
    let mut has_zext_u8 = false;
    for k in 0..b1.len() / 4 {
        let o = k * 4;
        let w = b1[o] as u32 | b1[o + 1] as u32 << 8 | b1[o + 2] as u32 << 16 | b1[o + 3] as u32 << 24;
        if (w & 0xFFFFFC00) == 0x53001C00 {
            has_zext_u8 = true;
        }
    }
    assert(has_zext_u8, "relay_u8 must zero-extend i8 field before call");

    // 2. Colored HFA slots across non-escaping call must keep both `stp d, d, [sp]` stores live.
    let mut obj2 = ob::Obj::new();
    let mut g2 = a64gen::Gen::new(&pk, &mut obj2, true, false);
    g2.cr.cg_verify = true;
    assert(g2.func(pk.find_symbol("hfa_call_color"), false), g2.cr.err.as_str());
    assert_eq(g2.cr.slot_off[0], g2.cr.slot_off[1]);
    let b2 = obj2.secs[ob::S_TEXT as usize].bytes.as_slice();
    let mut stp_d_sp: u32 = 0;
    for k in 0..b2.len() / 4 {
        let o = k * 4;
        let w = b2[o] as u32 | b2[o + 1] as u32 << 8 | b2[o + 2] as u32 << 16 | b2[o + 3] as u32 << 24;
        // STP Dt1, Dt2, [SP, #imm] (signed offset: opc=01, V=1, L=0, Rn=31).
        if (w & 0xFFC003E0) == 0x6D0003E0 {
            stp_d_sp += 1;
        }
    }
    assert(stp_d_sp >= 2u32, "expected both stp d, d, [sp] stores preserved across call_bad");

    // 3. `and.i64 iconst(hi!=0), 0xFFFFFFFF` must emit a 32-bit zero-extending `mov wD, wS`.
    let mut obj3 = ob::Obj::new();
    let mut g3 = a64gen::Gen::new(&pk, &mut obj3, true, false);
    g3.cr.cg_verify = true;
    assert(g3.func(pk.find_symbol("mask_i64_const"), false), g3.cr.err.as_str());
    let b3 = obj3.secs[ob::S_TEXT as usize].bytes.as_slice();
    let mut has_mov_w = false;
    for k in 0..b3.len() / 4 {
        let o = k * 4;
        let w = b3[o] as u32 | b3[o + 1] as u32 << 8 | b3[o + 2] as u32 << 16 | b3[o + 3] as u32 << 24;
        // ORR Wd, WZR, Wm (`mov wd, wm`): 0x2A0003E0 with Rm in [20:16], Rd in [4:0].
        if (w & 0xFFE0FFE0) == 0x2A0003E0 {
            has_mov_w = true;
        }
    }
    assert(has_mov_w, "mask_i64_const must not elide 32-bit mask on 64-bit iconst");
}

@test
fn test_post_ra_copy_retarget_and_f64_pool() {
    let src = M"(lir ptr 8
sym @s0 data global
data @s0 size 3 align 0 ro bytes 2c2000
sym @sink fn global
sym @remat_calls fn global
sym @add_pi fn global
fn @remat_calls
  sig (ptr) -> void
b0(v0: ptr):
  v1 = symaddr @s0
  v2 = iconst.i64 2
  call @sink(v0, v1, v2) : (ptr, ptr, i64) -> void
  call @sink(v0, v1, v2) : (ptr, ptr, i64) -> void
  ret
fn @add_pi
  sig (f64) -> f64
b0(v0: f64):
  v1 = fconst.f64 0x400921fb54442d18
  v2 = fadd.f64 v0, v1
  ret v2
)";
    let mut err = String::new();
    let pk_opt = lparse::parse(src, &mut err);
    assert(pk_opt.is_some(), err.as_str());
    let mut pk = pk_opt.unwrap();
    pk.tail = true;
    pk.omit_fp = true;

    // 1. Rematerialized `symaddr` passed in `x1` across calls must target `x1` directly (no `mov x1, xK`).
    let mut obj1 = ob::Obj::new();
    let mut g1 = a64gen::Gen::new(&pk, &mut obj1, true, false);
    g1.cr.cg_verify = true;
    assert(g1.func(pk.find_symbol("remat_calls"), false), g1.cr.err.as_str());
    let b1 = obj1.secs[ob::S_TEXT as usize].bytes.as_slice();
    let mut mov_to_x1: u32 = 0;
    for k in 0..b1.len() / 4 {
        let o = k * 4;
        let w = b1[o] as u32 | b1[o + 1] as u32 << 8 | b1[o + 2] as u32 << 16 | b1[o + 3] as u32 << 24;
        // ORR X1, XZR, Xm (`mov x1, xm`): 0xAA0003E1 with Rm in [20:16].
        if (w & 0xFFE0FFFF) == 0xAA0003E1 {
            mov_to_x1 += 1;
        }
    }
    assert_eq(mov_to_x1, 0u32);

    // 2. Complex 64-bit `f64` constant (`pi`) must load from `.rodata` (`__sc_fc.`) via `adrp + ldr d` (4 insns total).
    let mut obj2 = ob::Obj::new();
    let mut g2 = a64gen::Gen::new(&pk, &mut obj2, true, false);
    g2.cr.cg_verify = true;
    assert(g2.func(pk.find_symbol("add_pi"), false), g2.cr.err.as_str());
    let b2 = obj2.secs[ob::S_TEXT as usize].bytes.as_slice();
    assert_eq(b2.len(), 16usize);
    let mut has_fc_sym = false;
    for s in 0..obj2.syms.len() {
        if obj2.names.spell(obj2.syms[s].name).starts_with("__sc_fc.") {
            has_fc_sym = true;
        }
    }
    assert(has_fc_sym, "complex f64 constant should emit __sc_fc. rodata pool entry");
}

// Non-fallthrough pure branch edge copies hoist above the branch even when the fallthrough edge
// also carries copies, eliminating the out-of-line trampoline stub and unconditional `b` jump.
@test
fn test_branch_edge_copy_hoisting_both_edges() {
    let src = M"(lir ptr 8
sym @sink fn global
sym @guard_both_leaf fn global
sym @guard_both_calls fn global
fn @guard_both_leaf
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = iconst.i64 0
  v3 = icmp.slt v0, v1
  br v3, b2(v2), b1(v1, v0)
b1(v4: i64, v5: i64):
  v6 = add.i64 v4, v5
  jmp b2(v6)
b2(v7: i64):
  ret v7
fn @guard_both_calls
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = iconst.i64 0
  v3 = call.i64 @sink(v0, v1) : (i64, i64) -> i64
  v4 = icmp.slt v3, v1
  br v4, b2(v2), b1(v1, v3)
b1(v5: i64, v6: i64):
  v7 = call.i64 @sink(v5, v6) : (i64, i64) -> i64
  jmp b2(v7)
b2(v8: i64):
  ret v8
)";
    let mut err = String::new();
    let pk_opt = lparse::parse(src, &mut err);
    assert(pk_opt.is_some(), err.as_str());
    let mut pk = pk_opt.unwrap();
    pk.tail = true;
    pk.omit_fp = true;

    for nm in ["guard_both_leaf", "guard_both_calls"] {
        let mut obj = ob::Obj::new();
        let mut g = a64gen::Gen::new(&pk, &mut obj, true, false);
        g.cr.cg_verify = true;
        assert(g.func(pk.find_symbol(nm), false), g.cr.err.as_str());
        let bytes = obj.secs[ob::S_TEXT as usize].bytes.as_slice();
        let mut uncond_b: u32 = 0;
        for k in 0..bytes.len() / 4 {
            let o = k * 4;
            let w = bytes[o] as u32 | bytes[o + 1] as u32 << 8 | bytes[o + 2] as u32 << 16 | bytes[o + 3] as u32 << 24;
            // Unconditional B imm26: top 6 bits == 0b000101 (0x14000000).
            if (w & 0xFC000000) == 0x14000000 {
                uncond_b += 1;
            }
        }
        assert_eq(uncond_b, 0u32);
    }
}

// 4-operand NEON intrinsics (`veor3q_u8` -> `eor3 vD.16b, vN.16b, vM.16b, vA.16b`) must lower
// through the virtual-register fast path with zero vector `mov` copies and zero stack spills.
@test
fn test_neon_4op_eor3_virtual_register_fast_path() {
    let src = M"(lir ptr 8
sym @veor3q_u8 fn global
sym @eor3_chain fn global
fn @eor3_chain
  sig (v16i8, v16i8, v16i8, v16i8) -> v16i8
b0(v0: v16i8, v1: v16i8, v2: v16i8, v3: v16i8):
  v4 = call.v16i8 @veor3q_u8(v1, v2, v3) : (v16i8, v16i8, v16i8) -> v16i8
  v5 = call.v16i8 @veor3q_u8(v0, v4, v3) : (v16i8, v16i8, v16i8) -> v16i8
  ret v5
)";
    let mut err = String::new();
    let pk_opt = lparse::parse(src, &mut err);
    assert(pk_opt.is_some(), err.as_str());
    let mut pk = pk_opt.unwrap();
    pk.tail = true;
    pk.omit_fp = true;

    let mut obj = ob::Obj::new();
    let mut g = a64gen::Gen::new(&pk, &mut obj, true, false);
    g.cr.cg_verify = true;
    assert(g.func(pk.find_symbol("eor3_chain"), false), g.cr.err.as_str());

    let bytes = obj.secs[ob::S_TEXT as usize].bytes.as_slice();
    assert_eq(bytes.len(), 12usize);
    let mut eor3_cnt: u32 = 0;
    let mut vec_mov_cnt: u32 = 0;
    for k in 0..bytes.len() / 4 {
        let o = k * 4;
        let w = bytes[o] as u32 | bytes[o + 1] as u32 << 8 | bytes[o + 2] as u32 << 16 | bytes[o + 3] as u32 << 24;
        // EOR3 Vd.16B, Vn.16B, Vm.16B, Va.16B: 0xCE000000 with Rd/Rn/Ra/Rm fields.
        if (w & 0xFFE08000) == 0xCE000000 {
            eor3_cnt += 1;
        }
        // ORR Vd.16B, Vn.16B, Vm.16B (`mov vD.16b, vN.16b`): 0x4EA01C00.
        if (w & 0xFFE0FC00) == 0x4EA01C00 {
            vec_mov_cnt += 1;
        }
    }
    assert_eq(eor3_cnt, 2u32);
    assert_eq(vec_mov_cnt, 0u32);
}

// Hot loop back-edge phi-copy blocks (`lir_blk == NONE_BLK`) must stay inline with the loop
// instead of being emitted as out-of-line trampolines after the cold exit/ret blocks.
@test
fn test_hot_loop_edge_copy_stays_inline() {
    let src = M"(lir ptr 8
sym @cold_sink fn global
sym @hot_loop_phi fn global
fn @hot_loop_phi
  sig (ptr, i64, i64, i64) -> i64
b0(v0: ptr, v1: i64, v2: i64, v3: i64):
  jmp b1(v1, v2, v3)
b1(v4: i64, v5: i64, v6: i64):
  v7 = iconst.i64 0
  v8 = icmp.eq v6, v7
  br v8, b3(v4, v5), b2
b2:
  v9 = load.i64 v0 align 8
  v10 = add.i64 v4, v9
  v11 = iconst.i64 1
  v12 = sub.i64 v6, v11
  v13 = icmp.eq v9, v7
  br v13, b1(v5, v10, v12), b4(v10, v5)
b3(v14: i64, v15: i64):
  v16 = call.i64 @cold_sink(v14, v15) : (i64, i64) -> i64
  v17 = add.i64 v16, v14
  v18 = call.i64 @cold_sink(v17, v15) : (i64, i64) -> i64
  v19 = add.i64 v18, v15
  ret v19
b4(v20: i64, v21: i64):
  v22 = call.i64 @cold_sink(v20, v21) : (i64, i64) -> i64
  v23 = add.i64 v22, v20
  ret v23
)";
    let mut err = String::new();
    let pk_opt = lparse::parse(src, &mut err);
    assert(pk_opt.is_some(), err.as_str());
    let mut pk = pk_opt.unwrap();
    pk.tail = true;
    pk.omit_fp = true;

    let mut obj = ob::Obj::new();
    let mut g = a64gen::Gen::new(&pk, &mut obj, true, false);
    g.cr.cg_verify = true;
    assert(g.func(pk.find_symbol("hot_loop_phi"), false), g.cr.err.as_str());

    let bytes = obj.secs[ob::S_TEXT as usize].bytes.as_slice();
    let nw = bytes.len() / 4;
    // The final instruction of the function must be `ret` (`0xD65F03C0`), proving no trailing
    // phi-copy trampoline stub (`mov ...; b #-...`) was appended past the cold exit blocks.
    let last_o = (nw - 1) * 4;
    let last_w = bytes[last_o] as u32 | bytes[last_o + 1] as u32 << 8 | bytes[last_o + 2] as u32 << 16 | bytes[last_o + 3] as u32 << 24;
    assert_eq(last_w, 0xD65F03C0u32);

    // Every backward `b` (loop back-edge) must jump <= 64 bytes (inline, never jumping back over
    // the cold exit calls).
    let mut saw_back_edge = false;
    for k in 0..nw {
        let o = k * 4;
        let w = bytes[o] as u32 | bytes[o + 1] as u32 << 8 | bytes[o + 2] as u32 << 16 | bytes[o + 3] as u32 << 24;
        if (w & 0xFC000000) == 0x14000000 {
            let imm26 = (w & 0x03FFFFFF) as i32;
            let disp = if (imm26 & 0x02000000) != 0 {
                (imm26 | -67108864i32) * 4
            } else {
                imm26 * 4
            };
            if disp < 0 {
                saw_back_edge = true;
                assert(disp >= -64, "hot loop back-edge jumped over cold exit blocks");
            }
        }
    }
    assert(saw_back_edge, "expected inline hot loop back-edge branch");
}

// Non-stack loads must not be speculatively hoisted into an `ldp` across an overflow-check branch:
// if the overflow branch traps, the second load might dereference unmapped memory.
@test
fn test_a64_no_speculative_ldp_across_overflow_check() {
    let src = M"(lir ptr 8
sym @load_around_ovf fn global
fn @load_around_ovf
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = load.i64 v0 align 3
  v3, v4 = addo.s.i64 v2, v1
  br v4, b1, b2
b1:
  panic "ovf"
b2:
  v5 = load.i64 v0+8 align 3
  v6 = add.i64 v3, v5
  ret v6
)";
    let mut err = String::new();
    let pk_opt = lparse::parse(src, &mut err);
    assert(pk_opt.is_some(), err.as_str());
    let mut pk = pk_opt.unwrap();
    pk.omit_fp = true;

    let mut obj = ob::Obj::new();
    let mut g = a64gen::Gen::new(&pk, &mut obj, true, false);
    g.cr.cg_verify = true;
    assert(g.func(pk.find_symbol("load_around_ovf"), false), g.cr.err.as_str());

    let bytes = obj.secs[ob::S_TEXT as usize].bytes.as_slice();
    let nw = bytes.len() / 4;
    // Signed-offset 64-bit GP `ldp` with base x0 (`rn == 0`): opc=10, V=0, 010, L=1 -> 0xA9400000,
    // `rn` in bits 9..5 -> mask 0xFFC003E0, value 0xA9400000.
    let mut ldp_x0: u32 = 0;
    for k in 0..nw {
        let o = k * 4;
        let w = bytes[o] as u32 | bytes[o + 1] as u32 << 8 | bytes[o + 2] as u32 << 16 | bytes[o + 3] as u32 << 24;
        if (w & 0xFFC003E0u32) == 0xA9400000u32 {
            ldp_x0 += 1;
        }
    }
    assert_eq(ldp_x0, 0u32);
}
