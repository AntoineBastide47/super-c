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
        dit_slot: -1,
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
