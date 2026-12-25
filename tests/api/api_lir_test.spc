// External LIR axioms: schema versioning, `retseed` verification, extern symbol summaries,
// `Program::optimize` with proved axioms, `Program::check_axioms` runtime traps, `-O0` assume
// stripping, programmatic `FnBuilder`, `super-c lir` CLI, and `tool-server` `"lir"` capability.
import api::errors as *;
import api::lir as *;
import api::protocol as pr;
import api::session as ses;
import lsp::json as json;
import tests::cli_harness as cli;

const AXIOM_PROG: str = M"(lir v1 ptr 8 vec 0
sym @checked_div fn global
fn @checked_div
  sig (i64, i64) -> i64
  range p0 s 10 100
  rel p0 p1 s 2
  total
b0(v0: i64, v1: i64):
  v2 = iconst.i64 10
  v3 = icmp.slt v0, v2
  br v3, b1, b2
b1:
  panic "range failed"
b2:
  v4 = icmp.sge v0, v1
  br v4, b3, b4
b3:
  panic "rel failed"
b4:
  v5 = sub.i64 v1, v0
  v6 = sdiv.i64 v0, v5
  ret v6
)";

const ASSUME_PROG: str = M"(lir v1 ptr 8 vec 0
sym @guard fn global
fn @guard
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = icmp.sgt v0, v1
  assume v2
  v3 = icmp.sle v0, v1
  br v3, b1, b2
b1:
  panic "must be positive"
b2:
  ret v0
)";

const EXT_SUM_PROG: str = M"(lir ptr 8 vec 0
sym @ext_pos fn global ext
sym @ext_ptr fn global ext
sym @use_ext fn global
summary @ext_pos fx 0 wargs 0x0 esc 0x0 ret 4 0 1 100
summary @ext_ptr fx 0 wargs 0x0 esc 0x0 ret 1 0 0 0
fn @use_ext
  sig () -> i64
b0:
  v0 = call.i64 @ext_pos() : () -> i64
  v1 = call.i64 @ext_pos() : () -> i64
  v2 = iconst.i64 1
  v3 = icmp.slt v0, v2
  br v3, b1, b2
b1:
  panic "ext range failed"
b2:
  v4 = call.ptr @ext_ptr() : () -> ptr
  v5 = iconst.ptr 0
  v6 = icmp.eq v4, v5
  br v6, b3, b4
b3:
  panic "ext nonnull failed"
b4:
  ret v0
)";

@test
fn schema_version_and_retseed_roundtrip_and_verification() {
    let p = Program::parse(AXIOM_PROG).unwrap();
    assert(p.verify().is_ok(), "v1 header verifies");
    assert_eq(SCHEMA_VERSION, 1u32);

    // Unsupported future schema version rejects during parse.
    let bad_ver = Program::parse(
        "lir v99 ptr 8 vec 0\nsym @f fn global\nfn @f\n  sig () -> i64\nb0:\n  v0 = iconst.i64 0\n  ret v0\n",
    );
    assert(bad_ver.is_err(), "unsupported schema version rejects");

    // `RET_FLOAT_NONEG0 = 256` must not truncate through u8 in parse/print.
    let fprog_src = M"(lir v1 ptr 8 vec 0
sym @pos_f fn global
fn @pos_f
  sig (f64) -> f64
  retseed 256 0 0 0
b0(v0: f64):
  ret v0
)";
    let fp = Program::parse(fprog_src).unwrap();
    assert(fp.verify().is_ok(), "retseed 256 verifies on f64");
    assert_eq(fp.raw().bodies[0].seed_ret_flags, RET_FLOAT_NONEG0);
    let printed = fp.text();
    assert(printed.as_str().find("retseed 256 0 0 0") >= 0, "retseed 256 prints cleanly");
    let fp2 = Program::parse(&printed).unwrap();
    assert_eq(fp2.raw().bodies[0].seed_ret_flags, RET_FLOAT_NONEG0);

    // Verifier rejects invalid retseed flags, type mismatches, unordered ranges, and bad ret_rel.
    let bad_flags = Program::parse(
        "lir ptr 8 vec 0\nsym @f fn global\nfn @f\n  sig (i64) -> i64\n  retseed 512 0 0 0\nb0(v0: i64):\n  ret v0\n",
    );
    assert(bad_flags.is_err(), "unknown retseed flag rejects");

    let bad_nn = Program::parse(
        "lir ptr 8 vec 0\nsym @f fn global\nfn @f\n  sig (i64) -> i64\n  retseed 1 0 0 0\nb0(v0: i64):\n  ret v0\n",
    ).unwrap();
    assert(bad_nn.verify().is_err(), "RET_NONNULL on i64 rejects");

    let bad_bool = Program::parse(
        "lir ptr 8 vec 0\nsym @f fn global\nfn @f\n  sig (i64) -> i64\n  retseed 2 0 0 0\nb0(v0: i64):\n  ret v0\n",
    ).unwrap();
    assert(bad_bool.verify().is_err(), "RET_BOOL on i64 rejects");

    let bad_range = Program::parse(
        "lir ptr 8 vec 0\nsym @f fn global\nfn @f\n  sig (i64) -> i64\n  retseed 4 0 10 5\nb0(v0: i64):\n  ret v0\n",
    ).unwrap();
    assert(bad_range.verify().is_err(), "unordered retseed range lo > hi rejects");

    let bad_float = Program::parse(
        "lir ptr 8 vec 0\nsym @f fn global\nfn @f\n  sig (i64) -> i64\n  retseed 64 0 0 0\nb0(v0: i64):\n  ret v0\n",
    ).unwrap();
    assert(bad_float.verify().is_err(), "RET_FLOAT_FINITE on i64 rejects");

    let bad_rel = Program::parse(
        "lir ptr 8 vec 0\nsym @f fn global\nfn @f\n  sig (i64) -> i64\n  retseed 8 65541 0 0\nb0(v0: i64):\n  ret v0\n",
    ).unwrap();
    assert(bad_rel.verify().is_err(), "out-of-range retseed param rejects");

    let mut bad_pf = Program::parse(AXIOM_PROG).unwrap();
    bad_pf.raw_mut().bodies[0].pflags = 254;
    assert(bad_pf.verify().is_err(), "unknown pflags rejects");
}

@test
fn extern_summaries_roundtrip_verify_and_optimize() {
    let mut p = Program::parse(EXT_SUM_PROG).unwrap();
    assert(p.verify().is_ok(), "extern summaries verify");
    let t1 = p.text();
    assert(t1.as_str().find("summary @ext_pos fx 0 wargs 0x0 esc 0x0 ret 4 0 1 100") >= 0, "ext_pos summary prints");
    assert(t1.as_str().find("summary @ext_ptr fx 0 wargs 0x0 esc 0x0 ret 1 0 0 0") >= 0, "ext_ptr summary prints");
    let p2 = Program::parse(&t1).unwrap();
    assert_eq(p2.text().as_str(), t1.as_str());

    // Optimize at -O3: pure unused second call to @ext_pos, range check, and null check all fold away.
    let opts = OptOptions::for_host(3);
    assert(p.optimize(&opts).is_ok(), "optimize with extern summaries succeeds");
    let opt_txt = p.text();
    assert(opt_txt.as_str().find("panic") < 0, "proved extern range and nonnull fold both panics away");
    let first_call = opt_txt.as_str().find("call.i64 @ext_pos");
    assert(first_call >= 0, "used call to @ext_pos remains");
    let tail = opt_txt.as_str().slice((first_call + 17) as usize, opt_txt.len());
    assert(tail.find("call.i64 @ext_pos") < 0, "dead pure call to @ext_pos is eliminated");
    assert(opt_txt.as_str().find("call.ptr @ext_ptr") < 0, "dead pure call to @ext_ptr is eliminated");

    // Verifier rejects incompatible extern summary at call site (RET_NONNULL on i64 call).
    let bad_call = M"(lir ptr 8 vec 0
sym @ext_bad fn global ext
sym @caller fn global
summary @ext_bad fx 0 wargs 0x0 esc 0x0 ret 1 0 0 0
fn @caller
  sig () -> i64
b0:
  v0 = call.i64 @ext_bad() : () -> i64
  ret v0
)";
    let bc = Program::parse(bad_call).unwrap();
    assert(bc.verify().is_err(), "extern RET_NONNULL on i64 call rejects");

    // Verifier rejects unordered extern range.
    let bad_rng = M"(lir ptr 8 vec 0
sym @ext_bad fn global ext
summary @ext_bad fx 0 wargs 0x0 esc 0x0 ret 4 0 50 10
)";
    let br = Program::parse(bad_rng).unwrap();
    assert(br.verify().is_err(), "unordered extern summary range rejects");
}

@test
fn optimizer_folds_axioms_and_o0_strips_assumes() {
    // Unoptimized -O0 object emission must succeed even when O_ASSUME is present.
    let unopt = Program::parse(ASSUME_PROG).unwrap();
    assert(unopt.verify().is_ok(), "assume program verifies");
    let o0_elf = unopt.object("linux", "x86_64").unwrap();
    assert(o0_elf.len() > 4 && o0_elf[0] == 0x7F && o0_elf[1] == b'E', "-O0 x86_64 strips O_ASSUME");
    let o0_a64 = unopt.object("linux", "aarch64").unwrap();
    assert(o0_a64.len() > 4 && o0_a64[18] == 0xB7, "-O0 aarch64 strips O_ASSUME");

    // Optimizing at -O3 folds the branch guarded by `assume` and removes `panic`.
    let o3 = OptOptions::for_host(3);
    let mut opt_assume = Program::parse(ASSUME_PROG).unwrap();
    assert(opt_assume.optimize(&o3).is_ok(), "optimize assume program");
    assert(opt_assume.text().as_str().find("panic") < 0, "assume folds panic branch away");
    assert(opt_assume.text().as_str().find("assume") < 0, "assume instruction stripped");

    // Optimizing AXIOM_PROG at -O3 folds both range and rel checks away.
    let mut p = Program::parse(AXIOM_PROG).unwrap();
    assert(p.optimize(&o3).is_ok(), "optimize axiom program");
    assert(p.text().as_str().find("panic") < 0, "range and rel axioms fold both panics away");
    let args: [u64; 2] = [20, 25];
    let ev = p.evaluate("checked_div", args).unwrap();
    assert(!ev.trapped && ev.value == 4, "evaluated optimized function returns 20 / (25 - 20) = 4");

    // Cross-target object emission after optimization.
    let elf = p.object("linux", "x86_64").unwrap();
    assert(elf[0] == 0x7F && elf[1] == b'E', "ELF x86_64");
    let coff = p.object("windows", "x86_64").unwrap();
    assert(coff[0] == 0x64 && coff[1] == 0x86, "COFF x86_64");
    let macho = p.object("macos", "aarch64").unwrap();
    assert(macho[0] == 0xCF && macho[1] == 0xFA, "Mach-O arm64");

    // Native execution on host.
    if PLATFORM != Platform::Wasm {
        let lib = p.load().unwrap();
        let f = unsafe ((lib.symbol("checked_div").unwrap() as usize) as fn(i64, i64) i64);
        assert_eq(f(20, 25), 4);
    }
}

@test
fn check_axioms_traps_on_violations_and_survives_o3() {
    let o3 = OptOptions::for_host(3);
    let o2 = OptOptions::for_host(2);
    // 1. Entry range + rel: valid passes, invalid traps even after -O3.
    let mut p = Program::parse(AXIOM_PROG).unwrap();
    assert(p.check_axioms().is_ok(), "check_axioms on AXIOM_PROG");
    assert(p.optimize(&o3).is_ok(), "optimize after check_axioms");
    let ok_args: [u64; 2] = [20, 25];
    let ok_ev = p.evaluate("checked_div", ok_args).unwrap();
    assert(!ok_ev.trapped && ok_ev.value == 4, "valid inputs pass checked_div");
    let bad_range: [u64; 2] = [5, 25];
    let r_ev = p.evaluate("checked_div", bad_range).unwrap();
    assert(r_ev.trapped && r_ev.message.as_str().find("axiom violated: parameter range") >= 0, "range violation traps");
    let bad_rel: [u64; 2] = [30, 20];
    let rel_ev = p.evaluate("checked_div", bad_rel).unwrap();
    assert(
        rel_ev.trapped && rel_ev.message.as_str().find("axiom violated: parameter relation") >= 0,
        "rel violation traps",
    );

    // 2. O_ASSUME (cond, float, align).
    let mut ap = Program::parse(ASSUME_PROG).unwrap();
    assert(ap.check_axioms().is_ok(), "check_axioms on ASSUME_PROG");
    assert(ap.optimize(&o3).is_ok(), "optimize after check_axioms on ASSUME_PROG");
    let pos: [u64; 1] = [7];
    assert(!ap.evaluate("guard", pos).unwrap().trapped, "positive value passes assume");
    let zero: [u64; 1] = [0];
    let z_ev = ap.evaluate("guard", zero).unwrap();
    assert(z_ev.trapped && z_ev.message.as_str().find("axiom violated: assume") >= 0, "zero traps assume");

    let float_src = M"(lir v1 ptr 8 vec 0
sym @fcheck fn global
fn @fcheck
  sig (f64) -> f64
b0(v0: f64):
  assume.float.nonnan.finite.nonneg.noneg0 v0
  ret v0
)";
    let mut fp = Program::parse(float_src).unwrap();
    assert(fp.check_axioms().is_ok(), "check_axioms on float assume");
    assert(fp.optimize(&o3).is_ok(), "optimize checked float assume");
    let one_bits: [u64; 1] = [0x3FF0000000000000u64];
    assert(!fp.evaluate("fcheck", one_bits).unwrap().trapped, "+1.0 passes float assume");
    let neg0_bits: [u64; 1] = [0x8000000000000000u64];
    assert(fp.evaluate("fcheck", neg0_bits).unwrap().trapped, "-0.0 traps noneg0");
    let neg1_bits: [u64; 1] = [0xBFF0000000000000u64];
    assert(fp.evaluate("fcheck", neg1_bits).unwrap().trapped, "-1.0 traps nonneg");
    let inf_bits: [u64; 1] = [0x7FF0000000000000u64];
    assert(fp.evaluate("fcheck", inf_bits).unwrap().trapped, "+Inf traps finite");
    let nan_bits: [u64; 1] = [0x7FF8000000000000u64];
    assert(fp.evaluate("fcheck", nan_bits).unwrap().trapped, "NaN traps nonnan");

    // 3. Alignment assume + ref nonnull + frange + frel + bools + retseed.
    let complex_src = M"(lir v1 ptr 8 vec 0
sym @inner fn global
sym @driver fn global
fn @inner
  sig (ptr, i32, i8) -> i32
  ref p0 4 nonnull
  bool p2
  frange p0 +0 i32 s 10 20
  frel p0+0 p1 i32 s 2
  retseed 4 0 1 100
b0(v0: ptr, v1: i32, v2: i8):
  assume.align.8 v0
  v3 = load.i32 v0 align 2
  ret v3
fn @driver
  sig (i32, i32, i8, i64) -> i32
  slot s0 size 16 align 3
b0(v0: i32, v1: i32, v2: i8, v3: i64):
  v4 = slotaddr s0
  v5 = ptradd v4, v3 * 1
  store v0, v5 align 2
  v6 = call.i32 @inner(v5, v1, v2) : (ptr, i32, i8) -> i32
  ret v6
)";
    let mut cp = Program::parse(complex_src).unwrap();
    assert(cp.check_axioms().is_ok(), "check_axioms on complex axioms");
    assert(cp.optimize(&o2).is_ok(), "optimize checked complex axioms");
    // Valid: field=15 in [10,20], 15 < 30, bool=1, offset=0 (aligned 8), ret=15 in [1,100].
    let d_ok: [u64; 4] = [15, 30, 1, 0];
    let ev_ok = cp.evaluate("driver", d_ok).unwrap();
    assert(!ev_ok.trapped && ev_ok.value == 15, "valid complex axioms pass");
    // Violate bool parameter (2).
    let d_bool: [u64; 4] = [15, 30, 2, 0];
    let ev_bool = cp.evaluate("driver", d_bool).unwrap();
    assert(ev_bool.trapped && ev_bool.message.as_str().find("bool parameter") >= 0, "invalid bool traps");
    // Violate frange (5 not in [10,20]).
    let d_fr: [u64; 4] = [5, 30, 1, 0];
    let ev_fr = cp.evaluate("driver", d_fr).unwrap();
    assert(ev_fr.trapped && ev_fr.message.as_str().find("field range") >= 0, "invalid field range traps");
    // Violate frel (15 < 10 is false).
    let d_frel: [u64; 4] = [15, 10, 1, 0];
    let ev_frel = cp.evaluate("driver", d_frel).unwrap();
    assert(ev_frel.trapped && ev_frel.message.as_str().find("field relation") >= 0, "invalid field rel traps");
    // Violate align.8 (offset = 4).
    let d_align: [u64; 4] = [15, 30, 1, 4];
    let ev_align = cp.evaluate("driver", d_align).unwrap();
    assert(ev_align.trapped && ev_align.message.as_str().find("assume.align") >= 0, "misaligned pointer traps");

    // 4. Return retseed violation traps.
    let ret_src = M"(lir v1 ptr 8 vec 0
sym @ret_ok fn global
fn @ret_ok
  sig (i64) -> i64
  retseed 4 0 1 10
b0(v0: i64):
  ret v0
)";
    let mut rp = Program::parse(ret_src).unwrap();
    assert(rp.check_axioms().is_ok(), "check_axioms on retseed");
    assert(rp.optimize(&o3).is_ok(), "optimize checked retseed");
    let r_good: [u64; 1] = [5];
    assert(!rp.evaluate("ret_ok", r_good).unwrap().trapped, "in-range return passes");
    let r_bad: [u64; 1] = [25];
    let ev_rb = rp.evaluate("ret_ok", r_bad).unwrap();
    assert(ev_rb.trapped && ev_rb.message.as_str().find("retseed range") >= 0, "out-of-range return traps");

    // 5. Extern summary postcondition traps emitted by check_axioms survive -O3.
    let mut ep = Program::parse(EXT_SUM_PROG).unwrap();
    assert(ep.check_axioms().is_ok(), "check_axioms on extern summaries");
    assert(ep.optimize(&o3).is_ok(), "optimize checked extern summaries");
    let etxt = ep.text();
    assert(etxt.as_str().find("axiom violated: extern summary range") >= 0, "extern range trap survives -O3");
    assert(etxt.as_str().find("axiom violated: extern summary nonnull") >= 0, "extern nonnull trap survives -O3");
}

@test
fn programmatic_fn_builder_builds_axioms_optimizes_and_runs() {
    let o3 = OptOptions::for_host(3);
    let mut p = Program::new(8);
    let _ = p.declare_fn("ext_len", false, true).unwrap();
    let es = ExtSummary {
        fx: 0,
        ret_flags: RET_RANGE,
        ret_rel: 0,
        wargs: 0,
        esc: 0,
        ret_lo: 1,
        ret_hi: 1000,
        rel0: 0,
        rel1: 0,
    };
    assert(p.set_ext_summary("ext_len", es).is_ok(), "attach extern summary");

    let params: [u8; 2] = [T_I64, T_I64];
    let mut fb = p.begin_fn("safe_diff", params, T_I64).unwrap();
    fb.add_range(0, true, 1, 1000);
    fb.add_rel(0, 1, true, REL_LT);
    fb.set_total(true);
    fb.set_ret_seed(RET_RANGE, 0, 1, 1000);

    let x = fb.param(0, 0);
    let y = fb.param(0, 1);
    let cmp = fb.icmp(C_SGE, x, y);
    let no_t: [u8; 0] = [];
    let no_v: [u32; 0] = [];
    let trap = fb.add_block(no_t);
    let ok = fb.add_block(no_t);
    fb.br(cmp, trap, no_v, ok, no_v);

    fb.begin_block(trap);
    fb.panic(&mut p, "x must be < y");

    fb.begin_block(ok);
    let diff = fb.binop(OP_SUB, T_I64, ARITH_NSW, y, x);
    fb.ret(diff);
    assert(p.finish_fn(fb).is_ok(), "finish built function");
    assert(p.verify().is_ok(), "built program verifies");

    // Checked copy traps on invalid args even after -O3.
    let mut checked = Program::parse(p.text().as_str()).unwrap();
    assert(checked.check_axioms().is_ok(), "check built axioms");
    assert(checked.optimize(&o3).is_ok(), "optimize checked built program");
    let bad: [u64; 2] = [50, 20];
    assert(checked.evaluate("safe_diff", bad).unwrap().trapped, "checked built program traps");

    // Optimized copy folds the panic away using the proved axioms.
    assert(p.optimize(&o3).is_ok(), "optimize built program");
    assert(p.text().as_str().find("panic") < 0, "built axioms fold panic away");
    let good: [u64; 2] = [10, 42];
    let ev = p.evaluate("safe_diff", good).unwrap();
    assert(!ev.trapped && ev.value == 32, "built program evaluates to 32");
    if PLATFORM != Platform::Wasm {
        let lib = p.load().unwrap();
        let f = unsafe ((lib.symbol("safe_diff").unwrap() as usize) as fn(i64, i64) i64);
        assert_eq(f(10, 42), 32);
    }
}

@test
fn programmatic_fn_builder_full_instruction_and_axiom_surface() {
    let mut p = Program::new(8);
    let init: [u8; 4] = [42, 0, 0, 0];
    let _ = p.declare_data("const_tab", true, true, init, 2).unwrap();

    // Helper void function exercising `jmp`, `ret_void`, `store`, `load`, `assume_align`, `set_ref_param`, `set_bool_param`, `add_field_range`, `add_field_rel`, `unreachable`.
    let hp: [u8; 3] = [T_PTR, T_I32, T_I8];
    let mut hb = p.begin_fn("touch", hp, T_NONE).unwrap();
    hb.set_ref_param(0, 4, true, false, true);
    hb.set_bool_param(2);
    hb.add_field_range(0, 0, T_I32, true, 0, 100);
    hb.add_field_rel(true, 0, 0, false, 1, 0, T_I32, true, REL_LE);
    let ptr = hb.param(0, 0);
    let val = hb.param(0, 1);
    let flag = hb.param(0, 2);
    hb.assume_align(ptr, 2);
    let no_t: [u8; 0] = [];
    let no_v: [u32; 0] = [];
    let body_b = hb.add_block(no_t);
    let dead_b = hb.add_block(no_t);
    hb.jmp(body_b, no_v);
    hb.begin_block(body_b);
    let old = hb.load(T_I32, ptr, 0, 2);
    let c0 = hb.iconst(T_I32, 0);
    let ok = hb.icmp(C_SGE, old, c0);
    hb.assume_cond(ok);
    let z8 = hb.iconst(T_I8, 0);
    let fcond = hb.icmp(C_NE, flag, z8);
    let done_b = hb.add_block(no_t);
    hb.br(fcond, done_b, no_v, dead_b, no_v);
    hb.begin_block(done_b);
    hb.store(val, ptr, 0, 2);
    hb.ret_void();
    hb.begin_block(dead_b);
    hb.unreachable();
    assert(p.finish_fn(hb).is_ok(), "finish touch helper");

    // Function exercising `add_ret_range`, `add_ret_rel`, `encode_ret_rel`, `fconst`, `fcmp`, `assume_float`, `call`.
    let fp: [u8; 2] = [T_I64, T_F64];
    let mut fb = p.begin_fn("score", fp, T_I64).unwrap();
    fb.add_range(0, true, 1, 50);
    fb.add_ret_range(true, 1, 100);
    fb.add_ret_rel(0, true, true, REL_LE);
    fb.set_ret_seed(RET_RANGE | RET_REL, encode_ret_rel(C_SLE, 0), 1, 100);
    let n = fb.param(0, 0);
    let x = fb.param(0, 1);
    fb.assume_float(x, AF_NONNAN | AF_FINITE | AF_NONNEG | AF_NO_NEG0);
    let fz = fb.fconst(T_F64, 0);
    let fcmp = fb.fcmp(C_OGE, x, fz);
    fb.assume_cond(fcmp);
    fb.ret(n);
    assert(p.finish_fn(fb).is_ok(), "finish score function");

    // Wrapper calling `score` via `FnBuilder::call`.
    let wp: [u8; 1] = [T_I64];
    let mut wb = p.begin_fn("run_score", wp, T_I64).unwrap();
    let one_f = wb.fconst(T_F64, 0x3FF0000000000000u64);
    let args: [u32; 2] = [wb.param(0, 0), one_f];
    let res = wb.call(&p, "score", fp, T_I64, args).unwrap();
    wb.ret(res);
    assert(p.finish_fn(wb).is_ok(), "finish run_score wrapper");

    assert(p.verify().is_ok(), "full surface program verifies");
    assert(p.check_axioms().is_ok(), "check_axioms on full surface program");
    let o2 = OptOptions::for_host(2);
    assert(p.optimize(&o2).is_ok(), "optimize full surface program");
    let good: [u64; 1] = [25];
    let ev = p.evaluate("run_score", good).unwrap();
    assert(!ev.trapped && ev.value == 25, "run_score(25) returns 25");
    let bad: [u64; 1] = [99];
    assert(p.evaluate("run_score", bad).unwrap().trapped, "run_score(99) traps on entry range");
}

@test
fn cli_lir_subcommand_verifies_checks_optimizes_and_emits_object() {
    if cli::on_wasm() {
        return;
    }
    let proj = cli::proj_new();
    proj.mkfile("ok.lir", AXIOM_PROG);
    proj.mkfile(
        "bad.lir",
        "lir ptr 8 vec 0\nsym @f fn global\nfn @f\n  sig (i64) -> i64\n  retseed 1 0 0 0\nb0(v0: i64):\n  ret v0\n",
    );

    let r_ver = cli::superc_in(proj.dir(), "lir --verify-only ok.lir");
    assert(r_ver.ok(), "super-c lir --verify-only ok.lir succeeds");

    let r_bad = cli::superc_in(proj.dir(), "lir --verify-only bad.lir");
    assert(
        r_bad.exit != 0 && r_bad.out_has("retseed nonnull requires a pointer return type"),
        "super-c lir --verify-only bad.lir fails with expected verifier diagnostic",
    );

    let r_opt = cli::superc_in(proj.dir(), "lir -O3 --emit-lir ok.lir -o opt.lir");
    assert(r_opt.ok(), "super-c lir -O3 --emit-lir succeeds");
    let opt_txt = cli::read_text(format("{}/opt.lir", proj.dir()).as_str());
    assert(opt_txt.as_str().find("fn @checked_div") >= 0 && opt_txt.as_str().find("panic") < 0, "CLI -O3 folds panics");

    let r_chk = cli::superc_in(proj.dir(), "lir -O3 --check-axioms --emit-lir ok.lir -o checked.lir");
    assert(r_chk.ok(), "super-c lir --check-axioms succeeds");
    let chk_txt = cli::read_text(format("{}/checked.lir", proj.dir()).as_str());
    assert(chk_txt.as_str().find("axiom violated:") >= 0, "CLI --check-axioms inserts runtime traps");

    let r_obj = cli::superc_in(proj.dir(), "lir -O2 --target=linux --arch=x86_64 ok.lir -o out.o");
    assert(r_obj.ok(), "super-c lir emits cross-target ELF object");
    let obj_bytes = cli::read_text(format("{}/out.o", proj.dir()).as_str());
    assert(
        obj_bytes.len() > 4 && obj_bytes.as_str().byte_at(0) == 0x7F && obj_bytes.as_str().byte_at(1) == b'E',
        "CLI emitted ELF magic",
    );
}

fn srv_call(sv: &mut pr::Server, id: i64, method: str, params: json::JSON) json::JSON {
    let mut o = json::JSON::object();
    o.emplace("id", json::JSON::integer(id));
    o.emplace("method", json::JSON::str(method));
    o.emplace("params", params);
    let none = ses::RequestOptions::none();
    let r = sv.handle(o.dump().as_str(), &none);
    return json::parse(&r).unwrap();
}

@test
fn tool_server_lir_capability_handles_verify_check_optimize_and_object() {
    assert_eq(pr::cap_bit("lir"), pr::CAP_LIR);

    let cfg = pr::Launch {
        std_dir: String::from_str("std"),
        grantable: pr::CAP_ALL,
        roots: Vector::<String>::new(),
        max_frame: 1 << 20,
        max_workspaces: 1,
    };

    // Without granting "lir", lir.verify rejects with UnsupportedCapability.
    let mut sv_no = pr::Server::new(cfg);
    let mut hp_no = json::JSON::object();
    hp_no.emplace("protocol_versions", json::parse("[1]").unwrap());
    hp_no.emplace("client", json::JSON::str("test"));
    hp_no.emplace("required", json::parse("[\"session\"]").unwrap());
    let _ = srv_call(&mut sv_no, 1, "hello", hp_no);
    let mut vp_no = json::JSON::object();
    vp_no.emplace("text", json::JSON::str(AXIOM_PROG));
    let r_no = srv_call(&mut sv_no, 2, "lir.verify", vp_no);
    assert_eq(r_no.at_key("error").value_str("code"), "unsupported_capability");

    // With "lir" granted: verify, check_axioms, optimize, and object (binary payload).
    let cfg2 = pr::Launch {
        std_dir: String::from_str("std"),
        grantable: pr::CAP_ALL,
        roots: Vector::<String>::new(),
        max_frame: 1 << 20,
        max_workspaces: 1,
    };
    let mut sv = pr::Server::new(cfg2);
    let mut hp = json::JSON::object();
    hp.emplace("protocol_versions", json::parse("[1]").unwrap());
    hp.emplace("client", json::JSON::str("test"));
    hp.emplace("required", json::parse("[\"lir\"]").unwrap());
    let hr = srv_call(&mut sv, 1, "hello", hp);
    assert(hr.value("error").is_none(), "hello grants lir capability");

    let mut vp = json::JSON::object();
    vp.emplace("text", json::JSON::str(AXIOM_PROG));
    let vr = srv_call(&mut sv, 2, "lir.verify", vp);
    assert(vr.value("error").is_none(), "lir.verify succeeds");
    assert_eq(vr.at_key("result").value_i64("schema_version", -1), 1);

    let mut cp = json::JSON::object();
    cp.emplace("text", json::JSON::str(AXIOM_PROG));
    let cr = srv_call(&mut sv, 3, "lir.check_axioms", cp);
    assert(cr.value("error").is_none(), "lir.check_axioms succeeds");
    assert(cr.at_key("result").value_str("text").find("axiom violated:") >= 0, "lir.check_axioms inserts traps");

    let mut op = json::JSON::object();
    op.emplace("text", json::JSON::str(AXIOM_PROG));
    op.emplace("opt_level", json::JSON::integer(3));
    let or = srv_call(&mut sv, 4, "lir.optimize", op);
    assert(or.value("error").is_none(), "lir.optimize succeeds");
    assert(or.at_key("result").value_str("text").find("panic") < 0, "lir.optimize folds panics");

    let mut bp = json::JSON::object();
    bp.emplace("text", json::JSON::str(AXIOM_PROG));
    bp.emplace("opt_level", json::JSON::integer(2));
    bp.emplace("os", json::JSON::str("linux"));
    bp.emplace("isa", json::JSON::str("x86_64"));
    let br = srv_call(&mut sv, 5, "lir.object", bp);
    assert(br.value("error").is_none(), "lir.object succeeds");
    let nbytes = br.at_key("result").value_i64("bytes", -1);
    let payload = sv.take_payload();
    assert_eq(payload.len() as i64, nbytes);
    assert(payload.len() > 4 && payload[0] == 0x7F && payload[1] == b'E', "lir.object returns ELF payload");
}
