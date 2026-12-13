// Focused LIR inliner regression tests: modeled wrapping/bit-count helpers (`Ic::WRAP`/`Ic::BITS`),
// slow-path protection for small fast-path wrappers (`Vector::push` -> `reserve`), `IL_SOLE` rare-block
// gating, and medium single-caller / compact warm-leaf inlining at `FAST`.
import lir::ir as *;
import lir::verify as verify;
import lir::print as lprint;
import lir::parse as lparse;
import lir::eval as leval;
import lir::opt as lopt;
import lir::run as lrun;
import lir::inline as il;
import lir::loops as lu;

fn verified(p: &Package) {
    let mut v = verify::Verifier::new();
    for i in 0..p.syms.len() {
        let s = p.syms[i];
        if s.def != NONE && s.kind == SK_FUNC {
            let b = &p.bodies[s.def as usize];
            assert(v.check(p, p.spell(s.name), b) && v.check_calls(p, p.spell(s.name), b), v.err.as_str());
        }
    }
}

fn opt_with_budget(text: str, inl: il::Budget) (Package, Package) {
    let mut err = String::new();
    let q = lparse::parse(text, &mut err);
    assert(q.is_some(), err.as_str());
    let before = q.unwrap();
    let mut after = lparse::parse(text, &mut err).unwrap();
    let none = Vector::<bool>::new();
    let bu = lu::Budgets {
        peel: 0,
        partial: 0,
        version: 0,
        version_checks: u32::MAX,
        unswitch: 0,
        rotate: 0,
        vector: 0,
        interleave: 0,
        fin: 0,
    };
    lrun::optimize(&mut after, &none, lopt::Config { inline: inl, loops: bu });
    verified(&after);
    return (before, after);
}

fn text_of(p: &Package, name: str) String {
    let s = p.find_symbol(name);
    assert(s != NONE, name);
    let mut out = String::new();
    lprint::print_body(p, name, &p.bodies[p.syms[s as usize].def as usize], &mut out);
    return out;
}

fn same_eval(before: &Package, after: &Package, name: str, args: []u64) u64 {
    let mut e0 = leval::Eval::new(before);
    let mut e1 = leval::Eval::new(after);
    let r0 = e0.run(before.find_symbol(name), args);
    let r1 = e1.run(after.find_symbol(name), args);
    assert_eq(r0.kind, leval::EV_OK);
    assert_eq(r1.kind, leval::EV_OK);
    assert_eq(r1.value, r0.value);
    return r1.value;
}

// `Ic::WRAP` (`sc_wadd64`/`sc_wsub64`/`sc_wmul64`) and `Ic::BITS` (`sc_ctz64`) bodies inline into
// callers while `leval::modeled` stays true for the evaluator and runtime/allocator/panic hooks
// (`malloc`, `__sc_panic`) still stay out of line.
@test
fn wrap_and_bits_inline_while_runtime_hooks_stay_calls() {
    assert(leval::modeled("sc_wadd64"));
    assert(leval::modeled("sc_wsub64"));
    assert(leval::modeled("sc_wmul64"));
    assert(leval::modeled("sc_ctz64"));
    assert(!leval::keep_call("sc_wadd64"));
    assert(!leval::keep_call("sc_wsub64"));
    assert(!leval::keep_call("sc_wmul64"));
    assert(!leval::keep_call("sc_ctz64"));
    assert(!leval::keep_call("sc_clz64"));
    assert(!leval::keep_call("sc_popcount64"));
    assert(leval::keep_call("malloc"));
    assert(leval::keep_call("realloc"));
    assert(leval::keep_call("__sc_panic"));
    assert(leval::keep_call("__sc_preempt_check"));
    assert(leval::is_alloc("malloc"));
    assert(leval::is_alloc("sc_lk_realloc"));
    assert(!leval::is_alloc("free"));
    assert(!leval::is_alloc("sc_wmul64"));
    assert(leval::is_trap("__sc_index_bounds"));
    assert(leval::is_trap("__sc_panic"));
    assert(!leval::is_trap("sc_wmul64"));

    let lir = M"(lir ptr 8
sym @sc_wadd64 fn global
sym @sc_wsub64 fn global
sym @sc_wmul64 fn global
sym @sc_ctz64 fn global
sym @malloc fn global
sym @__sc_panic fn global
sym @arith_driver fn global noinline
sym @hooks_driver fn global noinline
fn @sc_wadd64
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = add.i64 v0, v1
  ret v2
fn @sc_wsub64
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = sub.i64 v0, v1
  ret v2
fn @sc_wmul64
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = mul.i64 v0, v1
  ret v2
fn @sc_ctz64
  sig (i64) -> i32
b0(v0: i64):
  v1 = ctz.i64 v0
  v2 = trunc.i32 v1
  ret v2
fn @malloc
  sig (i64) -> ptr
b0(v0: i64):
  v1 = inttoptr.ptr v0
  ret v1
fn @__sc_panic
  sig (ptr) -> void
b0(v0: ptr):
  unreachable
fn @arith_driver
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = call.i64 @sc_wmul64(v0, v1) : (i64, i64) -> i64
  v3 = call.i64 @sc_wadd64(v2, v0) : (i64, i64) -> i64
  v4 = call.i64 @sc_wsub64(v3, v1) : (i64, i64) -> i64
  v5 = call.i32 @sc_ctz64(v4) : (i64) -> i32
  v6 = zext.i64 v5
  v7 = add.i64 v4, v6
  ret v7
fn @hooks_driver
  sig (i64, i64) -> ptr
b0(v0: i64, v1: i64):
  v2 = call.ptr @malloc(v0) : (i64) -> ptr
  v3 = iconst.i64 0
  v4 = icmp.eq v1, v3
  br v4, b1, b2
b1:
  call @__sc_panic(v2) : (ptr) -> void
  unreachable
b2:
  ret v2
)";
    let (before, after) = opt_with_budget(lir, il::FAST);
    let arith = text_of(&after, "arith_driver");
    assert(!arith.contains("call.i64 @sc_wadd64"), arith.as_str());
    assert(!arith.contains("call.i64 @sc_wsub64"), arith.as_str());
    assert(!arith.contains("call.i64 @sc_wmul64"), arith.as_str());
    assert(!arith.contains("call.i32 @sc_ctz64"), arith.as_str());
    let hooks = text_of(&after, "hooks_driver");
    assert(hooks.contains("call.ptr @malloc"), hooks.as_str());
    assert(hooks.contains("call @__sc_panic"), hooks.as_str());
    let args: [u64; 2] = [7, 5];
    let got = same_eval(&before, &after, "arith_driver", args[0..2]);
    // 7 * 5 + 7 - 5 = 37 (odd -> ctz == 0), result == 37.
    assert_eq(got, 37u64);
    let args2: [u64; 2] = [6, 4];
    let got2 = same_eval(&before, &after, "arith_driver", args2[0..2]);
    // 6 * 4 + 6 - 4 = 26 = 0b11010 -> ctz == 1, result == 27.
    assert_eq(got2, 27u64);
}

// Without `unlikely` / `BLOCK_RARE` hints, a small `Vector::push`-shaped wrapper must not inline an
// allocating `Vector::reserve`-shaped slow path (even at `FAST` or when `reserve` is `IL_SOLE`),
// so `push` stays small and inlines into its own callers.
@test
fn push_wrapper_does_not_inline_allocating_reserve_without_rare_hint() {
    let lir = M"(lir ptr 8
sym @realloc fn global
sym @reserve fn local
sym @push fn global
sym @caller1 fn global noinline
sym @caller2 fn global noinline
sym @drive fn global
fn @reserve
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = load.i64 v0+16 align 3
  v3 = iconst.i64 8
  v4 = shl.i64 v2, v3
  v5 = add.i64 v2, v1
  v6 = add.i64 v5, v5
  v7 = icmp.ult v6, v3
  v8 = select.i64 v7, v3, v6
  v9 = iconst.i64 3
  v10 = shl.i64 v8, v9
  v11 = load.ptr v0 align 3
  v12 = call.ptr @realloc(v11, v10) : (ptr, i64) -> ptr
  v13 = xor.i64 v4, v5
  v14 = add.i64 v13, v8
  v15 = xor.i64 v14, v10
  v16 = add.i64 v15, v2
  v17 = xor.i64 v16, v1
  v18 = add.i64 v17, v3
  v19 = xor.i64 v18, v9
  v20 = add.i64 v19, v8
  v21 = sub.i64 v20, v20
  v22 = add.i64 v8, v21
  store v12, v0 align 3
  store v22, v0+16 align 3
  ret
fn @push
  sig (ptr, i64) -> void
b0(v0: ptr, v1: i64):
  v2 = load.i64 v0+8 align 3
  v3 = load.i64 v0+16 align 3
  v4 = icmp.eq v2, v3
  br v4, b1, b2
b1:
  v5 = iconst.i64 1
  call @reserve(v0, v5) : (ptr, i64) -> void
  jmp b2
b2:
  v6 = load.ptr v0 align 3
  v7 = iconst.i64 3
  v8 = shl.i64 v2, v7
  v9 = ptradd v6, v8 * 1
  store v1, v9 align 3
  v10 = iconst.i64 1
  v11 = add.i64 v2, v10
  store v11, v0+8 align 3
  ret
fn @caller1
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  call @push(v0, v1) : (ptr, i64) -> void
  v2 = load.i64 v0+8 align 3
  ret v2
fn @caller2
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = iconst.i64 7
  v3 = add.i64 v1, v2
  call @push(v0, v3) : (ptr, i64) -> void
  v4 = load.i64 v0+8 align 3
  ret v4
fn @drive
  sig (i64) -> i64
  slot s0 size 24 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = iconst.i64 0
  v3 = inttoptr.ptr v2
  store v3, v1 align 3
  store v2, v1+8 align 3
  store v2, v1+16 align 3
  v4 = call.i64 @caller1(v1, v0) : (ptr, i64) -> i64
  v5 = call.i64 @caller2(v1, v0) : (ptr, i64) -> i64
  v6 = load.ptr v1 align 3
  v7 = load.i64 v6 align 3
  v8 = load.i64 v6+8 align 3
  v9 = add.i64 v4, v5
  v10 = add.i64 v9, v7
  v11 = add.i64 v10, v8
  ret v11
)";
    let (before, after) = opt_with_budget(lir, il::FAST);
    let push_txt = text_of(&after, "push");
    let c1 = text_of(&after, "caller1");
    let c2 = text_of(&after, "caller2");
    assert(push_txt.contains("call @reserve"), push_txt.as_str());
    assert(!push_txt.contains("call.ptr @realloc"), push_txt.as_str());
    assert(!c1.contains("call @push") && c1.contains("call @reserve"), c1.as_str());
    assert(!c2.contains("call @push") && c2.contains("call @reserve"), c2.as_str());
    let args: [u64; 1] = [10];
    // caller1 pushes 10 (len 1), caller2 pushes 17 (len 2): 1 + 2 + 10 + 17 = 30.
    let got = same_eval(&before, &after, "drive", args[0..1]);
    assert_eq(got, 30u64);
}

// `IL_SOLE` with a caller slot argument (`sole_slot`) must still respect `BLOCK_RARE` (`unlikely`)
// and never pull a large sole callee into a rare block.
@test
fn sole_slot_respects_rare_block() {
    let mut lir = String::new();
    lir.push_str(
        "lir ptr 8\nsym @rare_slow fn local\nsym @wrap fn global noinline\nfn @rare_slow\n  sig (ptr, i64) -> i64\nb0(v0: ptr, v1: i64):\n  v2 = load.i64 v0 align 3\n",
    );
    let mut prev: u32 = 2;
    for k in 0..45u32 {
        let cur = prev + 1;
        let op = if (k & 1) == 0 {
            "add.i64"
        } else {
            "xor.i64"
        };
        lir.push_str(format("  v{} = {} v{}, v1\n", cur, op, prev).as_str());
        prev = cur;
    }
    lir.push_str(format("  store v{}, v0 align 3\n  ret v{}\n", prev, prev).as_str());
    lir.push_str(
        "fn @wrap\n  sig (i64, i64) -> i64\n  slot s0 size 8 align 3\nb0(v0: i64, v1: i64):\n  v2 = slotaddr s0\n  store v0, v2 align 3\n  v3 = iconst.i64 0\n  v4 = icmp.ne v1, v3\n  br v4, b1, b2\nb1: unlikely\n  v5 = call.i64 @rare_slow(v2, v1) : (ptr, i64) -> i64\n  jmp b2\nb2:\n  v6 = load.i64 v2 align 3\n  ret v6\n",
    );
    let (before, after) = opt_with_budget(&lir, il::FAST);
    let wt = text_of(&after, "wrap");
    assert(wt.contains("call.i64 @rare_slow"), wt.as_str());
    let fast_args: [u64; 2] = [9, 0];
    assert_eq(same_eval(&before, &after, "wrap", fast_args[0..2]), 9u64);
    let slow_args: [u64; 2] = [9, 3];
    let _ = same_eval(&before, &after, "wrap", slow_args[0..2]);
}

// A medium single-caller (`IL_SOLE`) helper above `FAST.warm` (60 insts) and within `FAST.all` (240)
// called unconditionally from a non-small caller inlines at `FAST`.
@test
fn sole_medium_helper_inlines_into_large_caller_at_fast() {
    let mut lir = String::new();
    lir.push_str(
        "lir ptr 8\nsym @med_sole fn local\nsym @big_caller fn global noinline\nfn @med_sole\n  sig (ptr, i64) -> i64\nb0(v0: ptr, v1: i64):\n  v2 = load.i64 v0 align 3\n",
    );
    let mut prev: u32 = 2;
    // ~200 insts (> FAST.warm = 60, <= FAST.all = 240).
    for k in 0..200u32 {
        let cur = prev + 1;
        let op = if (k & 1) == 0 {
            "add.i64"
        } else {
            "xor.i64"
        };
        lir.push_str(format("  v{} = {} v{}, v1\n", cur, op, prev).as_str());
        prev = cur;
    }
    lir.push_str(format("  store v{}, v0 align 3\n  ret v{}\n", prev, prev).as_str());
    lir.push_str("fn @big_caller\n  sig (ptr, i64) -> i64\nb0(v0: ptr, v1: i64):\n  v2 = load.i64 v0 align 3\n");
    let mut cp: u32 = 2;
    // > FAST.warm (60) so caller is `!c_small`.
    for k in 0..70u32 {
        let cur = cp + 1;
        let op = if (k & 1) == 0 {
            "add.i64"
        } else {
            "xor.i64"
        };
        lir.push_str(format("  v{} = {} v{}, v1\n", cur, op, cp).as_str());
        cp = cur;
    }
    let c1 = cp + 1;
    let c2 = cp + 2;
    lir.push_str(format("  v{} = call.i64 @med_sole(v0, v{}) : (ptr, i64) -> i64\n", c1, cp).as_str());
    lir.push_str(format("  v{} = add.i64 v{}, v{}\n  ret v{}\n", c2, c1, cp, c2).as_str());
    lir.push_str(
        "sym @drive fn global\nfn @drive\n  sig (i64) -> i64\n  slot s0 size 8 align 3\nb0(v0: i64):\n  v1 = slotaddr s0\n  store v0, v1 align 3\n  v2 = call.i64 @big_caller(v1, v0) : (ptr, i64) -> i64\n  ret v2\n",
    );
    let (before, after) = opt_with_budget(&lir, il::FAST);
    let bc = text_of(&after, "big_caller");
    assert(!bc.contains("call.i64 @med_sole"), bc.as_str());
    let args: [u64; 1] = [13];
    let _ = same_eval(&before, &after, "drive", args[0..1]);
}

// A compact warm-leaf helper (`<= 64` insts, `warm_ops <= 40`, like `lir::ir::int_bits`) inlines
// into a non-loop block of a large caller (`size > 700`) at `FAST`, even when `cap_large` steps
// non-leaf sites down to `SPEED`.
@test
fn compact_warm_leaf_inlines_into_large_caller_at_fast() {
    let mut lir = String::new();
    lir.push_str(
        "lir ptr 8\nsym @compact_leaf fn global\nsym @huge_caller fn global noinline\nsym @other fn global noinline\n",
    );
    // 48 insts total (12 iconsts + 35 ops + ret => total 48 <= 64, warm_ops 35 <= 40, warm > 40).
    lir.push_str("fn @compact_leaf\n  sig (i64, i64) -> i64\nb0(v0: i64, v1: i64):\n");
    let mut cur: u32 = 2;
    for k in 0..12u32 {
        lir.push_str(format("  v{} = iconst.i64 {}\n", cur, k + 3).as_str());
        cur += 1;
    }
    let mut acc: u32 = 0;
    for k in 0..35u32 {
        let rhs = if k % 3 == 0 {
            2 + k % 12
        } else {
            1u32
        };
        let op = if (k & 1) == 0 {
            "add.i64"
        } else {
            "xor.i64"
        };
        lir.push_str(format("  v{} = {} v{}, v{}\n", cur, op, acc, rhs).as_str());
        acc = cur;
        cur += 1;
    }
    lir.push_str(format("  ret v{}\n", acc).as_str());
    // Second caller so `@compact_leaf` is not `IL_SOLE`.
    lir.push_str(
        "fn @other\n  sig (i64, i64) -> i64\nb0(v0: i64, v1: i64):\n  v2 = call.i64 @compact_leaf(v0, v1) : (i64, i64) -> i64\n  ret v2\n",
    );
    // Large caller (> 720 insts) calling `@compact_leaf` in a non-entry, non-loop block `b1`.
    lir.push_str(
        "fn @huge_caller\n  sig (i64, i64) -> i64\nb0(v0: i64, v1: i64):\n  v2 = iconst.i64 0\n  v3 = icmp.ne v0, v2\n  br v3, b1, b2\nb1:\n",
    );
    let mut hc: u32 = 4;
    let mut hacc: u32 = 1;
    for k in 0..720u32 {
        let op = if (k & 1) == 0 {
            "add.i64"
        } else {
            "xor.i64"
        };
        lir.push_str(format("  v{} = {} v{}, v0\n", hc, op, hacc).as_str());
        hacc = hc;
        hc += 1;
    }
    lir.push_str(format("  v{} = call.i64 @compact_leaf(v{}, v1) : (i64, i64) -> i64\n", hc, hacc).as_str());
    lir.push_str(format("  ret v{}\nb2:\n  ret v1\n", hc).as_str());
    let (before, after) = opt_with_budget(&lir, il::FAST);
    let htxt = text_of(&after, "huge_caller");
    assert(!htxt.contains("call.i64 @compact_leaf"), htxt.as_str());
    let args: [u64; 2] = [5, 11];
    let _ = same_eval(&before, &after, "huge_caller", args[0..2]);
}

// A medium sole-caller (`IL_SOLE`) helper (~260 insts) called inside a warm loop of a large caller
// (~3200 insts, above the 3000 ceiling for large sole callees but within 6000) inlines at `SPEED` and
// `FAST`, while an oversized sole helper (> 400 insts) in the same large caller stays out-of-line.
@test
fn sole_loop_helper_inlines_into_large_caller() {
    let mut lir = String::new();
    lir.push_str("lir ptr 8\nsym @loop_sole fn local\nsym @big_sole fn local\nsym @large_loop fn global noinline\n");
    // `@loop_sole`: ~260 insts (<= 300 at SPEED, <= 400 at FAST).
    lir.push_str("fn @loop_sole\n  sig (i64, i64) -> i64\nb0(v0: i64, v1: i64):\n");
    let mut p1: u32 = 0;
    let mut nxt: u32 = 2;
    for k in 0..255u32 {
        let op = if (k & 1) == 0 {
            "add.i64"
        } else {
            "xor.i64"
        };
        lir.push_str(format("  v{} = {} v{}, v1\n", nxt, op, p1).as_str());
        p1 = nxt;
        nxt += 1;
    }
    lir.push_str(format("  ret v{}\n", p1).as_str());
    // `@big_sole`: ~430 insts (> 400 cap for callers > 3000 insts).
    lir.push_str("fn @big_sole\n  sig (i64, i64) -> i64\nb0(v0: i64, v1: i64):\n");
    let mut p2: u32 = 0;
    let mut nxt2: u32 = 2;
    for k in 0..430u32 {
        let op = if (k & 1) == 0 {
            "add.i64"
        } else {
            "xor.i64"
        };
        lir.push_str(format("  v{} = {} v{}, v1\n", nxt2, op, p2).as_str());
        p2 = nxt2;
        nxt2 += 1;
    }
    lir.push_str(format("  ret v{}\n", p2).as_str());
    // `@large_loop`: ~3200 insts before the loop, calling both `@loop_sole` and `@big_sole` inside the loop.
    lir.push_str(
        "fn @large_loop\n  sig (i64, i64) -> i64\nb0(v0: i64, v1: i64):\n  v2 = iconst.i64 0\n  v3 = iconst.i64 1\n",
    );
    let mut acc: u32 = 1;
    let mut lc: u32 = 4;
    for k in 0..3200u32 {
        let op = if (k & 1) == 0 {
            "add.i64"
        } else {
            "xor.i64"
        };
        lir.push_str(format("  v{} = {} v{}, v0\n", lc, op, acc).as_str());
        acc = lc;
        lc += 1;
    }
    let iv = lc;
    let av = lc + 1;
    let c1 = lc + 2;
    let c2 = lc + 3;
    let ni = lc + 4;
    let cond = lc + 5;
    lir.push_str(format("  jmp b1(v2, v{})\nb1(v{}: i64, v{}: i64):\n", acc, iv, av).as_str());
    lir.push_str(format("  v{} = call.i64 @loop_sole(v{}, v1) : (i64, i64) -> i64\n", c1, av).as_str());
    lir.push_str(format("  v{} = call.i64 @big_sole(v{}, v1) : (i64, i64) -> i64\n", c2, c1).as_str());
    lir.push_str(format("  v{} = add.i64 v{}, v3\n  v{} = icmp.ult v{}, v0\n", ni, iv, cond, ni).as_str());
    lir.push_str(
        format("  br v{}, b1(v{}, v{}), b2(v{})\nb2(v{}: i64):\n  ret v{}\n", cond, ni, c2, c2, cond + 1, cond + 1).as_str(),
    );
    let (before, after) = opt_with_budget(&lir, il::SPEED);
    let txt = text_of(&after, "large_loop");
    assert(!txt.contains("call.i64 @loop_sole"), txt.as_str());
    assert(txt.contains("call.i64 @big_sole"), txt.as_str());
    let args: [u64; 2] = [3, 7];
    let _ = same_eval(&before, &after, "large_loop", args[0..2]);
}

// F1: Bounded recursive self-inlining (`Inliner::peel_self`) peels one level of a tiny slot-free
// self-recursive function after `tail_self` under `SPEED`, while respecting `SIZE` and `@noinline`.
@test
fn peel_self_recursive_bounded() {
    let lir = M"(lir ptr 8
sym @fib fn global
sym @fib_noinl fn global noinline
fn @fib
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 2
  v2 = icmp.ult v0, v1
  br v2, b1, b2
b1:
  ret v0
b2:
  v3 = iconst.i32 1
  v4 = sub.i32 v0, v3
  v5 = call.i32 @fib(v4) : (i32) -> i32
  v6 = sub.i32 v0, v1
  v7 = call.i32 @fib(v6) : (i32) -> i32
  v8, v9 = addo.u.i32 v5, v7
  br v9, b3, b4
b3: cold
  panic "ovf"
b4:
  ret v8
fn @fib_noinl
  sig (i32) -> i32
b0(v0: i32):
  v1 = iconst.i32 2
  v2 = icmp.ult v0, v1
  br v2, b1, b2
b1:
  ret v0
b2:
  v3 = iconst.i32 1
  v4 = sub.i32 v0, v3
  v5 = call.i32 @fib_noinl(v4) : (i32) -> i32
  v6 = sub.i32 v0, v1
  v7 = call.i32 @fib_noinl(v6) : (i32) -> i32
  v8, v9 = addo.u.i32 v5, v7
  br v9, b3, b4
b3: cold
  panic "ovf"
b4:
  ret v8
)";
    let mut err = String::new();
    let before = lparse::parse(lir, &mut err).unwrap();
    let mut after_speed = lparse::parse(lir, &mut err).unwrap();
    let mut after_size = lparse::parse(lir, &mut err).unwrap();
    after_speed.tail = true;
    after_size.tail = true;
    let none = Vector::<bool>::new();
    let bu = lu::Budgets {
        peel: 0,
        partial: 0,
        version: 0,
        version_checks: u32::MAX,
        unswitch: 0,
        rotate: 0,
        vector: 0,
        interleave: 0,
        fin: 0,
    };
    lrun::optimize(&mut after_speed, &none, lopt::Config { inline: il::SPEED, loops: bu });
    lrun::optimize(&mut after_size, &none, lopt::Config { inline: il::SIZE, loops: bu });
    verified(&after_speed);
    verified(&after_size);
    let ts = text_of(&after_speed, "fib");
    let tno = text_of(&after_speed, "fib_noinl");
    let tsz = text_of(&after_size, "fib");
    // Under SPEED, `@fib` peels 1 level after TRE (producing more blocks than `@fib_noinl` and SIZE).
    assert(ts.len() > tno.len(), ts.as_str());
    assert(ts.len() > tsz.len(), ts.as_str());
    for n in [0u64, 1, 2, 3, 4, 5, 8, 12] {
        let a: [u64; 1] = [n];
        let _ = same_eval(&before, &after_speed, "fib", a[0..1]);
        let _ = same_eval(&before, &after_speed, "fib_noinl", a[0..1]);
        let _ = same_eval(&before, &after_size, "fib", a[0..1]);
    }
}
