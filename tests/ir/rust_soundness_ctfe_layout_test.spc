// High-signal Rust CTFE, arithmetic/float/shift trap, ZST, layout, niche, union, and
// UnsafeCell/release-optimizer soundness invariants (modeled on Rust #10184, #28950, #45601,
// #55131, #67217, #72352, #85019).
import tests::harness as h;

fn check_err(fails: &mut i32, label: str, src: str, needle: str) {
    let c = h::compile(src, h::STAGE_TYPECHECK);
    let first = str::from_cbuf(c.first);
    if c.ok() || !c.msg_has(needle) {
        eprintln("FAIL {}: stage {}: {} (want '{}')", label, c.stage, first, needle);
        *fails += 1;
    }
}

// Group 1: Compile-time closed UB traps, const overflow/shift/div, and @ordered layout rejections (18 cases).
@test
fn rust_soundness_ctfe_and_layout_reject() {
    let mut fails = 0;

    // 1. Signed add overflow in const.
    check_err(
        &mut fails,
        "const i32::MAX + 1 overflow",
        "const X: i32 = i32::MAX + 1;\nfn main() i32 { return X; }\n",
        "overflow",
    );

    // 2. Unsigned sub underflow in const.
    check_err(
        &mut fails,
        "const 0u32 - 1u32 underflow",
        "const X: u32 = 0u32 - 1u32;\nfn main() i32 { return X as i32; }\n",
        "overflow",
    );

    // 3. Signed mul overflow in const.
    check_err(
        &mut fails,
        "const 16i8 * 16i8 overflow",
        "const X: i8 = 16i8 * 16i8;\nfn main() i32 { return X as i32; }\n",
        "overflow",
    );

    // 4. Signed MIN negation overflow in const.
    check_err(
        &mut fails,
        "const -i32::MIN overflow",
        "const M: i32 = i32::MIN;\nconst X: i32 = -M;\nfn main() i32 { return X; }\n",
        "overflow",
    );

    // 5. Signed MIN / -1 overflow in const.
    check_err(
        &mut fails,
        "const i32::MIN / -1 overflow",
        "const X: i32 = i32::MIN / -1;\nfn main() i32 { return X; }\n",
        "overflow",
    );

    // 6. Signed MIN % -1 overflow in const.
    check_err(
        &mut fails,
        "const i32::MIN % -1 overflow",
        "const X: i32 = i32::MIN % -1;\nfn main() i32 { return X; }\n",
        "overflow",
    );

    // 7. Division by zero in const.
    check_err(
        &mut fails,
        "const division by zero",
        "const X: i32 = 10 / 0;\nfn main() i32 { return X; }\n",
        "division by zero",
    );

    // 8. Remainder by zero in const.
    check_err(
        &mut fails,
        "const remainder by zero",
        "const X: i32 = 10 % 0;\nfn main() i32 { return X; }\n",
        "division by zero",
    );

    // 9. Left shift >= bit width in const.
    check_err(
        &mut fails,
        "const 1u32 << 32 shift out of range",
        "const X: u32 = 1u32 << 32;\nfn main() i32 { return X as i32; }\n",
        "shift",
    );

    // 10. Right shift >= bit width in const.
    check_err(
        &mut fails,
        "const 1i32 >> 32 shift out of range",
        "const X: i32 = 1i32 >> 32;\nfn main() i32 { return X; }\n",
        "shift",
    );

    // 11. Negative shift count in const.
    check_err(
        &mut fails,
        "const negative shift count",
        "const X: i32 = 1i32 << -1;\nfn main() i32 { return X; }\n",
        "shift",
    );

    // 12. Closed division by zero in ordinary fn body rejected at compile time.
    check_err(
        &mut fails,
        "closed div-by-zero in fn body rejected",
        "fn bad(x: i32) i32 { return x / 0; }\nfn main() i32 { return bad(1); }\n",
        "division by zero",
    );

    // 13. Closed out-of-range shift in ordinary fn body rejected at compile time.
    check_err(
        &mut fails,
        "closed shift overflow in fn body rejected",
        "fn bad(x: u32) u32 { return x << 32; }\nfn main() i32 { return bad(1) as i32; }\n",
        "shift",
    );

    // 14. Constant out-of-bounds array index rejected at compile time.
    check_err(
        &mut fails,
        "const out-of-bounds array index rejected",
        "fn main() i32 { let a: [i32; 2] = [1, 2]; return a[2]; }\n",
        "out of bounds",
    );

    // 15. static_assert(false) fails compile.
    check_err(
        &mut fails,
        "static_assert(false) rejected",
        "static_assert(1 == 2, \"math broken\");\nfn main() i32 { return 0; }\n",
        "math broken",
    );

    // 16. Non-prefix @ordered field rejected.
    check_err(
        &mut fails,
        "non-prefix @ordered field rejected",
        "struct Bad { pub a: u8, @ordered pub b: u64 }\nfn main() i32 { return 0; }\n",
        "@ordered",
    );

    // 17. @ordered on @packed struct rejected.
    check_err(
        &mut fails,
        "@ordered on @packed struct rejected",
        "@packed\n@ordered\nstruct Bad { pub a: u8, pub b: u64 }\nfn main() i32 { return 0; }\n",
        "@ordered",
    );

    // 18. @ordered on union rejected.
    check_err(
        &mut fails,
        "@ordered on union rejected",
        "@ordered\nunion Bad { pub a: u8, pub b: u64 }\nfn main() i32 { return 0; }\n",
        "@ordered",
    );

    assert(fails == 0, "ctfe and layout compile rejections");
}

// Group 2: CTFE vs Runtime differential parity on arithmetic, float, shift, and union bits (15 cases in 1 binary).
@test
fn rust_soundness_ctfe_runtime_parity() {
    let decls = M"(union F32Bits { pub f: f32, pub u: u32 }
const fn f32_to_u32(v: f32) u32 {
    let x = F32Bits { f: v };
    return x.u;
}
)";
    let exprs: []str = [
        "i8::MIN.wrapping_neg()",
        "u8::MAX.wrapping_add(1u8)",
        "0u8.wrapping_sub(1u8)",
        "i32::MIN.wrapping_mul(-1i32)",
        "1u8.wrapping_shl(9)",
        "(-1i8).wrapping_shr(1)",
        "(-8i32) >> 1",
        "(-1i32) << 1",
        "i32::MAX.saturating_add(10)",
        "i32::MIN.saturating_sub(10)",
        "(1e20f64) as i32",
        "(-1e20f64) as i32",
        "(0.0f64 / 0.0f64) as i32",
        "(-1.0f64) as u32",
        "f32_to_u32(-0.0f32)",
    ];
    let tys: []str = [
        "i8",
        "u8",
        "u8",
        "i32",
        "u8",
        "i8",
        "i32",
        "i32",
        "i32",
        "i32",
        "i32",
        "i32",
        "i32",
        "u32",
        "u32",
    ];
    let opts: []str = [];
    let err = h::const_runtime_parity(decls, exprs, tys, opts);
    if err.len() != 0 {
        eprintln("const_runtime_parity failed: {}", err.as_str());
    }
    assert(err.len() == 0, "CTFE vs runtime parity");
}

// Group 3: Runtime layout, niche optimization, ZST Free side effects, float rules, and arithmetic traps (22 cases).
@test
fn rust_soundness_layout_niche_zst_and_traps() {
    let mut b = h::ExitBatch::new();

    // Cases 34-49: Layout, @packed, @ordered, niches, ZSTs with Free, float total_cmp, checked ops.
    b.add(
        "layout, @packed, @ordered, niches, ZST Free, float total order, checked arithmetic",
        M"(struct Reorder { pub a: u8, pub b: u64, pub c: u16 }
@ordered
struct Ordered { pub a: u8, pub b: u64, pub c: u16 }
@packed
struct Packed { pub a: u8, pub b: u64, pub c: u16 }
struct PrefixOrd { @ordered pub hdr: u8, pub tag: u8, pub val: u64 }

struct Z {}
@align(16)
struct AlignedZ {}
struct WithAlignedZ { pub m: AlignedZ, pub x: i32 }

static mut Z_DROPS: i32 = 0;
struct DropZ {}
extend DropZ as Free { fn free(self: &mut DropZ) { unsafe { Z_DROPS += 1; } } }

enum NicheEnum { Tag(DropZ), Val(u32) }

static_assert(sizeof(Reorder) == 16, "reordered struct packs to 16");
static_assert(sizeof(Ordered) == 24, "ordered struct keeps C layout 24");
static_assert(sizeof(Packed) == 11, "packed struct has no padding");
static_assert(alignof(Packed) == 1, "packed struct align 1");
static_assert(sizeof(Z) == 0 && alignof(Z) == 1, "ZST size 0 align 1");
static_assert(sizeof([Z; 100]) == 0, "array of ZST is size 0");
static_assert(sizeof(WithAlignedZ) == 16 && alignof(WithAlignedZ) == 16, "over-aligned ZST pads struct");

// Niche sizes: &T, &mut T, Box<T>, integer pattern type, nested pattern type; fn ptr has NO niche.
static_assert(sizeof(Option<&i32>) == sizeof(usize), "Option<&i32> niche");
static_assert(sizeof(Option<&mut i32>) == sizeof(usize), "Option<&mut i32> niche");
static_assert(sizeof(Option<Box<i32>>) == sizeof(usize), "Option<Box<i32>> niche");
static_assert(sizeof(Option<u32 is 1..>) == 4, "Option<u32 is 1..> niche");
static_assert(sizeof(Option<u8 is 0..=254>) == 1, "Option<u8 is 0..=254> niche");
static_assert(sizeof(Option<Option<u32 is 1..> is Some(_)>) == 4, "nested niche");
static_assert(sizeof(Option<fn() i32>) > sizeof(usize), "fn pointer has no niche");

fn main() i32 {
    // Prefix @ordered puts hdr at offset 0.
    let po = PrefixOrd { hdr: 7, tag: 3, val: 99 };
    let base = (&po as *const PrefixOrd) as usize;
    let hdr_addr = (&po.hdr as *const u8) as usize;
    if hdr_addr != base { return 1; }

    // Packed field read/write preserves values.
    let mut pk = Packed { a: 0x12, b: 0x1122334455667788u64, c: 0x3456 };
    if pk.a != 0x12 || pk.b != 0x1122334455667788u64 || pk.c != 0x3456 { return 2; }
    pk.b = 42;
    if pk.b != 42 { return 3; }

    // Niche runtime roundtrip for &, &mut, Box, and u32 is 1..
    let v = 77;
    let o_none: Option<&i32> = None;
    let o_some: Option<&i32> = Some(&v);
    if o_none.is_some() || !o_some.is_some() { return 4; }
    let got = switch o_some { Some(r) => *r, None => 0 };
    if got != 77 { return 5; }

    let mut ob: Option<Box<i32>> = Some(Box::<i32>::new(123));
    let bv = switch &ob { Some(bx) => **bx, None => 0 };
    if bv != 123 { return 6; }
    ob = None;
    if ob.is_some() { return 7; }

    let nz_none: Option<u32 is 1..> = None;
    let nz_one: Option<u32 is 1..> = Some(1u32);
    let nz_max: Option<u32 is 1..> = Some(u32::MAX);
    if nz_none.is_some() || !nz_one.is_some() || !nz_max.is_some() { return 8; }
    let s1: u32 = switch nz_one { Some(x) => x, None => 0u32 };
    let s2: u32 = switch nz_max { Some(x) => x, None => 0u32 };
    if s1 != 1 || s2 != u32::MAX { return 9; }

    // ZST with Free must still execute destructor exact count across Vector, Box, Option, enum.
    unsafe { Z_DROPS = 0; }
    {
        let _b = Box::<DropZ>::new(DropZ {});
        let _o: Option<DropZ> = Some(DropZ {});
        let _e = NicheEnum::Tag(DropZ {});
        let mut vec = Vector::<DropZ>::new();
        vec.push(DropZ {});
        vec.push(DropZ {});
    }
    if unsafe Z_DROPS != 5 { return 10; }

    // IEEE float vs total order: -0.0 == 0.0, NaN != NaN, but total_cmp distinguishes -0.0 and orders NaN == NaN.
    let pz: f64 = 0.0;
    let nz: f64 = -0.0;
    let nan: f64 = 0.0 / 0.0;
    if !(pz == nz) { return 11; }
    if nan == nan { return 12; }
    if nz.to_bits() == pz.to_bits() { return 13; }
    if nz.total_cmp(pz) >= 0 { return 14; }
    if nan.total_cmp(nan) != 0 { return 15; }

    // Checked arithmetic edge cases never trap and return None.
    if i32::MIN.checked_div(-1).is_some() { return 16; }
    if i32::MIN.checked_rem(-1).is_some() { return 17; }
    if i32::MIN.checked_neg().is_some() { return 18; }
    if 10i32.checked_div(0).is_some() { return 19; }
    if 1u32.checked_shl(32).is_some() { return 20; }
    if 1u32.checked_neg().is_some() { return 21; }
    if 0u32.checked_neg().is_none() { return 22; }

    return 0;
}
)",
        0,
    );

    // Case 50: Runtime signed add overflow trap (via static mut so CTFE does not close main).
    b.add_trap(
        "runtime signed add overflow traps",
        M"(static mut A: i32 = i32::MAX;
static mut B: i32 = 1;
@noinline
fn add(a: i32, b: i32) i32 { return a + b; }
fn main() i32 { return add(unsafe A, unsafe B); }
)",
        "overflow",
    );

    // Case 51: Runtime signed MIN / -1 overflow trap.
    b.add_trap(
        "runtime signed MIN / -1 traps",
        M"(static mut A: i32 = i32::MIN;
static mut B: i32 = -1;
@noinline
fn div(a: i32, b: i32) i32 { return a / b; }
fn main() i32 { return div(unsafe A, unsafe B); }
)",
        "overflow",
    );

    // Case 52: Runtime division by zero trap.
    b.add_trap(
        "runtime division by zero traps",
        M"(static mut A: i32 = 10;
static mut B: i32 = 0;
@noinline
fn div(a: i32, b: i32) i32 { return a / b; }
fn main() i32 { return div(unsafe A, unsafe B); }
)",
        "zero",
    );

    // Case 53: Runtime shift >= width trap.
    b.add_trap(
        "runtime shift >= width traps",
        M"(static mut A: u32 = 1;
static mut N: u32 = 32;
@noinline
fn shl(a: u32, n: u32) u32 { return a << n; }
fn main() i32 { return shl(unsafe A, unsafe N) as i32; }
)",
        "shift",
    );

    // Case 54: Runtime negation of i32::MIN trap.
    b.add_trap(
        "runtime -i32::MIN traps",
        M"(static mut A: i32 = i32::MIN;
@noinline
fn neg(a: i32) i32 { return -a; }
fn main() i32 { return neg(unsafe A); }
)",
        "overflow",
    );

    // Case 55: Runtime fixed array out-of-bounds index trap.
    b.add_trap(
        "runtime array index out of bounds traps",
        M"(static mut IDX: usize = 3;
@noinline
fn get(a: [i32; 3], i: usize) i32 { return a[i]; }
fn main() i32 { return get([1, 2, 3], unsafe IDX); }
)",
        "out of bounds",
    );

    b.run();
}

// Group 4: UnsafeCell interior mutability & debug-vs-release differential soundness (cases 56-59).
@test
fn rust_soundness_unsafecell_and_release_parity() {
    // Classic Rust/LLVM noalias soundness test: mutating an UnsafeCell through &T MUST NOT be
    // eliminated or CSE'd across reads under --profile=release.
    let src = M"(import std::mem::cell as *;

struct Counter {
    pub val: UnsafeCell<i32>,
}

@noinline
fn bump_shared(c: &Counter) {
    unsafe {
        let p = c.val.get();
        *p = *p + 10;
    }
}

@noinline
fn read_around_bump(c: &Counter) i32 {
    let before = unsafe *c.val.get();
    bump_shared(c);
    let after = unsafe *c.val.get();
    return after - before;
}

@noinline
fn cell_mutate_aliased(a: &Cell<i32>, b: &Cell<i32>) i32 {
    let x = a.get();
    b.set(x + 7);
    let y = a.get();
    return x * 100 + y;
}

fn main() i32 {
    let c = Counter { val: UnsafeCell::<i32>::new(5) };
    let diff = read_around_bump(&c);
    let cell = Cell::<i32>::new(3);
    let r = cell_mutate_aliased(&cell, &cell);
    // Also check signed shifts, float -0.0 bits, and niche discriminant under debug vs release.
    let sh = ((-1i32) << 2) + ((-16i32) >> 2);
    let fz: f64 = -0.0;
    let nz_bits = (fz.to_bits() >> 63) as i32;
    println("diff={} r={} sh={} nz={}", diff, r, sh, nz_bits);
    if diff != 10 { return 1; }
    if r != 310 { return 2; }
    if sh != -8 { return 3; }
    if nz_bits != 1 { return 4; }
    return 0;
}
)";
    let debug_opts: []str = [];
    let release_opts: []str = ["--profile=release"];
    h::expect_same_output(
        "UnsafeCell interior mutability and arithmetic match between debug and release",
        src,
        debug_opts,
        release_opts,
    );
}
