// Tests for dyn/vtable devirtualization, loop vtable hoisting, thunk
// deduplication, and release pruning.
import lir::ir as *;
import lir::verify as verify;
import lir::print as lprint;
import lir::eval as leval;
import lir::opt as lopt;
import lir::run as lrun;
import lir::inline as il;
import lir::loops as lu;
import tests::harness as h;
import tests::cli_harness as cli;
import module::loader as loader;
import tests::codegen::lir_harness as lh;

const OPT_BU: lu::Budgets = lu::Budgets {
    peel: 0,
    partial: 0,
    version: 0,
    version_checks: 0,
    unswitch: 0,
    rotate: 0,
    vector: 0,
    interleave: 0,
    fin: 0,
};

fn body_text(p: &Package, name: str) String {
    let si = p.find_symbol(name);
    assert(si != NONE, name);
    let s = p.syms[si as usize];
    assert(s.def != NONE, name);
    let mut out = String::new();
    lprint::print_body(p, name, &p.bodies[s.def as usize], &mut out);
    return out;
}

fn opt_and_verify(text: str) (Package, Package) {
    let before = lh::parse_and_verify(text);
    let mut after = lh::parse_and_verify(text);
    let none = Vector::<bool>::new();
    lrun::optimize(&mut after, &none, lopt::Config { inline: il::SPEED, loops: OPT_BU });
    let mut v = verify::Verifier::new();
    for i in 0..after.syms.len() {
        let s = after.syms[i];
        if s.def != NONE && s.kind == SK_FUNC {
            assert(v.check(&after, after.spell(s.name), &after.bodies[s.def as usize]), v.err.as_str());
        }
    }
    return (before, after);
}

fn count_sub(hay: str, needle: str) usize {
    let mut n: usize = 0;
    let mut pos: usize = 0;
    let hlen = hay.len();
    let nlen = needle.len();
    if nlen == 0 || nlen > hlen {
        return 0;
    }
    while pos + nlen <= hlen {
        let k = hay.slice(pos, hlen).find(needle);
        if k < 0 {
            break;
        }
        n += 1;
        pos += k as usize + nlen;
    }
    return n;
}

fn fn_slice<'a>(full: str<'a>, header: str) str<'a> {
    let s0 = full.find(header);
    assert(s0 >= 0, header);
    let start = s0 as usize;
    let rest = full.slice(start + header.len(), full.len());
    let next_fn = rest.find("\nfn @");
    let next_data = rest.find("\ndata @");
    let mut end = full.len();
    if next_fn >= 0 {
        end = start + header.len() + next_fn as usize;
    }
    if next_data >= 0 {
        let d_end = start + header.len() + next_data as usize;
        if d_end < end {
            end = d_end;
        }
    }
    return full.slice(start, end);
}

// `O_ICMP` (`C_EQ`/`C_NE`) folds distinct defined interior `SK_DATA` and data-vs-func
// `O_SYMADDR` comparisons, while preserving non-folding for func-vs-func (ICF safety),
// one-past-the-end pointers, and external data symbols.
@test
fn symaddr_icmp_folding_and_guards() {
    let src = M"(lir ptr 8
sym @vt_a data global
sym @vt_b data global
sym @ext_x data global ext
sym @fa fn global
sym @fb fn global
sym @fold_distinct_data fn global
sym @fold_distinct_data_ne fn global
sym @fold_same_data_off fn global
sym @fold_data_vs_func fn global
sym @keep_func_vs_func fn global
sym @keep_one_past_end fn global
sym @keep_ext_data fn global

data @vt_a size 16 align 8 ro bytes 01000000000000000200000000000000
data @vt_b size 16 align 8 ro bytes 03000000000000000400000000000000

fn @fa
  sig () -> i32
b0:
  v0 = iconst.i32 1
  ret v0

fn @fb
  sig () -> i32
b0:
  v0 = iconst.i32 2
  ret v0

fn @fold_distinct_data
  sig () -> i8
b0:
  v0 = symaddr @vt_a
  v1 = symaddr @vt_b
  v2 = icmp.eq v0, v1
  ret v2

fn @fold_distinct_data_ne
  sig () -> i8
b0:
  v0 = symaddr @vt_a
  v1 = symaddr @vt_b
  v2 = icmp.ne v0, v1
  ret v2

fn @fold_same_data_off
  sig () -> i8
b0:
  v0 = symaddr @vt_a
  v1 = ptradd v0+8
  v2 = icmp.ne v0, v1
  ret v2

fn @fold_data_vs_func
  sig () -> i8
b0:
  v0 = symaddr @vt_a
  v1 = symaddr @fa
  v2 = icmp.eq v0, v1
  ret v2

fn @keep_func_vs_func
  sig () -> i8
b0:
  v0 = symaddr @fa
  v1 = symaddr @fb
  v2 = icmp.eq v0, v1
  ret v2

fn @keep_one_past_end
  sig () -> i8
b0:
  v0 = symaddr @vt_a
  v1 = ptradd v0+16
  v2 = symaddr @vt_b
  v3 = icmp.eq v1, v2
  ret v3

fn @keep_ext_data
  sig () -> i8
b0:
  v0 = symaddr @vt_a
  v1 = symaddr @ext_x
  v2 = icmp.eq v0, v1
  ret v2
)";
    let (before, after) = opt_and_verify(src);
    let t_eq = body_text(&after, "fold_distinct_data");
    assert(!t_eq.as_str().contains("icmp.") && t_eq.as_str().contains("iconst.i8 0"), t_eq.as_str());
    let t_ne = body_text(&after, "fold_distinct_data_ne");
    assert(!t_ne.as_str().contains("icmp.") && t_ne.as_str().contains("iconst.i8 1"), t_ne.as_str());
    let t_off = body_text(&after, "fold_same_data_off");
    assert(!t_off.as_str().contains("icmp.") && t_off.as_str().contains("iconst.i8 1"), t_off.as_str());
    let t_df = body_text(&after, "fold_data_vs_func");
    assert(!t_df.as_str().contains("icmp.") && t_df.as_str().contains("iconst.i8 0"), t_df.as_str());
    let t_ff = body_text(&after, "keep_func_vs_func");
    assert(t_ff.as_str().contains("icmp.eq"), t_ff.as_str());
    let t_end = body_text(&after, "keep_one_past_end");
    assert(t_end.as_str().contains("icmp.eq"), t_end.as_str());
    let t_ext = body_text(&after, "keep_ext_data");
    assert(t_ext.as_str().contains("icmp.eq"), t_ext.as_str());

    let no_args: []u64 = [];
    let mut ea = leval::Eval::new(&before);
    let mut eb = leval::Eval::new(&after);
    for name in ["fold_distinct_data", "fold_distinct_data_ne", "fold_same_data_off", "fold_data_vs_func"] {
        let ra = ea.run(before.find_symbol(name), no_args);
        let rb = eb.run(after.find_symbol(name), no_args);
        assert_eq(ra.kind, leval::EV_OK);
        assert_eq(rb.kind, leval::EV_OK);
        assert_eq(ra.value, rb.value);
    }
}

// Vtable loads from `select` of readonly `SK_DATA` symbols hoist out of loops across
// indirect calls and post-`addo` blocks, while mutable globals do not hoist across calls.
@test
fn rodata_select_and_mutable_global_hoist() {
    let src = M"(lir ptr 8
sym @vt1 data global
sym @vt2 data global
sym @mut_tab data global
sym @m1 fn global noinline
sym @m2 fn global noinline
sym @hoist_rodata_select fn global
sym @keep_mut_global_load fn global

data @vt1 size 24 align 8 ro reloc 16 @m1
data @vt2 size 24 align 8 ro reloc 16 @m2
data @mut_tab size 24 align 8 bytes 000000000000000000000000000000000000000000000000

fn @m1
  sig (ptr, i32) -> i32
b0(v0: ptr, v1: i32):
  v2 = iconst.i32 1
  v3 = add.i32 v1, v2
  ret v3

fn @m2
  sig (ptr, i32) -> i32
b0(v0: ptr, v1: i32):
  v2 = iconst.i32 2
  v3 = add.i32 v1, v2
  ret v3

fn @hoist_rodata_select
  sig (i8, ptr, i32) -> i32
b0(v0: i8, v1: ptr, v2: i32):
  v3 = symaddr @vt1
  v4 = symaddr @vt2
  v5 = select.ptr v0, v3, v4
  v6 = iconst.i32 0
  v7 = iconst.i32 1
  v8 = icmp.sgt v2, v6
  br v8, b1(v6, v6), b4(v6)
b1(v9: i32, v10: i32):
  v11, v12 = addo.s.i32 v9, v10
  br v12, b2, b3
b2: cold
  panic "ovf"
b3:
  v13 = load.ptr v5+16 align 8 tbaa 8
  v14 = call.ind.i32 v13(v1, v11) : (ptr, i32) -> i32
  v15 = add.i32 v10, v7
  v16 = icmp.slt v15, v2
  br v16, b1(v14, v15), b4(v14)
b4(v17: i32):
  ret v17

fn @keep_mut_global_load
  sig (ptr, i32) -> i32
b0(v0: ptr, v1: i32):
  v2 = symaddr @mut_tab
  v3 = iconst.i32 0
  v4 = iconst.i32 1
  v5 = icmp.sgt v1, v3
  br v5, b1(v3, v3), b2(v3)
b1(v6: i32, v7: i32):
  v8 = load.ptr v2+16 align 8
  v9 = call.ind.i32 v8(v0, v6) : (ptr, i32) -> i32
  v10 = add.i32 v7, v4
  v11 = icmp.slt v10, v1
  br v11, b1(v9, v10), b2(v9)
b2(v12: i32):
  ret v12
)";
    let (_, after) = opt_and_verify(src);
    let hoisted = body_text(&after, "hoist_rodata_select");
    let hs = hoisted.as_str();
    let pos_b1 = hs.find("\nb1(");
    let pos_b4 = hs.find("\nb4(");
    assert(pos_b1 >= 0 && pos_b4 > pos_b1, hs);
    assert(!hs.slice(pos_b1 as usize, pos_b4 as usize).contains("load.ptr"), hs);
    assert(hs.contains("load.ptr"), hs);

    let kept = body_text(&after, "keep_mut_global_load");
    let ks = kept.as_str();
    let k_b1 = ks.find("\nb1(");
    let k_b2 = ks.find("\nb2(");
    assert(k_b1 >= 0 && k_b2 > k_b1, ks);
    assert(ks.slice(k_b1 as usize, k_b2 as usize).contains("load.ptr"), ks);
}

// Exact-body merging deduplicates identical vtable-only `pkg_internal` thunks and rewrites
// `dyn_table` relocations, while leaving `held_ref`-rooted thunks untouched.
@test
fn vtable_thunk_exact_merge_and_guards() {
    let src = M"(lir ptr 8
sym @vt_1 data global
sym @vt_2 data global
sym @vt_3 data global
sym @th_1 fn global
sym @th_2 fn global
sym @th_3 fn global

data @vt_1 size 16 align 8 ro reloc 8 @th_1
data @vt_2 size 16 align 8 ro reloc 8 @th_2
data @vt_3 size 16 align 8 ro reloc 8 @th_3

fn @th_1
  sig (ptr, i32) -> i32
b0(v0: ptr, v1: i32):
  v2 = iconst.i32 7
  v3 = add.i32 v1, v2
  ret v3

fn @th_2
  sig (ptr, i32) -> i32
b0(v0: ptr, v1: i32):
  v2 = iconst.i32 7
  v3 = add.i32 v1, v2
  ret v3

fn @th_3
  sig (ptr, i32) -> i32
b0(v0: ptr, v1: i32):
  v2 = iconst.i32 7
  v3 = add.i32 v1, v2
  ret v3
)";
    let mut pk = lh::parse_and_verify(src);
    for name in ["vt_1", "vt_2", "vt_3", "th_1", "th_2", "th_3"] {
        let s = pk.find_symbol(name) as usize;
        pk.syms.index_mut(s).pkg_internal = true;
        pk.syms.index_mut(s).own = false;
        pk.syms.index_mut(s).unit = 0;
    }
    let mut held_ref = Vector::<bool>::new();
    held_ref.resize_default(pk.syms.len());
    // Root `th_3` as if referenced by a cached TU so only `th_2` merges into `th_1`.
    let s3 = pk.find_symbol("th_3") as usize;
    held_ref[s3] = true;
    lopt::merge_funcs_jobs(&mut pk, &held_ref, false, 1);
    let s1 = pk.find_symbol("th_1") as usize;
    let s2 = pk.find_symbol("th_2") as usize;
    assert(pk.syms[s1].def != NONE, "canonical th_1 survives");
    assert(pk.syms[s2].def == NONE, "duplicate th_2 detached");
    assert(pk.syms[s3].def != NONE, "held_ref th_3 preserved");
    let vt2 = pk.syms[pk.find_symbol("vt_2") as usize].def as usize;
    let dd2 = pk.data[vt2];
    assert_eq(dd2.nrelocs, 1u32);
    assert_eq(pk.relocs[dd2.relocs as usize].sym, s1 as u32);
}

// Runtime correctness coverage compiled directly by the compiler under test.
interface SoleRt {
    fn get(self: &Self, x: i32) i32;
    fn inc(self: &Self, x: i32) i32;
    fn bump(self: &mut Self, d: i32) i32;
}

struct OnlyRt {
    pub v: i32,
}

extend OnlyRt as SoleRt {
    fn get(self: &Self, x: i32) i32 {
        return self.v + x;
    }
    fn inc(self: &Self, x: i32) i32 {
        return self.v + x + 1;
    }
    fn bump(self: &mut Self, d: i32) i32 {
        self.v += d;
        return self.v;
    }
}

interface MultiRt {
    fn step(self: &Self, x: i32) i32;
}

struct M1Rt {
    pub a: i32,
}

struct M2Rt {
    pub b: i32,
}

struct M3Rt {
    pub c: i32,
}

extend M1Rt as MultiRt {
    fn step(self: &Self, x: i32) i32 {
        return x + self.a;
    }
}

extend M2Rt as MultiRt {
    fn step(self: &Self, x: i32) i32 {
        return x * self.b;
    }
}

extend M3Rt as MultiRt {
    fn step(self: &Self, x: i32) i32 {
        return x - self.c;
    }
}

@noinline
fn rt_box_sole_thrice(b: &Box<dyn SoleRt>, x: i32) i32 {
    let a = b.get(x);
    let c = b.inc(a);
    let d = b.get(c);
    return a + c + d;
}

@noinline
fn rt_ref_sole_thrice(r: &dyn SoleRt, x: i32) i32 {
    let a = r.get(x);
    let c = r.inc(a);
    let d = r.get(c);
    return a + c + d;
}

@noinline
fn rt_mut_dyn_sole(r: &mut dyn SoleRt) i32 {
    let a = r.bump(3);
    let b = r.bump(4);
    return a + b;
}

@noinline
fn rt_swap_mut_box(b: &mut Box<dyn MultiRt>, repl: Box<dyn MultiRt>, x: i32) i32 {
    let first = b.step(x);
    *b = repl;
    let second = b.step(x);
    return first * 100 + second;
}

@noinline
fn rt_loop_header_multi(r: &dyn MultiRt, n: i32) i32 {
    let mut acc: i32 = 1;
    for _ in 0..n {
        acc = r.step(acc);
    }
    return acc;
}

@noinline
fn rt_loop_select_multi(c: bool, n: i32) i32 {
    let m1 = M1Rt { a: 2 };
    let m2 = M2Rt { b: 3 };
    let r: &dyn MultiRt = if c {
        &m1
    } else {
        &m2
    };
    let mut acc: i32 = 1;
    for i in 0..n {
        acc = r.step(acc + i);
    }
    return acc;
}

@noinline
fn rt_call_dyn_fn(f: &dyn fn(i32) i32, x: i32) i32 {
    return f(x);
}

@noinline
fn rt_call_box_fn(f: &Box<dyn fn(i32) i32>, x: i32) i32 {
    return f(x);
}

const fn rt_plain_add(x: i32) i32 {
    return x + 10;
}

@test
fn box_and_ref_dyn_sole_and_mut_swap() {
    let bx: Box<dyn SoleRt> = Box::new(OnlyRt { v: 5 });
    // a = 6, c = 12, d = 17 => 35
    assert_eq(rt_box_sole_thrice(&bx, 1), 35);

    let mut only = OnlyRt { v: 3 };
    let r: &dyn SoleRt = &only;
    // a = 5, c = 9, d = 12 => 26
    assert_eq(rt_ref_sole_thrice(r, 2), 26);

    let mr: &mut dyn SoleRt = &mut only;
    // bump(3) -> 6, bump(4) -> 10 => 16
    assert_eq(rt_mut_dyn_sole(mr), 16);
    assert_eq(only.v, 10);

    // Mutating `&mut Box<dyn MultiRt>` must observe the swapped concrete implementation.
    let mut mb: Box<dyn MultiRt> = Box::new(M1Rt { a: 5 });
    let repl: Box<dyn MultiRt> = Box::new(M2Rt { b: 4 });
    assert_eq(rt_swap_mut_box(&mut mb, repl, 3), 812);
}

@test
fn multi_impl_dyn_loop_and_select_dispatch() {
    let m1 = M1Rt { a: 2 };
    let m2 = M2Rt { b: 3 };
    let m3 = M3Rt { c: 1 };
    let r1: &dyn MultiRt = &m1;
    let r2: &dyn MultiRt = &m2;
    let r3: &dyn MultiRt = &m3;
    assert_eq(rt_loop_header_multi(r1, 4), 9);
    assert_eq(rt_loop_header_multi(r2, 3), 27);
    assert_eq(rt_loop_header_multi(r3, 4), -3);
    assert_eq(rt_loop_header_multi(r1, 0), 1);

    // select(true): i=0: (1+0)+2=3; i=1: (3+1)+2=6; i=2: (6+2)+2=10
    assert_eq(rt_loop_select_multi(true, 3), 10);
    // select(false): i=0: (1+0)*3=3; i=1: (3+1)*3=12; i=2: (12+2)*3=42
    assert_eq(rt_loop_select_multi(false, 3), 42);
}

@test
fn dyn_fn_noncap_cap_and_boxed_dispatch() {
    let f1: &dyn fn(i32) i32 = &(|v: i32| v + 7);
    let f2: &dyn fn(i32) i32 = &(|v: i32| v + 7);
    let f3: &dyn fn(i32) i32 = &rt_plain_add;
    let k: i32 = 100;
    let f4: &dyn fn(i32) i32 = &(|v: i32| v + k);
    assert_eq(rt_call_dyn_fn(f1, 5), 12);
    assert_eq(rt_call_dyn_fn(f2, 6), 13);
    assert_eq(rt_call_dyn_fn(f3, 5), 15);
    assert_eq(rt_call_dyn_fn(f4, 5), 105);

    let b1: Box<dyn fn(i32) i32> = |v: i32| v + k;
    let b2: Box<dyn fn(i32) i32> = rt_plain_add;
    assert_eq(rt_call_box_fn(&b1, 8), 108);
    assert_eq(rt_call_box_fn(&b2, 8), 18);
}

const E2E_SRC: str = M"(
interface Sole {
    fn get(self: &Self, x: i32) i32;
    fn inc(self: &Self, x: i32) i32;
}
struct Only { pub v: i32 }
extend Only as Sole {
    fn get(self: &Self, x: i32) i32 { return self.v + x; }
    fn inc(self: &Self, x: i32) i32 { return self.v + x + 1; }
}
interface Multi {
    fn step(self: &Self, x: i32) i32;
}
struct M1 { pub a: i32 }
struct M2 { pub b: i32 }
extend M1 as Multi { fn step(self: &Self, x: i32) i32 { return x + self.a; } }
extend M2 as Multi { fn step(self: &Self, x: i32) i32 { return x * self.b; } }

@noinline
fn call_box_sole(b: &Box<dyn Sole>, x: i32) i32 { return b.get(x); }

@noinline
fn call_box_sole_thrice(b: &Box<dyn Sole>, x: i32) i32 {
    let a = b.get(x);
    let c = b.inc(a);
    let d = b.get(c);
    return a + c + d;
}

@noinline
fn call_ref_sole_twice(r: &dyn Sole, x: i32) i32 {
    let a = r.get(x);
    let c = r.inc(a);
    return a + c;
}

@noinline
fn loop_header_dyn(r: &dyn Multi, n: i32) i32 {
    let mut acc: i32 = 1;
    for _ in 0..n {
        acc = r.step(acc);
    }
    return acc;
}

@noinline
fn loop_select_dyn(c: bool, n: i32) i32 {
    let m1 = M1 { a: 2 };
    let m2 = M2 { b: 3 };
    let r: &dyn Multi = if c { &m1 } else { &m2 };
    let mut acc: i32 = 1;
    for i in 0..n {
        acc = r.step(acc + i);
    }
    return acc;
}

@noinline
fn take_fn(f: &dyn fn(i32) i32, x: i32) i32 { return f(x); }

@noinline
fn make_noncap_dyn_fn(x: i32) i32 {
    let f1: &dyn fn(i32) i32 = &|v: i32| v + 1;
    let f2: &dyn fn(i32) i32 = &|v: i32| v + 2;
    return take_fn(f1, x) + take_fn(f2, x);
}

@noinline
fn make_cap_dyn_fn(k: i32, x: i32) i32 {
    let f: &dyn fn(i32) i32 = &|v: i32| v + k;
    return take_fn(f, x);
}

fn main() i32 {
    let bx: Box<dyn Sole> = Box::new(Only { v: 5 });
    let only = Only { v: 3 };
    let r: &dyn Sole = &only;
    let m1 = M1 { a: 2 };
    let dm1: &dyn Multi = &m1;
    let cl = |z: i32| z * 2 + 1;
    let s = call_box_sole(&bx, 1)
        + call_box_sole_thrice(&bx, 1)
        + call_ref_sole_twice(r, 2)
        + loop_header_dyn(dm1, 4)
        + loop_select_dyn(true, 3)
        + make_noncap_dyn_fn(5)
        + make_cap_dyn_fn(7, 3)
        + cl(4);
    // 6 + 35 + 14 + 9 + 10 + 13 + 10 + 9 = 106
    return if s == 106 { 0 } else { 1 };
}
)";

// C backend: shared `base_pair` thunk guarded by `#ifndef __SC_THUNK_*` and null `.data`
// for non-capturing `&dyn fn`.
@test
fn c_emit_shared_thunks_and_null_noncap_dyn_fn() {
    let c = h::compile_c(E2E_SRC);
    assert(c.ok(), "C compilation failed");
    assert(c.code_has("#ifndef __SC_THUNK_Only__Sole__get"), "shared thunk guard missing in C output");
    assert(!c.code_has("Only__Sole__box__get"), "duplicate __box__ thunk emitted in C output");
    assert(c.code_has("{ .data = (void *)0, .vt = &"), "non-capturing &dyn fn did not emit null .data");
}

// End-to-end LIR inspect (-O3) and release build check covering together.
@test
fn inspect_and_release_e2e() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("main.spc", E2E_SRC);
    let ins = cli::superc_in(p.dir(), "inspect --opt-lir -O3 main.spc");
    assert(ins.ok(), ins.text());
    let lir = ins.text();

    // Box<dyn Sole> checks __box__vtbl, never &__vtbl; no duplicate __box__get/__box__inc.
    let f_box = fn_slice(lir, "fn @call_box_sole\n");
    assert(f_box.find("@Only__Sole__box__vtbl") >= 0, f_box);
    assert(f_box.find("@Only__Sole__vtbl") < 0, f_box);
    assert(lir.find("fn @Only__Sole__box__get") < 0, "duplicate __box__get thunk emitted");
    assert(lir.find("fn @Only__Sole__box__inc") < 0, "duplicate __box__inc thunk emitted");

    // Vtable slot load hoisted out of loop in both header-call and select-vtable loops.
    let f_lh = fn_slice(lir, "fn @loop_header_dyn\n");
    let lh_call_blk = f_lh.find("call.ind.i32");
    assert(lh_call_blk >= 0, f_lh);
    let lh_b1 = f_lh.find("\nb1(");
    let lh_b2 = f_lh.find("\nb2(");
    assert(lh_b1 >= 0 && lh_b2 > lh_b1, f_lh);
    assert(f_lh.slice(lh_b1 as usize, lh_b2 as usize).find("load.ptr") < 0, f_lh);

    let f_ls = fn_slice(lir, "fn @loop_select_dyn\n");
    let ls_ld = f_ls.find("load.ptr");
    let ls_b1 = f_ls.find("\nb1(");
    assert(ls_ld >= 0 && ls_b1 >= 0 && ls_ld < ls_b1, f_ls);

    // Non-capturing &dyn fn stores null `.data` (no dummy 8-byte slots); capturing closure
    // vtable points directly to closure symbol without `__dynfn...__call` wrapper.
    let f_nc = fn_slice(lir, "fn @make_noncap_dyn_fn\n");
    assert(f_nc.find("iconst.ptr 0") >= 0, f_nc);
    assert(f_nc.find("slot s2") < 0, f_nc);
    let f_cap = fn_slice(lir, "fn @make_cap_dyn_fn\n");
    let cap_vt_pos = f_cap.find("__dynfn1r_i32_i32__vtbl");
    assert(cap_vt_pos >= 0, f_cap);
    // Extract capturing closure vtable data line and ensure it does not end in `__call`.
    let cap_prefix = f_cap.slice(0, cap_vt_pos as usize);
    let mut at_pos: isize = -1;
    let mut idx: usize = cap_prefix.len();
    while idx > 0 {
        idx -= 1;
        if cap_prefix.byte_at(idx) == b'@' {
            at_pos = idx as isize;
            break;
        }
    }
    assert(at_pos >= 0, f_cap);
    let cap_sym = cap_prefix.slice(at_pos as usize + 1, cap_prefix.len());
    let cap_data_hdr = format("data @{}__dynfn1r_i32_i32__vtbl ", cap_sym);
    let dpos = lir.find(&cap_data_hdr);
    assert(dpos >= 0, cap_data_hdr.as_str());
    let drest = lir.slice(dpos as usize, lir.len());
    let dnl = drest.find("\n");
    let dline = if dnl >= 0 {
        drest.slice(0, dnl as usize)
    } else {
        drest
    };
    assert(dline.find("__call") < 0, dline);

    // Consecutive CHA calls on same dyn receiver collapse to a single `icmp.eq` guard.
    let f_b3 = fn_slice(lir, "fn @call_box_sole_thrice\n");
    assert_eq(count_sub(f_b3, "icmp.eq"), 1usize);
    assert(f_b3.find("@Only__Sole__box__vtbl") >= 0, f_b3);
    let f_r2 = fn_slice(lir, "fn @call_ref_sole_twice\n");
    assert_eq(count_sub(f_r2, "icmp.eq"), 1usize);

    // Release build compiles and executes with exact runtime result.
    let rel = cli::superc_in(p.dir(), "release main.spc -o bin");
    assert(rel.ok(), rel.text());
    assert_eq(p.run_bin(), 0);
}

const fn bytes_has(hay: str, needle: str) bool {
    if needle.len() == 0 {
        return true;
    }
    if hay.len() < needle.len() {
        return false;
    }
    let lim = hay.len() - needle.len() + 1;
    let b0 = needle.byte_at(0);
    for i in 0..lim {
        if hay.byte_at(i) != b0 {
            continue;
        }
        let mut ok = true;
        for j in 1..needle.len() {
            if hay.byte_at(i + j) != needle.byte_at(j) {
                ok = false;
                break;
            }
        }
        if ok {
            return true;
        }
    }
    return false;
}

// full pruning: unreferenced SK_DATA vtables, dead thunks, and dead inlined closures are
// detached in whole-program release builds, while live vtables referenced from cached TUs
// survive warm incremental `.tu_cache` rebuilds.
@test
fn dead_vtable_pruning_and_tuc_incremental_soundness() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("build.toml", "bin = \"bin\"\nroot = \"src/main.spc\"\n");
    p.mkfile(
        "src/lib.spc",
        M"(interface DeadTrait {
    fn compute(self: &Self, x: i32) i32;
}

struct DeadOnly {
    v: i32,
}

extend DeadOnly as DeadTrait {
    fn compute(self: &DeadOnly, x: i32) i32 {
        return self.v + x * 3;
    }
}

interface LiveTrait {
    fn eval(self: &Self, x: i32) i32;
}

struct LiveA {
    v: i32,
}

struct LiveB {
    v: i32,
}

extend LiveA as LiveTrait {
    fn eval(self: &LiveA, x: i32) i32 {
        return self.v + x;
    }
}

extend LiveB as LiveTrait {
    fn eval(self: &LiveB, x: i32) i32 {
        return self.v * x;
    }
}

pub fn dead_inlined_path(x: i32) i32 {
    let d = DeadOnly { v: 7 };
    let r: &dyn DeadTrait = &d;
    let k = x + 1;
    let cl: &dyn fn(i32) i32 = &|z: i32| z + k;
    return r.compute(x) + cl(2);
}

@noinline
fn run_live(r: &dyn LiveTrait, x: i32) i32 {
    return r.eval(x);
}

@noinline
pub fn cached_live_caller(flag: bool, x: i32) i32 {
    let a = LiveA { v: 10 };
    let b = LiveB { v: 4 };
    let r: &dyn LiveTrait = if flag { &a } else { &b };
    return run_live(r, x);
}
)",
    );
    p.mkfile(
        "src/main.spc",
        M"(import lib;

pub fn main() i32 {
    let a = lib::dead_inlined_path(5);
    let b = lib::cached_live_caller(true, 6);
    let c = lib::cached_live_caller(false, 6);
    // dead_inlined_path(5) = (7 + 15) + (2 + 6) = 30
    // cached_live_caller(true, 6) = 16, (false, 6) = 24 => sum = 70
    return if a + b + c == 70 { 0 } else { 1 };
}
)",
    );

    // 1. Cold release build (populates `.tu_cache`) and verify object-file pruning.
    let b1 = cli::superc_in(p.dir(), "build --profile=release -o bin");
    assert(b1.ok(), b1.text());
    assert_eq(p.run_bin(), 0);

    let lib_o_path = format("{}/build/release/raw/lib.o", p.dir());
    let inst_o_path = format("{}/build/release/raw/lib__inst.o", p.dir());
    let lib_o = loader::read_file(&lib_o_path).unwrap();
    let inst_o = loader::read_file(&inst_o_path).unwrap();
    assert(!bytes_has(&lib_o, "closure_"), "dead inlined closure survived in lib.o");
    assert(!bytes_has(&inst_o, "DeadOnly__lib__DeadTrait__vtbl"), "dead vtable survived in lib__inst.o");
    assert(!bytes_has(&inst_o, "DeadOnly__lib__DeadTrait__compute"), "dead thunk survived in lib__inst.o");
    assert(!bytes_has(&inst_o, "__dynfn1r_i32_i32__vtbl"), "dead closure vtable survived in lib__inst.o");
    assert(bytes_has(&inst_o, "lib__LiveA__lib__LiveTrait__vtbl"), "live vtable A missing");
    assert(bytes_has(&inst_o, "lib__LiveB__lib__LiveTrait__vtbl"), "live vtable B missing");

    // 2. Edit only `src/main.spc` so `src/lib.spc` is a warm `.tu_cache` hit whose emitted `.o`
    // references `lib__LiveA__lib__LiveTrait__vtbl` and `lib__LiveB__lib__LiveTrait__vtbl` via `emit_data_refs`.
    p.mkfile(
        "src/main.spc",
        M"(import lib;

pub fn main() i32 {
    let a = lib::dead_inlined_path(5);
    let b = lib::cached_live_caller(true, 7);
    let c = lib::cached_live_caller(false, 7);
    // 30 + 17 + 28 = 75
    return if a + b + c == 75 { 0 } else { 1 };
}
)",
    );
    let b2 = cli::superc_in(p.dir(), "build --profile=release -o bin");
    assert(b2.ok(), b2.text());
    assert_eq(p.run_bin(), 0);

    let inst_o2 = loader::read_file(&inst_o_path).unwrap();
    assert(!bytes_has(&inst_o2, "DeadOnly__lib__DeadTrait__vtbl"), "dead vtable returned on warm TUC");
    assert(!bytes_has(&inst_o2, "DeadOnly__lib__DeadTrait__compute"), "dead thunk returned on warm TUC");
    assert(bytes_has(&inst_o2, "lib__LiveA__lib__LiveTrait__vtbl"), "live vtable A lost on warm TUC");
    assert(bytes_has(&inst_o2, "lib__LiveB__lib__LiveTrait__vtbl"), "live vtable B lost on warm TUC");
}
