// Tests for ARM64 shrink-wrap pressure gating, pre-prologue noreturn panic
// edges, x86-64 stack-arg sibling tail calls, loop-depth-weighted symaddr
// rematerialization, Win64 shrink-wrapping, and Win64 AVX2/SSE2 XMM packing.
import tests::cli_harness as cli;

fn asm_fn_slice<'a>(full: str<'a>, name: str) str<'a> {
    let hdr = format("{}:\n", name);
    let mut start_idx: isize = -1;
    if full.starts_with(&hdr) {
        start_idx = 0;
    } else {
        let needle = format("\n{}:\n", name);
        let k = full.find(&needle);
        if k >= 0 {
            start_idx = k + 1;
        }
    }
    assert(start_idx >= 0, name);
    let s0 = start_idx as usize;
    let body_start = s0 + hdr.len();
    let rest = full.slice(body_start, full.len());
    let sep = rest.find("\n\n");
    let end = if sep >= 0 {
        body_start + sep as usize
    } else {
        full.len()
    };
    return full.slice(s0, end);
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

const CORPUS_SPC: str = M"(struct Pair {
    a: i64,
    b: i64,
    c: i64,
    d: i64,
}

@noinline
@used
fn struct_slice_loop_checked(ps: []Pair, scale: i64) i64 {
    if ps.len() == 0 {
        panic("empty");
    }
    let mut s0: i64 = 0;
    let mut s1: i64 = 0;
    let mut s2: i64 = 0;
    let mut s3: i64 = 0;
    for p in ps {
        s0 = s0.wrapping_add(p.a.wrapping_mul(scale));
        s1 = s1.wrapping_add(p.b.wrapping_mul(scale));
        s2 = s2.wrapping_add(p.c.wrapping_mul(scale));
        s3 = s3.wrapping_add(p.d.wrapping_mul(scale));
    }
    return s0.wrapping_add(s1).wrapping_add(s2).wrapping_add(s3);
}

@noinline
@used
fn for_in_sum_checked(xs: []i64) i64 {
    let mut s: i64 = 0;
    for x in xs {
        s += x;
    }
    return s;
}

@noinline
fn heavy_cold(a: i64, b: i64, c: i64, d: i64) i64 {
    return a.wrapping_mul(b).wrapping_add(c.wrapping_mul(d)).wrapping_add(a.wrapping_mul(c)).wrapping_add(b.wrapping_mul(d));
}

@noinline
@used
fn multi_panic_sw(a: i64, b: i64, c: i64, d: i64, mode: i64) i64 {
    if a < 0 {
        panic("neg a");
    }
    if b < 0 {
        panic("neg b");
    }
    if c < 0 {
        panic("neg c");
    }
    if likely(mode == 0) {
        return a.wrapping_add(b).wrapping_add(c).wrapping_add(d);
    }
    let r1 = heavy_cold(a, b, c, d);
    let r2 = heavy_cold(r1, a.wrapping_add(1), b.wrapping_add(2), c.wrapping_add(3));
    return r1.wrapping_add(r2).wrapping_add(a).wrapping_add(b).wrapping_add(c).wrapping_add(d);
}

@noinline
@used
fn multi_panic_csr(
    f: fn(i64, i64, i64, i64) i64,
    a: i64,
    b: i64,
    c: i64,
    d: i64,
    mode: i64,
) i64 {
    if a < 0 {
        panic("neg a");
    }
    if b < 0 {
        panic("neg b");
    }
    if c < 0 {
        panic("neg c");
    }
    if likely(mode == 0) {
        return a.wrapping_add(b).wrapping_add(c).wrapping_add(d);
    }
    let r1 = f(a, b, c, d);
    let r2 = f(r1, a.wrapping_add(1), b.wrapping_add(2), c.wrapping_add(3));
    return r1.wrapping_add(r2).wrapping_add(a).wrapping_add(b).wrapping_add(c).wrapping_add(d);
}

@noinline
fn callee_7args(a: i64, b: i64, c: i64, d: i64, e: i64, f: i64, g: i64) i64 {
    return a.wrapping_mul(1)
        .wrapping_add(b.wrapping_mul(2))
        .wrapping_add(c.wrapping_mul(3))
        .wrapping_add(d.wrapping_mul(5))
        .wrapping_add(e.wrapping_mul(7))
        .wrapping_add(f.wrapping_mul(11))
        .wrapping_add(g.wrapping_mul(13));
}

@noinline
@used
fn tail_fn_7args(a: i64, b: i64, c: i64, d: i64, e: i64, f: i64, g: i64) i64 {
    return callee_7args(b, c, d, e, f, g, a.wrapping_add(1));
}

@noinline
fn weighted_8args(a: i64, b: i64, c: i64, d: i64, e: i64, f: i64, g: i64, h: i64) i64 {
    return a.wrapping_mul(1)
        .wrapping_add(b.wrapping_mul(3))
        .wrapping_add(c.wrapping_mul(5))
        .wrapping_add(d.wrapping_mul(7))
        .wrapping_add(e.wrapping_mul(11))
        .wrapping_add(f.wrapping_mul(13))
        .wrapping_add(g.wrapping_mul(17))
        .wrapping_add(h.wrapping_mul(19));
}

@noinline
@used
fn tail_dyn_many_args(
    fp: fn(i64, i64, i64, i64, i64, i64, i64, i64) i64,
    a: i64,
    b: i64,
    c: i64,
    d: i64,
    e: i64,
    f: i64,
    g: i64,
    h: i64,
) i64 {
    return fp(h, g, f, e, d, c, b, a);
}

interface Adder {
    fn add(self: &Self, x: i64) i64;
}

struct Bias {
    v: i64,
}

extend Bias as Adder {
    @noinline
    fn add(self: &Self, x: i64) i64 {
        return self.v.wrapping_add(x);
    }
}

@noinline
fn call_adder(a: &dyn Adder, x: i64) i64 {
    return a.add(x);
}

@noinline
@used
fn vtbl_loop(xs: []i64, bias: &Bias) i64 {
    let mut acc: i64 = 0;
    let mut i: usize = 0;
    while i < xs.len() {
        acc = acc.wrapping_add(call_adder(bias, xs[i]));
        i += 1;
    }
    return acc;
}

@noinline
@cold
fn cold_compute(x: i64, y: i64) i64 {
    return x.wrapping_mul(31).wrapping_add(y);
}

@noinline
@used
fn shared_nonconst_ret(x: i64, y: i64, z: i64, slow: bool) i64 {
    let mut res = x.wrapping_add(y);
    if slow {
        res = cold_compute(x, y);
    }
    return res.wrapping_mul(3).wrapping_add(z);
}

@noinline
@used
fn sum_loop(xs: []i32) i32 {
    let mut acc: i32 = 0;
    let mut i: usize = 0;
    while i < xs.len() {
        acc += xs[i];
        i += 1;
    }
    return acc;
}

@noinline
@used
fn binary_search_i32(xs: []i32, target: i32) i64 {
    let mut lo: usize = 0;
    let mut hi: usize = xs.len();
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let v = xs[mid];
        if v < target {
            lo = mid + 1;
        } else if v > target {
            hi = mid;
        } else {
            return mid as i64;
        }
    }
    return -1;
}

@noinline
@used
fn cond_sum_i32(xs: []i32, thresh: i32) i32 {
    let mut acc: i32 = 0;
    let mut i: usize = 0;
    while i < xs.len() {
        let v = xs[i];
        if v > thresh {
            acc = acc.wrapping_add(v);
        }
        i += 1;
    }
    return acc;
}

fn main(argv: Vector<str>) i32 {
    if argv.len() > 1 {
        if argv[1] == "panic_a" {
            let _ = multi_panic_sw(-1, 1, 2, 3, 0);
        } else if argv[1] == "panic_b" {
            let _ = multi_panic_sw(1, -2, 2, 3, 0);
        } else if argv[1] == "panic_c" {
            let _ = multi_panic_sw(1, 2, -3, 3, 0);
        } else if argv[1] == "panic_empty" {
            let empty: [Pair; 0] = [];
            let _ = struct_slice_loop_checked(empty[0..0], 2);
        }
        return 0;
    }
    let ps: [Pair; 5] = [
        Pair { a: 1, b: 2, c: 3, d: 4 },
        Pair { a: 5, b: 6, c: 7, d: 8 },
        Pair { a: 9, b: 10, c: 11, d: 12 },
        Pair { a: 13, b: 14, c: 15, d: 16 },
        Pair { a: 17, b: 18, c: 19, d: 20 },
    ];
    if struct_slice_loop_checked(ps[0..5], 3) != 630 {
        return 1;
    }
    let nums64: [i64; 6] = [10, 20, 30, 40, 50, 60];
    if for_in_sum_checked(nums64[0..6]) != 210 {
        return 2;
    }
    if multi_panic_sw(1, 2, 3, 4, 0) != 10 {
        return 3;
    }
    let slow_m = multi_panic_sw(2, 3, 4, 5, 1);
    let e1 = heavy_cold(2, 3, 4, 5);
    let e2 = heavy_cold(e1, 3, 5, 7);
    if slow_m != e1 + e2 + 14 {
        return 4;
    }
    if multi_panic_csr(heavy_cold, 2, 3, 4, 5, 0) != 14 {
        return 5;
    }
    if multi_panic_csr(heavy_cold, 2, 3, 4, 5, 1) != e1 + e2 + 14 {
        return 6;
    }
    // tail_fn_7args(1,2,3,4,5,6,7) -> callee_7args(2,3,4,5,6,7,2)
    // = 2*1 + 3*2 + 4*3 + 5*5 + 6*7 + 7*11 + 2*13 = 2+6+12+25+42+77+26 = 190
    if tail_fn_7args(1, 2, 3, 4, 5, 6, 7) != 190 {
        return 7;
    }
    // tail_dyn_many_args(weighted_8args, 1,2,3,4,5,6,7,8) -> weighted_8args(8,7,6,5,4,3,2,1)
    // = 8*1 + 7*3 + 6*5 + 5*7 + 4*11 + 3*13 + 2*17 + 1*19 = 8+21+30+35+44+39+34+19 = 230
    if tail_dyn_many_args(weighted_8args, 1, 2, 3, 4, 5, 6, 7, 8) != 230 {
        return 8;
    }
    let bias = Bias { v: 100 };
    if vtbl_loop(nums64[0..0], &bias) != 0 {
        return 9;
    }
    if vtbl_loop(nums64[0..6], &bias) != 810 {
        return 10;
    }
    if shared_nonconst_ret(4, 5, 7, false) != 34 {
        return 11;
    }
    if shared_nonconst_ret(4, 5, 7, true) != cold_compute(4, 5) * 3 + 7 {
        return 12;
    }
    let mut arr: [i32; 37] = [0; 37];
    let mut expected_sum: i32 = 0;
    let mut expected_cond: i32 = 0;
    for k in 0usize..37usize {
        let val = (k as i32) * 2 - 10;
        arr[k] = val;
        expected_sum += val;
        if val > 15 {
            expected_cond += val;
        }
    }
    if sum_loop(arr[0..37]) != expected_sum {
        return 13;
    }
    if binary_search_i32(arr[0..37], 14) != 12 {
        return 14;
    }
    if binary_search_i32(arr[0..37], 15) != -1 {
        return 15;
    }
    if cond_sum_i32(arr[0..37], 15) != expected_cond {
        return 16;
    }
    return 0;
}
)";

fn run_case(p: &cli::Proj, arg: str) cli::CliResult {
    let root = p.dir();
    let mut cmd = if arg.len() == 0 {
        format("\"{}/bin{}\"", root, unsafe str::from_cstr(cli::binext()))
    } else {
        format("\"{}/bin{}\" {}", root, unsafe str::from_cstr(cli::binext()), arg)
    };
    let mut op = format("{}/.caseout", root);
    return cli::exec_env(cmd.cstr(), op.cstr(), "");
}

@test
fn ra_shrinkwrap_runtime_and_panic_paths() {
    let p = cli::proj_new();
    p.mkfile("main.spc", CORPUS_SPC);
    let b = p.native_build("--profile=release", "main.spc");
    assert(b.ok(), b.text());

    let ok_r = run_case(&p, "");
    assert(ok_r.ok(), ok_r.text());

    let pa = run_case(&p, "panic_a");
    assert(!pa.ok() && pa.out_has("neg a"), pa.text());
    let pb = run_case(&p, "panic_b");
    assert(!pb.ok() && pb.out_has("neg b"), pb.text());
    let pc = run_case(&p, "panic_c");
    assert(!pc.ok() && pc.out_has("neg c"), pc.text());
    let pe = run_case(&p, "panic_empty");
    assert(!pe.ok() && pe.out_has("empty"), pe.text());
}

@test
fn ra_shrinkwrap_asm_arm64_macos() {
    let p = cli::proj_new();
    p.mkfile("main.spc", CORPUS_SPC);
    let r = cli::superc_in(p.dir(), "inspect -O3 --asm --target=macos --arch=aarch64 main.spc");
    assert(r.ok(), r.text());
    let out = r.text();

    // ARM64 high-pressure warm loops decline `vreg_no_csr` and use CSRs with zero hot-loop spills.
    let s_struct = asm_fn_slice(out, "struct_slice_loop_checked");
    assert(s_struct.find("x19") >= 0, s_struct);
    assert(s_struct.find("sub sp, sp,") < 0, s_struct);
    assert(s_struct.find("[sp, #16]") >= 0, s_struct);
    assert(s_struct.find("ldr x") < 0, s_struct);

    let s_sum = asm_fn_slice(out, "for_in_sum_checked");
    assert(s_sum.find("str x0, [sp]") < 0, s_sum);

    // Pre-prologue noreturn panic edges omit x19..x24 CSR saves and emit no trampoline `b`.
    let s_mp = asm_fn_slice(out, "multi_panic_csr");
    assert_eq(count_sub(s_mp, "stp x24, x23"), 1);
    assert_eq(count_sub(s_mp, "stp x22, x21"), 1);
    assert_eq(count_sub(s_mp, "stp x20, x19"), 1);
    assert_eq(count_sub(s_mp, "stp x29, x30, [sp, #-16]!"), 3);

    let s_bs = asm_fn_slice(out, "binary_search_i32");
    assert_eq(count_sub(s_bs, "stp x29, x30, [sp, #-16]!"), 2);

    // vtable address hoisted out of hot loop into CSR (`adrp` appears once, not inside loop).
    let s_vt = asm_fn_slice(out, "vtbl_loop");
    assert_eq(count_sub(s_vt, "Bias__Adder__vtbl"), 2);
    assert(s_vt.find("adrp x2") >= 0 || s_vt.find("adrp x19") >= 0, s_vt);
}

@test
fn ra_shrinkwrap_asm_linux_x64() {
    let p = cli::proj_new();
    p.mkfile("main.spc", CORPUS_SPC);
    let r = cli::superc_in(p.dir(), "inspect -O3 --asm --target=linux --arch=x86_64 main.spc");
    assert(r.ok(), r.text());
    let out = r.text();

    // Pre-prologue noreturn panic edges do not duplicate CSR pushes.
    let s_mp = asm_fn_slice(out, "multi_panic_csr");
    assert_eq(count_sub(s_mp, "pushq %rbx"), 1);
    assert_eq(count_sub(s_mp, "subq $48, %rsp"), 1);
    assert_eq(count_sub(s_mp, "subq $8, %rsp"), 3);

    // Sibling tail calls with stack args reuse caller's incoming stack area (0-byte frame).
    let s_t7 = asm_fn_slice(out, "tail_fn_7args");
    assert(s_t7.find("subq") < 0, s_t7);
    assert(s_t7.find("call ") < 0 && s_t7.find("callq") < 0, s_t7);
    assert(s_t7.find("jmp ") >= 0 && s_t7.find("callee_7args") >= 0, s_t7);

    let s_td = asm_fn_slice(out, "tail_dyn_many_args");
    assert(s_td.find("subq") < 0, s_td);
    assert(s_td.find("call ") < 0 && s_td.find("callq") < 0, s_td);
    assert(s_td.find("jmpq *") >= 0, s_td);

    // `leaq Bias__Adder__vtbl` hoisted out of loop into CSR (not loaded into `%rsi`).
    let s_vt = asm_fn_slice(out, "vtbl_loop");
    assert(s_vt.find("leaq (%rip), %rsi") < 0, s_vt);
    assert_eq(count_sub(s_vt, "Bias__Adder__vtbl"), 1);
    assert(
        s_vt.find("leaq (%rip), %r15") >= 0 || s_vt.find("leaq (%rip), %r14") >= 0 || s_vt.find("leaq (%rip), %r13") >= 0 || s_vt.find(
            "leaq (%rip), %r12",
        ) >= 0 || s_vt.find("leaq (%rip), %rbx") >= 0 || s_vt.find("leaq (%rip), %rbp") >= 0,
        s_vt,
    );
}

@test
fn ra_shrinkwrap_asm_win64_and_avx2() {
    let p = cli::proj_new();
    p.mkfile("main.spc", CORPUS_SPC);

    let rw = cli::superc_in(p.dir(), "inspect -O3 --asm --target=windows --arch=x86_64 main.spc");
    assert(rw.ok(), rw.text());
    let wout = rw.text();

    // Win64 csr_sw pre-prologue noreturn panic edges have zero CSR save stubs.
    let w_mp = asm_fn_slice(wout, "multi_panic_csr");
    assert_eq(count_sub(w_mp, "movq %rbx, 64(%rsp)"), 1);
    assert_eq(count_sub(w_mp, "subq $72, %rsp"), 1);

    // Win64 sibling tail calls with stack args (0-byte frame on 7-arg, SEH `rex64 jmpq *` on 8-arg indirect).
    let w_t7 = asm_fn_slice(wout, "tail_fn_7args");
    assert(w_t7.find("subq") < 0, w_t7);
    assert(w_t7.find("call ") < 0 && w_t7.find("callq") < 0, w_t7);
    assert(w_t7.find("jmp ") >= 0 && w_t7.find("callee_7args") >= 0, w_t7);

    let w_td = asm_fn_slice(wout, "tail_dyn_many_args");
    assert(w_td.find("call ") < 0 && w_td.find("callq") < 0, w_td);
    assert(w_td.find("rex64 jmpq *") >= 0, w_td);

    // Win64 vtable address hoisted out of loop into CSR.
    let w_vt = asm_fn_slice(wout, "vtbl_loop");
    assert(w_vt.find("leaq (%rip), %rdx") < 0, w_vt);
    assert_eq(count_sub(w_vt, "Bias__Adder__vtbl"), 1);

    // Win64 shrink-wrapping succeeds on non-constant `O_RET` and warm loops (0-stack fast path).
    let w_shr = asm_fn_slice(wout, "shared_nonconst_ret");
    assert(w_shr.find("0000:  subq") < 0, w_shr);
    assert(w_shr.find("pushq") < 0, w_shr);
    let w_bs = asm_fn_slice(wout, "binary_search_i32");
    assert(w_bs.find("0000:  subq") < 0, w_bs);
    assert(w_bs.find("pushq") < 0, w_bs);
    let w_sl = asm_fn_slice(wout, "sum_loop");
    assert(w_sl.find("0000:  subq") < 0, w_sl);
    assert(w_sl.find("pushq") < 0, w_sl);

    // Win64 `cond_sum_i32` exhausts volatile xmm0..5 without saving xmm6.
    let w_cs_sse = asm_fn_slice(wout, "cond_sum_i32");
    assert(w_cs_sse.find("%xmm6") < 0, w_cs_sse);
    assert(w_cs_sse.find("subq") < 0, w_cs_sse);

    // Win64 x86-64-v3 `cond_sum_i32` exhausts volatile ymm0..5 with zero xmm6..8 saves.
    let rv3 = cli::superc_in(
        p.dir(),
        "inspect -O3 --asm --target=windows --arch=x86_64 --target-cpu=x86-64-v3 main.spc",
    );
    assert(rv3.ok(), rv3.text());
    let v3out = rv3.text();
    let w_cs_v3 = asm_fn_slice(v3out, "cond_sum_i32");
    assert(w_cs_v3.find("%xmm6") < 0, w_cs_v3);
    assert(w_cs_v3.find("%xmm7") < 0, w_cs_v3);
    assert(w_cs_v3.find("%xmm8") < 0, w_cs_v3);
    assert(w_cs_v3.find("%ymm6") < 0, w_cs_v3);
    assert(w_cs_v3.find("%ymm7") < 0, w_cs_v3);
    assert(w_cs_v3.find("%ymm8") < 0, w_cs_v3);
    assert(w_cs_v3.find("subq") < 0, w_cs_v3);
    assert(w_cs_v3.find("%ymm4") >= 0, w_cs_v3);
}
