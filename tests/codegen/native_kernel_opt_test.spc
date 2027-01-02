// Tests for cross-target LIR, ARM64, and x86-64 optimizations targeting
// widening vector reductions, loop-invariant base+offset hoisting,
// square-bound overflow versioning, rem/div quotient reuse, toroidal BCE +
// narrow clean_z, and mul-const/shift/CSR-pair codegen.
import tests::cli_harness as cli;

const SUITE_SRC: str = M"(import stdlib;

@noinline
@export("k_pipeline")
fn k_pipeline(xs: []u32) u64 {
    let mut acc: u64 = 0;
    for x in xs {
        let a = x.wrapping_mul(3).wrapping_add(1);
        let b = a ^ (a >> 7);
        if (a & 5) != 0 {
            acc = acc.wrapping_add(b as u64);
        }
    }
    return acc;
}

@noinline
@export("k_mul_consts")
fn k_mul_consts(xs: []u32) u64 {
    let mut acc: u64 = 0;
    for x in xs {
        let a = x.wrapping_mul(5).wrapping_add(x.wrapping_mul(7));
        let b = x.wrapping_mul(9).wrapping_add(x.wrapping_mul(17));
        acc = acc.wrapping_add((a ^ b) as u64);
    }
    return acc;
}

@noinline
@export("k_crc")
fn k_crc(data: []u8, tbl: &[u32; 1024]) u32 {
    let mut crc: u32 = 0xFFFFFFFF;
    let mut i: usize = 0;
    let n = data.len();
    while i + 4 <= n {
        let w = (data[i] as u32)
            | ((data[i + 1] as u32) << 8)
            | ((data[i + 2] as u32) << 16)
            | ((data[i + 3] as u32) << 24);
        let x = crc ^ w;
        crc = tbl[(x & 0xFF) as usize + 768]
            ^ tbl[((x >> 8) & 0xFF) as usize + 512]
            ^ tbl[((x >> 16) & 0xFF) as usize + 256]
            ^ tbl[((x >> 24) & 0xFF) as usize];
        i += 4;
    }
    return ~crc;
}

@noinline
@export("k_divsum_u64")
fn k_divsum_u64(n: u64) u64 {
    if n == 0 {
        return 0;
    }
    let mut s: u64 = 0;
    let mut d: u64 = 1;
    while d * d < n {
        if n % d == 0 {
            s += d + n / d;
        }
        d += 1;
    }
    if d * d == n {
        s += d;
    }
    return s;
}

@noinline
@export("k_divsum_wrap_u64")
fn k_divsum_wrap_u64(n: u64) u64 {
    let mut s: u64 = 0;
    let mut d: u64 = 1;
    while d * d < n {
        if n % d == 0 {
            s = s.wrapping_add(d).wrapping_add(n / d);
        }
        d += 1;
    }
    if d * d == n {
        s = s.wrapping_add(d);
    }
    return s;
}

@noinline
@export("k_divsum_u32_lt")
fn k_divsum_u32_lt(n: u32) u32 {
    let mut s: u32 = 0;
    let mut d: u32 = 1;
    while d * d < n {
        if n % d == 0 {
            s = s.wrapping_add(d).wrapping_add(n / d);
        }
        d += 1;
    }
    return s;
}

@noinline
@export("k_divsum_u32_le")
fn k_divsum_u32_le(n: u32) u32 {
    let mut s: u32 = 0;
    let mut d: u32 = 1;
    while d * d <= n {
        if n % d == 0 {
            s = s.wrapping_add(d).wrapping_add(n / d);
        }
        d += 1;
    }
    return s;
}

@noinline
@export("k_rem_div_s64")
fn k_rem_div_s64(a: i64, b: i64) i64 {
    if b == 0 || (a == i64::MIN && b == -1) {
        return 0;
    }
    let r = a % b;
    if r == 0 {
        return a / b;
    }
    return r.wrapping_add(a / b);
}

@noinline
@export("k_life_step")
fn k_life_step(grid: []u8, next: &mut Vector<u8>, n: usize) {
    for y in 0..n {
        let ym = if y == 0 { n - 1 } else { y - 1 };
        let yp = if y + 1 == n { 0 } else { y + 1 };
        let r0 = ym * n;
        let r1 = y * n;
        let r2 = yp * n;
        for x in 0..n {
            let xm = if x == 0 { n - 1 } else { x - 1 };
            let xp = if x + 1 == n { 0 } else { x + 1 };
            let nb = grid[r0 + xm] + grid[r0 + x] + grid[r0 + xp]
                + grid[r1 + xm] + grid[r1 + xp]
                + grid[r2 + xm] + grid[r2 + x] + grid[r2 + xp];
            let alive = grid[r1 + x] == 1;
            next[r1 + x] = if nb == 3 || (nb == 2 && alive) { 1u8 } else { 0u8 };
        }
    }
}

@noinline
@export("k_u8_add_chain")
fn k_u8_add_chain(a: u8, b: u8, c: u8) u8 {
    return a + b + c;
}

struct KNode {
    tag: u32,
    val: u32,
    l: u32,
    r: u32,
}

@noinline
@export("k_pass_tree")
fn k_pass_tree(src: []KNode, dst: &mut Vector<KNode>, idx: u32) u32 {
    let t = src[idx as usize];
    if t.tag == 0 {
        let ni = dst.len() as u32;
        dst.push(KNode { tag: 0, val: t.val.wrapping_mul(3).wrapping_add(1), l: 0, r: 0 });
        return ni;
    }
    let nl = k_pass_tree(src, dst, t.r);
    let nr = k_pass_tree(src, dst, t.l);
    let ni = dst.len() as u32;
    dst.push(KNode { tag: t.tag, val: 0, l: nl, r: nr });
    return ni;
}

@noinline
@export("k_mul_add_pack")
fn k_mul_add_pack(x: u32, y: u32) u64 {
    let a = x.wrapping_mul(3).wrapping_add(1);
    let b = y.wrapping_mul(5).wrapping_sub(3);
    return ((a as u64) << 32) | (b as u64);
}

fn main() i32 {
    let mp = stdlib::getenv("SC_TEST_MODE");
    if mp != null {
        let m = unsafe str::from_cstr(mp);
        if m == "trap_div_lt" {
            // 65535^2 + 1 = 0xFFFE0002: d reaches 65536 and d * d must trap on u32 overflow.
            let _ = k_divsum_u32_lt(0xFFFE0002u32);
            return 0;
        }
        if m == "trap_div_le" {
            // 65535^2 = 0xFFFE0001 with <=: d reaches 65536 and d * d must trap on u32 overflow.
            let _ = k_divsum_u32_le(0xFFFE0001u32);
            return 0;
        }
        if m == "trap_life_oob" {
            let mut g = Vector::<u8>::new();
            let mut nxt = Vector::<u8>::new();
            for _ in 0..8usize {
                g.push(0);
                nxt.push(0);
            }
            // Undersized (len 8 < 4 * 4 = 16): must trap on OOB.
            k_life_step(g.as_slice(), &mut nxt, 4);
            return 0;
        }
        if m == "trap_u8_ovf" {
            let _ = k_u8_add_chain(250, 10, 0);
            return 0;
        }
    }

    // 1. pipeline & SSE2/NEON vector mul-by-const
    let mut xs = Vector::<u32>::new();
    for i in 0..131u32 {
        xs.push(i.wrapping_mul(2654435761u32) ^ (i << 5));
    }
    let mut exp_pipe: u64 = 0;
    let mut exp_mc: u64 = 0;
    for i in 0..xs.len() {
        let x = xs[i];
        let a = x.wrapping_mul(3).wrapping_add(1);
        let b = a ^ (a >> 7);
        if (a & 5) != 0 {
            exp_pipe = exp_pipe.wrapping_add(b as u64);
        }
        let m1 = x.wrapping_mul(5).wrapping_add(x.wrapping_mul(7));
        let m2 = x.wrapping_mul(9).wrapping_add(x.wrapping_mul(17));
        exp_mc = exp_mc.wrapping_add((m1 ^ m2) as u64);
    }
    if k_pipeline(xs.as_slice()) != exp_pipe {
        return 1;
    }
    if k_mul_consts(xs.as_slice()) != exp_mc {
        return 2;
    }

    // 2. crc32c sliced table lookup
    let mut tbl: [u32; 1024] = [0; 1024];
    for i in 0..1024usize {
        tbl[i] = (i as u32).wrapping_mul(0x9E3779B1u32) ^ ((i as u32) << 11);
    }
    let mut buf = Vector::<u8>::new();
    for i in 0..64u8 {
        buf.push(i.wrapping_mul(17).wrapping_add(3));
    }
    let mut exp_crc: u32 = 0xFFFFFFFF;
    let mut ci: usize = 0;
    while ci + 4 <= buf.len() {
        let w = (buf[ci] as u32)
            | ((buf[ci + 1] as u32) << 8)
            | ((buf[ci + 2] as u32) << 16)
            | ((buf[ci + 3] as u32) << 24);
        let x = exp_crc ^ w;
        exp_crc = tbl[(x & 0xFF) as usize + 768]
            ^ tbl[((x >> 8) & 0xFF) as usize + 512]
            ^ tbl[((x >> 16) & 0xFF) as usize + 256]
            ^ tbl[((x >> 24) & 0xFF) as usize];
        ci += 4;
    }
    if k_crc(buf.as_slice(), &tbl) != ~exp_crc {
        return 3;
    }

    // 3. divisor_sum + tight non-overflow bounds + rem/div reuse
    if k_divsum_u64(0) != 0 || k_divsum_u64(1) != 1 || k_divsum_u64(28) != 56 || k_divsum_u64(36) != 91 {
        return 4;
    }
    if k_divsum_wrap_u64(0) != 0 || k_divsum_wrap_u64(1) != 1 || k_divsum_wrap_u64(28) != 56 || k_divsum_wrap_u64(36) != 91 {
        return 11;
    }
    // 65535^2 = 0xFFFE0001 with `<`: d stops at 65535 (no overflow).
    if k_divsum_u32_lt(0xFFFE0001u32) == 0 {
        return 5;
    }
    // 65535^2 - 1 = 0xFFFE0000 with `<=`: d stops at 65535 (no overflow).
    if k_divsum_u32_le(0xFFFE0000u32) == 0 {
        return 6;
    }
    if k_rem_div_s64(100, 10) != 10 || k_rem_div_s64(-100, 10) != -10 || k_rem_div_s64(-103, 10) != -13 || k_rem_div_s64(103, -10) != -7 {
        return 7;
    }

    // 4. toroidal life blinker (period 2 on 5x5 grid)
    let mut g = Vector::<u8>::new();
    let mut nxt = Vector::<u8>::new();
    for _ in 0..25usize {
        g.push(0);
        nxt.push(0);
    }
    // Horizontal blinker at row 2, cols 1,2,3
    g[2 * 5 + 1] = 1;
    g[2 * 5 + 2] = 1;
    g[2 * 5 + 3] = 1;
    k_life_step(g.as_slice(), &mut nxt, 5);
    // Must become vertical blinker at col 2, rows 1,2,3
    if nxt[1 * 5 + 2] != 1 || nxt[2 * 5 + 2] != 1 || nxt[3 * 5 + 2] != 1 || nxt[2 * 5 + 1] != 0 || nxt[2 * 5 + 3] != 0 {
        return 8;
    }
    if k_u8_add_chain(100, 100, 55) != 255 {
        return 9;
    }

    // 5. mul_const + imm and shl 32 zext packing
    let pk = k_mul_add_pack(7, 11);
    if pk != ((22u64 << 32) | 52u64) {
        return 10;
    }

    // 6. recursive shrink-wrapped tree pass + partial STLF guard
    let mut tree = Vector::<KNode>::new();
    tree.push(KNode { tag: 0, val: 5, l: 0, r: 0 });
    tree.push(KNode { tag: 0, val: 9, l: 0, r: 0 });
    tree.push(KNode { tag: 1, val: 0, l: 0, r: 1 });
    let mut out_tree = Vector::<KNode>::with_capacity(3);
    let r_idx = k_pass_tree(tree.as_slice(), &mut out_tree, 2);
    if r_idx != 2 || out_tree.len() != 3 || out_tree[0].val != 28 || out_tree[1].val != 16 || out_tree[2].l != 0 || out_tree[2].r != 1 {
        return 12;
    }
    return 0;
}
)";

fn fn_asm(out: str, name: str) String {
    let mut base_hdr = String::from_str(name);
    base_hdr.push_str(".base:\n");
    let mut st = out.find(&base_hdr);
    if st < 0 {
        let mut header = String::from_str(name);
        header.push_str(":\n");
        st = out.find(&header);
    }
    assert(st >= 0, name);
    let rest = out.slice(st as usize, out.len());
    let end = rest.find("\n\n");
    return String::from_str(
        if end >= 0 {
            rest.slice(0, end as usize)
        } else {
            rest
        },
    );
}

const fn count_substr(s: str, pat: str) u32 {
    let mut n: u32 = 0;
    let mut cur = s;
    let mut at = cur.find(pat);
    while at >= 0 {
        n += 1;
        cur = cur.slice(at as usize + pat.len(), cur.len());
        at = cur.find(pat);
    }
    return n;
}

@test
fn native_kernel_opt_runtime_and_traps() {
    let p = cli::proj_new();
    p.mkfile("main.spc", SUITE_SRC);
    let b = p.native_build("-O3", "main.spc");
    assert(b.ok(), b.text());

    let r0 = p.run_bin_env("");
    assert(r0.ok(), r0.text());

    // Exact overflow & OOB trap preservation across all versioned loops and narrow clean_z.
    for env_spec in [
        "SC_TEST_MODE=trap_div_lt ",
        "SC_TEST_MODE=trap_div_le ",
        "SC_TEST_MODE=trap_life_oob ",
        "SC_TEST_MODE=trap_u8_ovf ",
    ] {
        let rt = p.run_bin_env(env_spec);
        assert(!rt.ok(), env_spec);
    }
}

@test
fn native_kernel_opt_asm_arm64_and_x64() {
    let p = cli::proj_new();
    p.mkfile("main.spc", SUITE_SRC);

    // ARM64 -O3 codegen invariants
    let ra = cli::superc_in(p.dir(), "inspect -O3 --asm --target=linux --arch=aarch64 main.spc");
    assert(ra.ok(), ra.text());
    let a64 = ra.text();

    let pipe_a = fn_asm(a64, "k_pipeline");
    let pipe_as = pipe_a.as_str();
    assert(pipe_as.contains(".4s") && pipe_as.contains("uadalp "), pipe_as);
    assert(pipe_as.contains("bic ") && !pipe_as.contains("mvn "), pipe_as);
    assert(
        !pipe_as.contains("mul ") && !pipe_as.contains("ushl ") && !pipe_as.contains("ushll ") && !pipe_as.contains(
            "sshll ",
        ),
        pipe_as,
    );

    let crc_a = fn_asm(a64, "k_crc");
    let crc_as = crc_a.as_str();
    assert(crc_as.contains("#0xc00") || crc_as.contains("#3072"), crc_as);
    assert(crc_as.contains("#0x800") || crc_as.contains("#2048"), crc_as);
    assert(crc_as.contains("#0x400") || crc_as.contains("#1024"), crc_as);
    assert(crc_as.contains("uxtw #2"), crc_as);

    let div_a = fn_asm(a64, "k_divsum_u64");
    // 1 udiv in fast square-bound loop + 1 in slow fallback loop (was 2 per loop).
    assert_eq(count_substr(&div_a, "udiv "), 2);
    let divw_a = fn_asm(a64, "k_divsum_wrap_u64");
    let divw_as = divw_a.as_str();
    assert_eq(count_substr(divw_as, "udiv "), 2);
    assert(divw_as.contains("csel "), divw_as);
    let rds_a = fn_asm(a64, "k_rem_div_s64");
    assert_eq(count_substr(&rds_a, "sdiv "), 1);

    let pt_a = fn_asm(a64, "k_pass_tree");
    let pt_as = pt_a.as_str();
    let pt_ret = pt_as.find("  ret\n");
    let pt_stp = pt_as.find("  stp x2");
    assert(pt_ret >= 0 && pt_stp >= 0 && pt_ret < pt_stp, pt_as);
    let pt_leaf = pt_as.slice(0, pt_ret as usize);
    assert(!pt_leaf.contains("  ldp "), pt_as);
    assert(pt_as.contains("  ldp w"), pt_as);
    let pt_after_ret = pt_as.slice(pt_ret as usize + 6, pt_as.len());
    let pt_ret2 = pt_after_ret.find("  ret\n");
    let pt_grow = pt_after_ret.find("grow_for");
    assert(pt_ret2 >= 0 && pt_grow >= 0 && pt_ret2 < pt_grow, pt_as);

    let life_a = fn_asm(a64, "k_life_step");
    assert(!life_a.as_str().contains("  uxtb "), life_a.as_str());

    let pack_a = fn_asm(a64, "k_mul_add_pack");
    let pack_as = pack_a.as_str();
    assert(pack_as.contains("orr ") && pack_as.contains("lsl #32"), pack_as);

    // x86-64 -O3 codegen invariants
    let rx = cli::superc_in(p.dir(), "inspect -O3 --asm --target=linux --arch=x86_64 main.spc");
    assert(rx.ok(), rx.text());
    let x64 = rx.text();

    let pipe_x = fn_asm(x64, "k_pipeline");
    let pipe_xs = pipe_x.as_str();
    assert(pipe_xs.contains("paddd ") && !pipe_xs.contains("pmuludq "), pipe_xs);
    assert(pipe_xs.contains("pcmpeqd ") && pipe_xs.contains("pandn "), pipe_xs);
    assert(pipe_xs.contains("psrld $7"), pipe_xs);

    let mc_x = fn_asm(x64, "k_mul_consts");
    assert(!mc_x.as_str().contains("pmuludq "), mc_x.as_str());

    let div_x = fn_asm(x64, "k_divsum_u64");
    // 1 divq in fast square-bound loop + 1 in slow fallback loop (was 2 per loop).
    assert_eq(count_substr(&div_x, "divq "), 2);
    let divw_x = fn_asm(x64, "k_divsum_wrap_u64");
    let divw_xs = divw_x.as_str();
    assert_eq(count_substr(divw_xs, "divq "), 2);
    assert(divw_xs.contains("cmoveq ") || divw_xs.contains("cmovneq "), divw_xs);
    let rds_x = fn_asm(x64, "k_rem_div_s64");
    assert_eq(count_substr(&rds_x, "idivq "), 1);

    let pt_x = fn_asm(x64, "k_pass_tree");
    let pt_xs = pt_x.as_str();
    let pt_xret = pt_xs.find("  retq\n");
    let pt_xpush = pt_xs.find("  pushq ");
    assert(pt_xret >= 0 && pt_xpush >= 0 && pt_xret < pt_xpush, pt_xs);
    let pt_xleaf = pt_xs.slice(0, pt_xret as usize);
    assert(!pt_xleaf.contains("movl 8("), pt_xs);
}
