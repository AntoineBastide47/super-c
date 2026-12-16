// Tests for CPU memory optimizations:
// - Software prefetch (`SYS_PREFETCH_*`), non-temporal load/store (`MEM_NONTEMPORAL`), `SYS_SFENCE`:
//   LIR text round-trip, verifier, evaluator, x86-64 / AArch64 / wasm32 codegen.
// - LIR loop transforms: loop interchange, 2D cache blocking/tiling, indirect gather prefetch.
// - Runtime: `std::mem::volatile` prefetch/NT/sfence, `std::numa` streaming copy/fill (>= 512 KiB),
//   and cache-line-strided bounded MPMC `Channel` ring indexing.
import lir::ir as *;
import lir::verify as verify;
import lir::print as lprint;
import lir::parse as lparse;
import lir::eval as leval;
import lir::opt as lopt;
import lir::run as lrun;
import lir::inline as il;
import lir::loops as lu;
import target::native as nat;
import target::table as tgt;
import std::mem::volatile as vol;
import std::numa as numa;
import std::parallel::channel as chan;
import tests::harness as h;
import tests::cli_harness as cli;

const OPT_BUDGET: lu::Budgets = lu::Budgets {
    peel: 0,
    partial: 0,
    version: 0,
    version_checks: u32::MAX,
    unswitch: 0,
    rotate: 0,
    vector: 2,
    interleave: 2,
    fin: 0,
};

fn parse_and_verify(text: str) Package {
    let mut err = String::new();
    let q = lparse::parse(text, &mut err);
    assert(q.is_some(), err.as_str());
    let p = q.unwrap();
    let mut v = verify::Verifier::new();
    for i in 0..p.syms.len() {
        let s = p.syms[i];
        if s.def != NONE && s.kind == SK_FUNC {
            assert(v.check(&p, p.spell(s.name), &p.bodies[s.def as usize]), v.err.as_str());
        }
    }
    return p;
}

fn body_text(p: &Package, name: str) String {
    let si = p.find_symbol(name);
    assert(si != NONE, name);
    let s = p.syms[si as usize];
    let mut out = String::new();
    lprint::print_body(p, name, &p.bodies[s.def as usize], &mut out);
    return out;
}

fn opt_pkg(text: str) (Package, Package) {
    let before = parse_and_verify(text);
    let mut after = parse_and_verify(text);
    let none = Vector::<bool>::new();
    lrun::optimize(&mut after, &none, lopt::Config { inline: il::SPEED, loops: OPT_BUDGET });
    let mut v = verify::Verifier::new();
    for i in 0..after.syms.len() {
        let s = after.syms[i];
        if s.def != NONE && s.kind == SK_FUNC {
            assert(v.check(&after, after.spell(s.name), &after.bodies[s.def as usize]), v.err.as_str());
        }
    }
    return (before, after);
}

@test
fn lir_prefetch_nontemporal_roundtrip_and_codegen() {
    let src = M"(lir ptr 8
sym @stream_ops fn global
fn @stream_ops
  sig (ptr, ptr) -> i64
b0(v0: ptr, v1: ptr):
  sys.prefetch_r0 v0
  sys.prefetch_r1 v0
  sys.prefetch_r2 v0
  sys.prefetch_rnta v0
  sys.prefetch_w0 v1
  sys.prefetch_w1 v1
  sys.prefetch_w2 v1
  sys.prefetch_wnta v1
  v2 = load.i64 v0 align 8 nt
  store v2, v1 align 8 nt
  sys.sfence
  ret v2
)";
    let p = parse_and_verify(src);
    let printed = body_text(&p, "stream_ops");
    assert(printed.as_str().contains("sys.prefetch_r0"), "prints sys.prefetch_r0");
    assert(printed.as_str().contains("sys.prefetch_w0"), "prints sys.prefetch_w0");
    assert(printed.as_str().contains("sys.prefetch_w1"), "prints sys.prefetch_w1");
    assert(printed.as_str().contains("sys.prefetch_w2"), "prints sys.prefetch_w2");
    assert(printed.as_str().contains("sys.prefetch_wnta"), "prints sys.prefetch_wnta");
    assert(printed.as_str().contains("load.i64") && printed.as_str().contains(" nt"), "prints load nt");
    assert(printed.as_str().contains("store ") && printed.as_str().contains(" nt"), "prints store nt");
    assert(printed.as_str().contains("sys.sfence"), "prints sys.sfence");
    let full = format("lir ptr 8\nsym @stream_ops fn global\n{}", printed.as_str());
    let _ = parse_and_verify(&full);

    // Codegen on ARM64 (macOS), x86-64 (Linux), and wasm32 (WASI, ptr 4).
    let si = p.find_symbol("stream_ops");
    let funcs: []u32 = [si];
    let datas: []u32 = [];
    let targets64: [(i32, i32); 2] = [
        (tgt::axis_index("macos", false), tgt::axis_index("aarch64", true)),
        (tgt::axis_index("linux", false), tgt::axis_index("x86_64", true)),
    ];
    for t in targets64 {
        let mut obj = Vector::<u8>::new();
        let mut err = String::new();
        let ok = nat::object(&p, t.0, t.1, funcs, datas, "", &mut obj, &mut err);
        assert(ok, err.as_str());
        assert(obj.len() > 0, "non-empty object");
    }
    let src32 = M"(lir ptr 4
sym @stream_ops fn global
fn @stream_ops
  sig (ptr, ptr) -> i64
b0(v0: ptr, v1: ptr):
  sys.prefetch_r0 v0
  sys.prefetch_w0 v1
  v2 = load.i64 v0 align 3 nt
  store v2, v1 align 3 nt
  sys.sfence
  ret v2
)";
    let p32 = parse_and_verify(src32);
    let si32 = p32.find_symbol("stream_ops");
    let funcs32: []u32 = [si32];
    let mut obj32 = Vector::<u8>::new();
    let mut err32 = String::new();
    let ok32 = nat::object(
        &p32,
        tgt::axis_index("wasm", false),
        tgt::axis_index("wasm32", true),
        funcs32,
        datas,
        "",
        &mut obj32,
        &mut err32,
    );
    assert(ok32, err32.as_str());
    assert(obj32.len() > 0, "non-empty wasm32 object");
}

@test
fn lir_loop_interchange_column_major() {
    // Column-major outer-j / inner-i copy of an NxN matrix: `dst[i*N + j] = src[i*N + j]`.
    // Swapping `(j, i)` -> `(i, j)` makes both loads and stores unit-stride in the inner loop.
    let src = M"(lir ptr 8
sym @col_copy fn global
sym @drive_col_copy fn global
fn @col_copy
  sig (ptr, ptr, i64) -> void
  ref p0 0 noalias readonly
  ref p1 0 noalias
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  jmp b1(v3)
b1(v4: i64):
  v5 = icmp.ult v4, v2
  br v5, b2, b6
b2:
  v6 = iconst.i64 0
  jmp b3(v6)
b3(v7: i64):
  v8 = icmp.ult v7, v2
  br v8, b4, b5
b4:
  v9 = mul.i64 v7, v2
  v10 = add.i64 v9, v4
  v11 = ptradd v0, v10 * 8
  v12 = load.i64 v11 align 3
  v13 = ptradd v1, v10 * 8
  store v12, v13 align 3
  v14 = iconst.i64 1
  v15 = add.i64 v7, v14
  jmp b3(v15)
b5:
  v16 = iconst.i64 1
  v17 = add.i64 v4, v16
  jmp b1(v17)
b6:
  ret
fn @drive_col_copy
  sig () -> i64
  slot s0 size 288 align 3
  slot s1 size 288 align 3
b0:
  v0 = slotaddr s0
  v1 = slotaddr s1
  v2 = iconst.i64 0
  v3 = iconst.i64 36
  jmp b1(v2)
b1(v4: i64):
  v5 = icmp.ult v4, v3
  br v5, b2, b3
b2:
  v6 = iconst.i64 17
  v7 = mul.i64 v4, v6
  v8 = iconst.i64 3
  v9 = add.i64 v7, v8
  v10 = ptradd v0, v4 * 8
  store v9, v10 align 8
  v11 = iconst.i64 1
  v12 = add.i64 v4, v11
  jmp b1(v12)
b3:
  v13 = iconst.i64 6
  call @col_copy(v0, v1, v13) : (ptr, ptr, i64) -> void
  jmp b4(v2, v2)
b4(v14: i64, v15: i64):
  v16 = icmp.ult v14, v3
  br v16, b5, b6
b5:
  v17 = ptradd v1, v14 * 8
  v18 = load.i64 v17 align 8
  v19 = iconst.i64 31
  v20 = mul.i64 v15, v19
  v21 = add.i64 v20, v18
  v22 = iconst.i64 1
  v23 = add.i64 v14, v22
  jmp b4(v23, v21)
b6:
  ret v15
)";
    let (before, after) = opt_pkg(src);
    let txt = body_text(&after, "col_copy");
    assert(txt.as_str().contains("tiled"), "interchange marks outer header tiled");
    let mut eb = leval::Eval::new(&before);
    let mut ea = leval::Eval::new(&after);
    let no: []u64 = [];
    let rb = eb.run(before.find_symbol("drive_col_copy"), no);
    let ra = ea.run(after.find_symbol("drive_col_copy"), no);
    assert(rb.kind == leval::EV_OK && ra.kind == leval::EV_OK && rb.value == ra.value, "interchange result matches");
}

@test
fn lir_loop_tile_2d_transpose() {
    // 2D matrix transpose: `dst[i*N + j] = src[j*N + i]`. Neither order makes both unit-stride,
    // so 2D cache blocking tiles it into 32x32 blocks.
    let src = M"(lir ptr 8
sym @transpose fn global
sym @drive_transpose fn global
fn @transpose
  sig (ptr, ptr, i64) -> void
  ref p0 0 noalias readonly
  ref p1 0 noalias
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  jmp b1(v3)
b1(v4: i64):
  v5 = icmp.ult v4, v2
  br v5, b2, b6
b2:
  v6 = iconst.i64 0
  jmp b3(v6)
b3(v7: i64):
  v8 = icmp.ult v7, v2
  br v8, b4, b5
b4:
  v9 = mul.i64 v7, v2
  v10 = add.i64 v9, v4
  v11 = ptradd v0, v10 * 8
  v12 = load.i64 v11 align 3
  v13 = mul.i64 v4, v2
  v14 = add.i64 v13, v7
  v15 = ptradd v1, v14 * 8
  store v12, v15 align 3
  v16 = iconst.i64 1
  v17 = add.i64 v7, v16
  jmp b3(v17)
b5:
  v18 = iconst.i64 1
  v19 = add.i64 v4, v18
  jmp b1(v19)
b6:
  ret
fn @drive_transpose
  sig () -> i64
  slot s0 size 10952 align 3
  slot s1 size 10952 align 3
b0:
  v0 = slotaddr s0
  v1 = slotaddr s1
  v2 = iconst.i64 0
  v3 = iconst.i64 1369
  jmp b1(v2)
b1(v4: i64):
  v5 = icmp.ult v4, v3
  br v5, b2, b3
b2:
  v6 = iconst.i64 31
  v7 = mul.i64 v4, v6
  v8 = iconst.i64 7
  v9 = add.i64 v7, v8
  v10 = ptradd v0, v4 * 8
  store v9, v10 align 8
  v11 = iconst.i64 1
  v12 = add.i64 v4, v11
  jmp b1(v12)
b3:
  v13 = iconst.i64 37
  call @transpose(v0, v1, v13) : (ptr, ptr, i64) -> void
  jmp b4(v2, v2)
b4(v14: i64, v15: i64):
  v16 = icmp.ult v14, v3
  br v16, b5, b6
b5:
  v17 = ptradd v1, v14 * 8
  v18 = load.i64 v17 align 8
  v19 = iconst.i64 131
  v20 = mul.i64 v15, v19
  v21 = add.i64 v20, v18
  v22 = iconst.i64 1
  v23 = add.i64 v14, v22
  jmp b4(v23, v21)
b6:
  ret v15
)";
    let (before, after) = opt_pkg(src);
    let txt = body_text(&after, "transpose");
    assert(txt.as_str().contains("tiled"), "transpose tiled into 32x32 blocks");
    let mut eb = leval::Eval::new(&before);
    let mut ea = leval::Eval::new(&after);
    let no: []u64 = [];
    let rb = eb.run(before.find_symbol("drive_transpose"), no);
    let ra = ea.run(after.find_symbol("drive_transpose"), no);
    assert(rb.kind == leval::EV_OK && ra.kind == leval::EV_OK && rb.value == ra.value, "tiled transpose matches");
}

@test
fn lir_indirect_gather_prefetch() {
    // Non-reducible indirect gather `acc = (acc * 31) ^ table[idx[i]]` emits `sys.prefetch_r0`,
    // and indirect RMW scatter `hist[idx[i]] += 1` emits a single deduplicated `sys.prefetch_w0`.
    let src = M"(lir ptr 8
sym @gather_hash fn global
sym @scatter_hist fn global
sym @drive_gather fn global
fn @gather_hash
  sig (ptr, ptr, i64) -> i64
  ref p0 0 noalias readonly
  ref p1 0 noalias readonly
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  jmp b1(v3, v3)
b1(v4: i64, v5: i64):
  v6 = icmp.ult v4, v2
  br v6, b2, b3
b2:
  v7 = ptradd v0, v4 * 4
  v8 = load.i32 v7 align 2
  v9 = zext.i64 v8
  v10 = ptradd v1, v9 * 8
  v11 = load.i64 v10 align 3
  v12 = iconst.i64 31
  v13 = mul.i64 v5, v12
  v14 = xor.i64 v13, v11
  v15 = iconst.i64 1
  v16 = add.i64 v4, v15
  jmp b1(v16, v14)
b3:
  ret v5
fn @scatter_hist
  sig (ptr, ptr, i64) -> void
  ref p0 0 noalias readonly
  ref p1 0 noalias
b0(v0: ptr, v1: ptr, v2: i64):
  v3 = iconst.i64 0
  jmp b1(v3)
b1(v4: i64):
  v5 = icmp.ult v4, v2
  br v5, b2, b3
b2:
  v6 = ptradd v0, v4 * 4
  v7 = load.i32 v6 align 2
  v8 = zext.i64 v7
  v9 = ptradd v1, v8 * 8
  v10 = load.i64 v9 align 3
  v11 = iconst.i64 1
  v12 = add.i64 v10, v11
  store v12, v9 align 3
  v13 = add.i64 v4, v11
  jmp b1(v13)
b3:
  ret
fn @drive_gather
  sig () -> i64
  slot s0 size 160 align 2
  slot s1 size 512 align 3
b0:
  v0 = slotaddr s0
  v1 = slotaddr s1
  v2 = iconst.i64 0
  v3 = iconst.i64 64
  jmp b1(v2)
b1(v4: i64):
  v5 = icmp.ult v4, v3
  br v5, b2, b3
b2:
  v6 = iconst.i64 100
  v7 = mul.i64 v4, v6
  v8 = iconst.i64 1
  v9 = add.i64 v7, v8
  v10 = ptradd v1, v4 * 8
  store v9, v10 align 3
  v11 = add.i64 v4, v8
  jmp b1(v11)
b3:
  v12 = iconst.i64 40
  jmp b4(v2)
b4(v13: i64):
  v14 = icmp.ult v13, v12
  br v14, b5, b6
b5:
  v15 = iconst.i64 7
  v16 = mul.i64 v13, v15
  v17 = iconst.i64 3
  v18 = add.i64 v16, v17
  v19 = iconst.i64 63
  v20 = and.i64 v18, v19
  v21 = trunc.i32 v20
  v22 = ptradd v0, v13 * 4
  store v21, v22 align 2
  v23 = iconst.i64 1
  v24 = add.i64 v13, v23
  jmp b4(v24)
b6:
  call @scatter_hist(v0, v1, v12) : (ptr, ptr, i64) -> void
  v25 = call.i64 @gather_hash(v0, v1, v12) : (ptr, ptr, i64) -> i64
  ret v25
)";
    let (before, after) = opt_pkg(src);
    let gt = body_text(&after, "gather_hash");
    assert(gt.as_str().contains("sys.prefetch_r0"), "indirect gather emits prefetch_r0");
    assert(gt.as_str().contains("prefetched"), "gather header marked prefetched");
    let st = body_text(&after, "scatter_hist");
    assert(st.as_str().contains("sys.prefetch_w0"), "indirect scatter RMW emits prefetch_w0");
    assert(!st.as_str().contains("sys.prefetch_r0"), "RMW scatter deduplicates read prefetch into RFO");
    assert(st.as_str().contains("prefetched"), "scatter header marked prefetched");
    let mut eb = leval::Eval::new(&before);
    let mut ea = leval::Eval::new(&after);
    let no: []u64 = [];
    let rb = eb.run(before.find_symbol("drive_gather"), no);
    let ra = ea.run(after.find_symbol("drive_gather"), no);
    assert(
        rb.kind == leval::EV_OK && ra.kind == leval::EV_OK && rb.value == ra.value,
        "prefetched gather/scatter matches",
    );
}

@test
fn runtime_prefetch_nontemporal_and_numa_streaming() {
    // Direct std::mem::volatile prefetch + non-temporal load/store + sfence.
    let mut buf = Vector::<u64>::with_capacity(64);
    for i in 0..64u64 {
        buf.push(i * 13);
    }
    let p = buf.as_mut_ptr();
    vol::prefetch_read(p, vol::Locality::T0);
    vol::prefetch_read(p, vol::Locality::T1);
    vol::prefetch_read(p, vol::Locality::T2);
    vol::prefetch_read(p, vol::Locality::Nta);
    unsafe vol::prefetch_write(p + 8, vol::Locality::T0);
    unsafe vol::prefetch_write(p + 8, vol::Locality::T1);
    unsafe vol::prefetch_write(p + 8, vol::Locality::T2);
    unsafe vol::prefetch_write(p + 8, vol::Locality::Nta);
    unsafe vol::write_nontemporal(p + 4, 0xCAFEBABE12345678u64);
    vol::sfence();
    let got = unsafe vol::read_nontemporal(p + 4);
    assert(got == 0xCAFEBABE12345678u64, "nontemporal write/read roundtrip");

    // std::numa streaming fill_parallel & copy_parallel above 512 KiB threshold.
    let len: usize = 600 * 1024;
    let mut src = Vector::<u8>::with_capacity(len);
    let mut dst = Vector::<u8>::with_capacity(len);
    src.resize_default(len);
    dst.resize_default(len);
    numa::fill_parallel(&mut src, 0x5Au8);
    assert(src[0] == 0x5Au8 && src[17] == 0x5Au8 && src[len / 2] == 0x5Au8 && src[len - 1] == 0x5Au8, "fill_parallel");
    src.set(0, 0xA1u8);
    src.set(15, 0xB2u8);
    src.set(len / 2 + 3, 0xC3u8);
    src.set(len - 1, 0xD4u8);
    numa::copy_parallel(&mut dst, &src);
    assert(
        dst[0] == 0xA1u8 && dst[15] == 0xB2u8 && dst[len / 2 + 3] == 0xC3u8 && dst[len - 1] == 0xD4u8 && dst[100] == 0x5Au8,
        "copy_parallel streaming",
    );
}

@test
fn channel_strided_ring_single_and_batch_wraparound() {
    // Power-of-two small-slot bounded channel (cap = 256 >= 256, sizeof(ChanSlot<u64>) = 16 < LINE):
    // exercises the bijective cache-line-strided index rotation and sequential inverse-rotation init
    // across > 3 full wrap-arounds.
    let ch = chan::Channel::<u64>::bounded(256);
    let tx = ch.sender();
    let rx = ch.receiver();
    for round in 0..4u64 {
        for i in 0..200u64 {
            let ok = switch tx.try_send(round * 1000 + i) {
                chan::SendResult::Sent => true,
                chan::SendResult::Rejected(_) => false,
            };
            assert(ok, "single send");
        }
        for i in 0..200u64 {
            let v = rx.try_recv();
            assert(v.is_some() && v.unwrap() == round * 1000 + i, "single recv FIFO");
        }
    }
    // Batch push/pop across wrap-around.
    let mut batch = Vector::<u64>::new();
    for i in 0..160u64 {
        batch.push(9000 + i);
    }
    let sent = tx.send_batch(&mut batch);
    assert(sent == 160, "batch send count");
    let mut got = Vector::<u64>::new();
    let recvd = rx.recv_batch(&mut got, 160);
    assert(recvd == 160 && got.len() == 160, "batch recv count");
    for i in 0..160usize {
        assert(got[i] == 9000 + i as u64, "batch FIFO order");
    }
}

@test
fn lir_bce_guarded_nest_interchange_and_tiling() {
    // BCE-versioned column-major nest: entry block checks `(n - 1) * n + j <u cap` and branches to a
    // `cold` fallback inner loop. `nest_memory_opt` hoists the monotone guard to `g_chk`, interchanges
    // the fast nest, and preserves fallback execution when `cap < n * n`.
    let src = M"(lir ptr 8
sym @guarded_col_copy fn global
sym @drive_guarded fn global
fn @guarded_col_copy
  sig (ptr, ptr, i64, i64) -> void
  ref p0 0 noalias readonly
  ref p1 0 noalias
b0(v0: ptr, v1: ptr, v2: i64, v3: i64):
  v4 = iconst.i64 0
  v5 = iconst.i64 1
  v6 = sub.i64 v2, v5
  v7 = mul.i64 v6, v2
  jmp b1(v4)
b1(v8: i64):
  v9 = icmp.ult v8, v2
  br v9, b2, b12
b2:
  v10 = ptradd v0, v8 * 8
  v11 = ptradd v1, v8 * 8
  v12 = add.i64 v7, v8
  v13 = icmp.ult v12, v3
  br v13, b3, b6
b3:
  jmp b4(v4)
b4(v14: i64):
  v15 = icmp.ult v14, v2
  br v15, b5, b11
b5:
  v16 = mul.i64 v14, v2
  v17 = ptradd v10, v16 * 8
  v18 = load.i64 v17 align 3
  v19 = ptradd v11, v16 * 8
  store v18, v19 align 3
  v20 = add.i64 v14, v5
  jmp b4(v20)
b6: cold
  jmp b7(v4)
b7(v21: i64): cold
  v22 = icmp.ult v21, v2
  br v22, b8, b11
b8: cold
  v23 = mul.i64 v21, v2
  v24 = add.i64 v23, v8
  v25 = icmp.ult v24, v3
  br v25, b9, b10
b9: cold
  v26 = ptradd v10, v23 * 8
  v27 = load.i64 v26 align 3
  v28 = ptradd v11, v23 * 8
  store v27, v28 align 3
  jmp b10
b10: cold
  v29 = add.i64 v21, v5
  jmp b7(v29)
b11:
  v30 = add.i64 v8, v5
  jmp b1(v30)
b12:
  ret
fn @drive_guarded
  sig (i64) -> i64
  slot s0 size 512 align 3
  slot s1 size 512 align 3
b0(v0: i64):
  v1 = slotaddr s0
  v2 = slotaddr s1
  v3 = iconst.i64 0
  v4 = iconst.i64 64
  jmp b1(v3)
b1(v5: i64):
  v6 = icmp.ult v5, v4
  br v6, b2, b3
b2:
  v7 = iconst.i64 11
  v8 = mul.i64 v5, v7
  v9 = iconst.i64 3
  v10 = add.i64 v8, v9
  v11 = ptradd v1, v5 * 8
  store v10, v11 align 3
  v12 = ptradd v2, v5 * 8
  store v3, v12 align 3
  v13 = iconst.i64 1
  v14 = add.i64 v5, v13
  jmp b1(v14)
b3:
  v15 = iconst.i64 8
  call @guarded_col_copy(v1, v2, v15, v0) : (ptr, ptr, i64, i64) -> void
  jmp b4(v3, v3)
b4(v16: i64, v17: i64):
  v18 = icmp.ult v16, v4
  br v18, b5, b6
b5:
  v19 = ptradd v2, v16 * 8
  v20 = load.i64 v19 align 3
  v21 = iconst.i64 1
  v22 = add.i64 v16, v21
  v23 = mul.i64 v20, v22
  v24 = add.i64 v17, v23
  jmp b4(v22, v24)
b6:
  ret v17
)";
    let (before, after) = opt_pkg(src);
    let txt = body_text(&after, "guarded_col_copy");
    assert(txt.as_str().contains("tiled"), "BCE-guarded column-major nest interchanged");
    let mut eb = leval::Eval::new(&before);
    let mut ea = leval::Eval::new(&after);
    // Test both fast path (`cap == 64 >= 8*8`) and cold fallback (`cap == 30 < 8*8`).
    let caps: [u64; 2] = [64, 30];
    for c in caps {
        let args: []u64 = [c];
        let rb = eb.run(before.find_symbol("drive_guarded"), args);
        let ra = ea.run(after.find_symbol("drive_guarded"), args);
        assert(
            rb.kind == leval::EV_OK && ra.kind == leval::EV_OK && rb.value == ra.value,
            "guarded interchange matches",
        );
    }
}

@test
fn emit_c_prefetch_locality_and_simd_nt() {
    let src = "import std::mem::volatile as vol;\nimport std::simd as simd;\nfn use_ops(p: *mut f32) f32 {\n  vol::prefetch_read(p, vol::Locality::T0);\n  vol::prefetch_read(p, vol::Locality::T1);\n  vol::prefetch_read(p, vol::Locality::T2);\n  vol::prefetch_read(p, vol::Locality::Nta);\n  vol::prefetch_write(p, vol::Locality::T0);\n  vol::prefetch_write(p, vol::Locality::T1);\n  vol::prefetch_write(p, vol::Locality::T2);\n  vol::prefetch_write(p, vol::Locality::Nta);\n  let v = unsafe simd::load_nt::<f32, 4>(p);\n  unsafe simd::store_nt::<f32, 4>(p, v);\n  vol::sfence();\n  return v.get(0);\n}\nfn main() i32 {\n  let mut a: [f32; 4] = [1.0, 2.0, 3.0, 4.0];\n  let x = use_ops(&mut a[0]);\n  return if x == 1.0 { 0 } else { 1 };\n}\n";
    let cb = h::diff_build(src, ["--emit-c"]);
    assert(cb.built, "prefetch + simd nt compiles to C");
    let code = cli::read_text(format("{}/build/debug/raw/main.c", cb.proj.dir()).as_str());
    assert(code.len() != 0, "emitted main.c is non-empty");
    assert(code.contains(", 0, 3);"), "emits __builtin_prefetch read T0");
    assert(code.contains(", 0, 2);"), "emits __builtin_prefetch read T1");
    assert(code.contains(", 0, 1);"), "emits __builtin_prefetch read T2");
    assert(code.contains(", 0, 0);"), "emits __builtin_prefetch read Nta");
    assert(code.contains(", 1, 3);"), "emits __builtin_prefetch write T0");
    assert(code.contains(", 1, 2);"), "emits __builtin_prefetch write T1");
    assert(code.contains(", 1, 1);"), "emits __builtin_prefetch write T2");
    assert(code.contains(", 1, 0);"), "emits __builtin_prefetch write Nta");
    assert(code.contains("__sc_ntv") && code.contains("memcpy("), "emits simd load_nt/store_nt memcpy");
}
