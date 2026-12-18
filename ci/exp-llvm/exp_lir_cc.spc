// Temporary Super-C LIR release compiler driver for LLVM IR vs Super-C LIR experiment.
import stdlib;
import std::platform::fs as fs;
import std::platform::cpu as pcpu;
import std::parallel::runtime as prt;
import driver::sched as sch;
import lir::ir as lir_ir;
import lir::parse as lparse;
import lir::verify as lverify;
import lir::opt as lopt;
import lir::inline as il;
import lir::loops as lu;
import lir::run as lrun;
import target::native as nat;
import target::table as tgt;
import ir::cpu_features as cf;
import codegen::place as cpl;
import codegen::reggraph as rgraph;
import codegen::obj as cob;
import link::link as lk;
import link::util as lku;
import build_system::build as bsys;
import build_system::manifest as bman;

struct PieceCtx {
    pub(package) pk: *const lir_ir::Package,
    pub(package) os: i32,
    pub(package) isa: i32,
    pub(package) pfs: *const Vector<Vector<u32>>,
    pub(package) pds: *const Vector<Vector<u32>>,
    pub(package) bytes: *mut Vector<Vector<u8>>,
    pub(package) whys: *mut Vector<String>,
    pub(package) oks: *mut Vector<bool>,
    pub(package) scs: *mut Vector<nat::ObjScratch>,
    pub(package) ipra_ptr: *mut u64,
    pub(package) ipra_len: usize,
    pub(package) use_ipra: bool,
    pub(package) mod_asm: *const String,
    pub(package) mod_asm_imp: *const String,
}

fn piece_job_w(ctx: *mut void, q: u32, wid: usize) {
    let c = unsafe &*(ctx as *const PieceCtx);
    let pk = unsafe &*c.pk;
    let fs_v = unsafe (&*c.pfs).at(q as usize);
    let ds_v = unsafe (&*c.pds).at(q as usize);
    let out = unsafe (&mut *c.bytes).index_mut(q as usize);
    let why = unsafe (&mut *c.whys).index_mut(q as usize);
    let sc = unsafe (&mut *c.scs).index_mut(wid);
    let atxt = if q == 0 && c.mod_asm != null {
        unsafe (*c.mod_asm).as_str()
    } else if q != 0 && c.mod_asm_imp != null {
        unsafe (*c.mod_asm_imp).as_str()
    } else {
        ""
    };
    let ok = if c.use_ipra {
        let my_scc = pk.ipra_scc[1 + q as usize];
        nat::object_with_scratch(pk, c.os, c.isa, fs_v[0..fs_v.len()], ds_v[0..ds_v.len()], atxt, out, why, sc, c.ipra_ptr, c.ipra_len, q, my_scc)
    } else {
        nat::object_with_scratch(pk, c.os, c.isa, fs_v[0..fs_v.len()], ds_v[0..ds_v.len()], atxt, out, why, sc, null, 0, lir_ir::NONE, 0)
    };
    unsafe (&mut *c.oks).set(q as usize, ok);
}

const fn has_feat(isa: i32, feats: cf::CpuFeatureSet, name: str) bool {
    let k = cf::find(name, isa);
    return k >= 0 && cf::has(feats, k as usize);
}

const fn host_cpu_facts(arch: i32, feats: cf::CpuFeatureSet) lir_ir::Cpu {
    let isa = tgt::isa(arch);
    let half = if has_feat(arch, feats, "fp16") {
        lir_ir::HALF_ARITH
    } else if isa.half_cvt || has_feat(arch, feats, "f16c") {
        lir_ir::HALF_CVT
    } else {
        lir_ir::HALF_NONE
    };
    return lir_ir::Cpu {
        own: false,
        vector: if has_feat(arch, feats, "avx512f") && has_feat(arch, feats, "avx512bw") && has_feat(arch, feats, "avx512dq") && has_feat(arch, feats, "avx512vl") {
            64u32
        } else if has_feat(arch, feats, "avx2") {
            32u32
        } else {
            isa.vector_bytes
        },
        vec_bits: isa.vector_bits | if has_feat(arch, feats, "avx512cd") && has_feat(arch, feats, "avx512vl") { 0x0Cu32 } else { 0u32 },
        vec_perm3: if isa.vector_perm3 == 0 && has_feat(arch, feats, "ssse3") { 9u8 } else { isa.vector_perm3 },
        vec_mulw: isa.vector_mulw | if has_feat(arch, feats, "sse4.1") { 0x400u16 } else { 0u16 },
        vec_dot: isa.vector_dot | if has_feat(arch, feats, "dotprod") { 0x101u16 } else { 0u16 },
        vround: isa.vector_round || has_feat(arch, feats, "sse4.1"),
        popcnt: isa.popcount || has_feat(arch, feats, "popcnt"),
        sse41: has_feat(arch, feats, "sse4.1"),
        vtbl: has_feat(arch, feats, "ssse3"),
        addsub: has_feat(arch, feats, "sse3"),
        lzcnt: has_feat(arch, feats, "lzcnt"),
        lse: has_feat(arch, feats, "lse"),
        rcpc: has_feat(arch, feats, "rcpc"),
        half: half,
        fma: isa.scalar_fma || has_feat(arch, feats, "fma"),
        cssc: has_feat(arch, feats, "cssc"),
        bmi1: has_feat(arch, feats, "bmi1"),
        bmi2: has_feat(arch, feats, "bmi2"),
        movbe: has_feat(arch, feats, "movbe"),
        relaxed: has_feat(arch, feats, "relaxed-simd"),
        vpred: has_feat(arch, feats, "sve") || has_feat(arch, feats, "avx512f") && has_feat(arch, feats, "avx512bw") && has_feat(arch, feats, "avx512vl"),
    };
}

fn mark_pkg_internal(pk: &mut lir_ir::Package) {
    for s in 0..pk.syms.len() {
        let y = pk.syms[s];
        if y.kind != lir_ir::SK_FUNC || y.def == lir_ir::NONE || y.used || y.sect != lir_ir::NONE || y.ext {
            continue;
        }
        let nm = pk.spell(y.name);
        if nm == "main" || nm == "_start" || nm.starts_with("__sc_ucrt_") {
            continue;
        }
        pk.syms.index_mut(s).pkg_internal = true;
    }
}

fn read_all(path: str) Option<String> {
    let mut f = switch fs::open(path, fs::OpenOptions { read: true }) {
        Ok(fh) => fh,
        Err(_) => {
            return None;
        },
    };
    let mut s = String::new();
    let mut chunk: [u8; 65536] = [0; 65536];
    loop {
        let n = switch f.read(&mut chunk[0..65536]) {
            Ok(k) => k,
            Err(_) => {
                let _ = f.close();
                return None;
            },
        };
        if n == 0 {
            break;
        }
        s.push_bytes(chunk[0..n]);
    }
    let _ = f.close();
    return Some(s);
}

fn main(args: Vector<str>) i32 {
    let mut in_path = String::new();
    let mut out_path = String::new();
    let mut tgt_name = String::new();
    let mut arch_name = String::new();
    let mut sysroot = String::new();
    let mut ldflags_path = String::new();
    let mut emit_objs_dir = String::new();
    let mut do_verify = false;
    let mut do_opt = true;
    let mut do_strip = true;
    let mut no_ipra = false;
    let mut c_abi = false;
    let mut trace_pieces = false;
    let mut only_piece: i32 = -1;
    let mut jobs: u32 = pcpu::count().unwrap_or(1) as u32;
    if jobs == 0 {
        jobs = 1;
    }

    for i in 1..args.len() {
        let a = args[i];
        if a == "--verify" {
            do_verify = true;
        } else if a == "--no-opt" {
            do_opt = false;
        } else if a == "--no-strip" {
            do_strip = false;
        } else if a == "--no-ipra" {
            no_ipra = true;
        } else if a == "--c-abi" {
            c_abi = true;
        } else if a == "--trace-pieces" {
            trace_pieces = true;
        } else if a.starts_with("--target=") {
            tgt_name = String::from_str(a.slice(9, a.len()));
        } else if a.starts_with("--arch=") {
            arch_name = String::from_str(a.slice(7, a.len()));
        } else if a.starts_with("--sysroot=") {
            sysroot = String::from_str(a.slice(10, a.len()));
        } else if a.starts_with("--ldflags=") {
            ldflags_path = String::from_str(a.slice(10, a.len()));
        } else if a.starts_with("--emit-objs=") {
            emit_objs_dir = String::from_str(a.slice(12, a.len()));
        } else if a.starts_with("--only-piece=") {
            let ps = a.slice(13, a.len());
            let mut n: i32 = 0;
            for k in 0..ps.len() {
                let c = ps.byte_at(k);
                if c >= b'0' && c <= b'9' {
                    n = n * 10 + (c - b'0') as i32;
                }
            }
            only_piece = n;
        } else if a.starts_with("--jobs=") {
            let js = a.slice(7, a.len());
            let mut n: u32 = 0;
            for k in 0..js.len() {
                let c = js.byte_at(k);
                if c >= b'0' && c <= b'9' {
                    n = n * 10 + (c - b'0') as u32;
                }
            }
            if n > 0 {
                jobs = n;
            }
        } else if in_path.len() == 0 {
            in_path = String::from_str(a);
        } else if out_path.len() == 0 {
            out_path = String::from_str(a);
        }
    }

    if in_path.len() == 0 || !do_verify && emit_objs_dir.len() == 0 && out_path.len() == 0 {
        eprintln("usage: lir-cc <input.lir> <output_bin> [--verify] [--no-opt] [--jobs=N]");
        return 1;
    }

    let text = switch read_all(&in_path) {
        Some(s) => s,
        None => {
            eprintln("lir-cc: cannot read '{}'", in_path.as_str());
            return 1;
        },
    };

    let mut err = String::new();
    let mut pkg = switch lparse::parse(&text, &mut err) {
        Some(p) => p,
        None => {
            eprintln("lir-cc: parse error: {}", err.as_str());
            return 1;
        },
    };

    if do_verify {
        let mut v = lverify::Verifier::new();
        let mut nbad: u32 = 0;
        let mut nchecked: u32 = 0;
        for i in 0..pkg.syms.len() {
            let y = pkg.syms[i];
            if y.kind != lir_ir::SK_FUNC || y.def == lir_ir::NONE {
                continue;
            }
            nchecked += 1;
            let nm = pkg.spell(y.name);
            let b = &pkg.bodies[y.def as usize];
            if !v.check(&pkg, nm, b) || !v.check_calls(&pkg, nm, b) {
                nbad += 1;
                if nbad <= 25 {
                    eprintln("verify fail [{}]: {}", nbad, v.err.as_str());
                }
            }
        }
        eprintln("verify: checked {} bodies, {} failures", nchecked, nbad);
        if nbad != 0 {
            return 1;
        }
        if out_path.len() == 0 {
            return 0;
        }
    }

    let os = if tgt_name.len() != 0 {
        tgt::axis_index(tgt_name.as_str(), false)
    } else {
        tgt::host_os()
    };
    let isa = if arch_name.len() != 0 {
        tgt::axis_index(arch_name.as_str(), true)
    } else if tgt_name.as_str() == "wasm" {
        tgt::axis_index("wasm32", true)
    } else {
        tgt::host_isa()
    };
    if os < 0 || isa < 0 {
        eprintln("lir-cc: invalid target/arch '{}'/'{}'", tgt_name.as_str(), arch_name.as_str());
        return 1;
    }
    let feats = cf::close(tgt::baseline(os, isa));

    pkg.cpu = host_cpu_facts(isa, feats);
    pkg.debug = false;
    pkg.pic = false;
    pkg.omit_fp = do_opt;
    pkg.tail = do_opt;
    pkg.dit = switch tgt::target_of(os, isa) {
        Some(r) => r.dit,
        None => tgt::DIT_NONE,
    };
    let ti = tgt::isa(isa);
    let cc = tgt::callconv_of(os, isa);
    pkg.vec_regs = ti.vector_bytes;
    pkg.vec_max = pkg.cpu.vector;
    pkg.mul_high = ti.mul_high;
    pkg.bswap = ti.bswap;
    pkg.bitrev = ti.bitrev;
    pkg.vucmp = ti.vector_ucmp;
    pkg.ccmp = ti.ccmp;
    pkg.postinc = ti.post_index;
    pkg.store_pairs = ti.store_pair;
    pkg.fill_inline = ti.fill_inline;
    pkg.wide_ivs = ti.wide_counters;
    pkg.arg_copy = if cc.arg_copy != 0 {
        cc.arg_copy
    } else {
        ti.arg_copy
    };
    pkg.hfa_regs = cc.hfa_regs;
    pkg.apairs = ti.access_pairs;
    pkg.ret_regs = ti.ret_regs;
    pkg.c_ret_regs = if cc.c_ret_regs != 0 {
        cc.c_ret_regs
    } else {
        pkg.ret_regs
    };
    pkg.sum_trees = ti.sum_trees;
    pkg.vec_reduce = ti.vector_reduce;
    pkg.vops = ti.vector_ops;
    pkg.vec_mulh = ti.vector_mulh;
    pkg.vec_accs = ti.vector_accs;
    pkg.vec_homes = ti.vector_homes;
    pkg.vec_homes_call = ti.vector_homes_calls;
    pkg.vec_temps = ti.vector_temps;
    pkg.vec_sat = ti.vector_sat;
    pkg.vec_absd = ti.vector_absd;
    pkg.vec_sumw = ti.vector_sumw;
    pkg.vec_ld3 = ti.vector_ld3;
    pkg.vfloat = ti.vector_float;
    pkg.vround_away = pkg.vfloat && ti.vector_round_away;
    pkg.pairs = ti.pairs;
    pkg.align_loops = do_opt;
    pkg.fit_lines = do_opt && nat::obj_kind(os) != nat::OBJ_MACHO;
    pkg.sw_prefetch = switch tgt::target_of(os, isa) {
        Some(r) => r.sw_prefetch,
        None => false,
    };
    pkg.mask_bits = ti.mask_bits;
    pkg.cmp_bits = ti.cmp_bits;
    pkg.lane_insert = ti.lane_insert;
    pkg.lane_mem = ti.lane_mem;
    pkg.vminnum = ti.vminnum;
    pkg.isa = ti.name;
    pkg.switch_tree = ti.switch_tree;
    pkg.switch_tables = ti.switch_tables;
    pkg.split = if do_opt {
        cob::SPLIT_FUNCS | cob::SPLIT_DATA
    } else {
        0u8
    };

    if c_abi {
        for s in 0..pkg.syms.len() {
            if pkg.syms[s].kind == lir_ir::SK_FUNC && pkg.syms[s].def != lir_ir::NONE {
                pkg.syms.index_mut(s).used = true;
            }
        }
    }
    mark_pkg_internal(&mut pkg);
    for s in 0..pkg.syms.len() {
        if pkg.syms[s].def != lir_ir::NONE {
            pkg.syms.index_mut(s).unit = 0;
        }
    }

    if do_opt {
        let sealed = Vector::<bool>::new();
        let tight = ti.tight_regs;
        let loops = lu::Budgets {
            peel: 300,
            partial: 64,
            version: 200,
            version_checks: if tight {
                4u32
            } else {
                u32::MAX
            },
            unswitch: if tight {
                36u32
            } else {
                50u32
            },
            rotate: 8,
            vector: if tgt::os(os).darwin {
                4u32
            } else if cc.vector_copies != 0 {
                cc.vector_copies
            } else {
                ti.vector_copies
            },
            interleave: if tight {
                2u32
            } else {
                4u32
            },
            fin: 512,
        };
        let inl = if tight {
            il::X64_FAST
        } else {
            il::FAST
        };
        let cfg = lopt::Config { inline: inl, loops: loops, jobs: jobs };
        let mut r = lrun::Run::new(&mut pkg, &sealed, cfg);
        let mut g = sch::Jobs::from_edges(r.order.len(), &r.edges, replace(&mut r.order, Vector::<u32>::new()));
        g.level.reserve(g.n);
        for j in 0..g.n {
            g.cost.set(j, r.cost(j as u32));
            g.level.push(r.level[j]);
        }
        g.sort_cost = true;
        sch::run_jobs_workers(&mut g, jobs, lrun::job_w, &mut r, null);
        r.finish(&mut pkg);

        let held_ref = Vector::<bool>::new();
        lopt::internalize_and_prune(&mut pkg, &held_ref, false);
        lopt::outline_cold_jobs(&mut pkg, jobs);
        lopt::outline_cold_args(&mut pkg);
        lopt::merge_funcs_jobs(&mut pkg, &held_ref, false, jobs);
    }

    let mut why = String::new();
    if !nat::prepare(&mut pkg, os, isa, &mut why) {
        eprintln("lir-cc: native prepare failed: {}", why.as_str());
        prt::shutdown();
        return 1;
    }

    // Partition live defined functions into ~30,000-instruction pieces (and <= 2000 funcs so COFF
    // stays far below its 32,767 signed-i16 section limit), then shard live data globals across
    // pieces (capped at 4000 globals/piece).
    let ns = pkg.syms.len();
    let mut owner = Vector::<u32>::with_capacity(ns);
    owner.resize_default(ns);
    for s in 0..ns {
        owner.set(s, lir_ir::NONE);
    }
    let mut pfs = Vector::<Vector<u32>>::new();
    let mut pds = Vector::<Vector<u32>>::new();
    let mut cur_f = Vector::<u32>::new();
    let mut cur_insts: u64 = 0;

    for s in 0..ns {
        let y = pkg.syms[s];
        if y.def == lir_ir::NONE || y.kind != lir_ir::SK_FUNC {
            continue;
        }
        if do_opt && y.unit == lir_ir::NONE {
            continue;
        }
        let ni = pkg.bodies[y.def as usize].insts.len() as u64;
        if cur_f.len() != 0 && (cur_insts + ni > 30000 || cur_f.len() >= 2000) {
            pfs.push(replace(&mut cur_f, Vector::<u32>::new()));
            pds.push(Vector::<u32>::new());
            cur_insts = 0;
        }
        owner.set(s, pfs.len() as u32);
        cur_f.push(s as u32);
        cur_insts += ni;
    }
    if cur_f.len() != 0 || pfs.len() == 0 {
        pfs.push(cur_f);
        pds.push(Vector::<u32>::new());
    }
    let mut rr_d: usize = 0;
    for s in 0..ns {
        let y = pkg.syms[s];
        if y.def == lir_ir::NONE || y.kind == lir_ir::SK_FUNC {
            continue;
        }
        let mut q = rr_d % pds.len();
        rr_d += 1;
        if pds.at(q).len() >= 4000 {
            let mut found = false;
            for k in 0..pds.len() {
                if pds.at(k).len() < 4000 {
                    q = k;
                    found = true;
                    break;
                }
            }
            if !found {
                q = pds.len();
                pfs.push(Vector::<u32>::new());
                pds.push(Vector::<u32>::new());
            }
        }
        owner.set(s, q as u32);
        pds.index_mut(q).push(s as u32);
    }
    // Promote any SL_LOCAL symbol referenced from another piece to SL_GLOBAL so cross-piece linking resolves it.
    for q in 0..pfs.len() {
        let fs_v = pfs.at(q);
        for i in 0..fs_v.len() {
            let d = pkg.syms[fs_v[i] as usize].def;
            let b = &pkg.bodies[d as usize];
            for j in 0..b.syms.len() {
                let cs = b.syms[j] as usize;
                if owner[cs] != lir_ir::NONE && owner[cs] != q as u32 && pkg.syms[cs].linkage == lir_ir::SL_LOCAL {
                    pkg.syms.index_mut(cs).linkage = lir_ir::SL_GLOBAL;
                }
            }
        }
        let ds_v = pds.at(q);
        for i in 0..ds_v.len() {
            let d = pkg.syms[ds_v[i] as usize].def;
            let dd = pkg.data[d as usize];
            for r in dd.relocs..dd.relocs + dd.nrelocs {
                let cs = pkg.relocs[r as usize].sym as usize;
                if owner[cs] != lir_ir::NONE && owner[cs] != q as u32 && pkg.syms[cs].linkage == lir_ir::SL_LOCAL {
                    pkg.syms.index_mut(cs).linkage = lir_ir::SL_GLOBAL;
                }
            }
        }
    }

    let np = pfs.len();
    if only_piece >= 0 && (only_piece as usize) < np {
        let q = only_piece as usize;
        let fs_v = pfs.at(q);
        let empty_ds = Vector::<u32>::new();
        let mut sc = nat::ObjScratch::new();
        eprintln("ONLY_PIECE {} has {} funcs", q, fs_v.len());
        for i in 0..fs_v.len() {
            let s = fs_v[i];
            let nm = pkg.spell(pkg.syms[s as usize].name);
            let mut one = Vector::<u32>::new();
            one.push(s);
            let mut ob = Vector::<u8>::new();
            let mut wy = String::new();
            eprintln("TRACE_FN {} @{}", i, nm);
            let _ = nat::object_with_scratch(&pkg, os, isa, one[0..1], empty_ds[0..0], "", &mut ob, &mut wy, &mut sc, null, 0, lir_ir::NONE, 0);
        }
        eprintln("ONLY_PIECE {} DONE", q);
        prt::shutdown();
        return 0;
    }
    let mut bytes = Vector::<Vector<u8>>::with_capacity(np);
    let mut whys = Vector::<String>::with_capacity(np);
    let mut oks = Vector::<bool>::with_capacity(np);
    for _ in 0..np {
        bytes.push(Vector::<u8>::new());
        whys.push(String::new());
        oks.push(false);
    }

    let use_ipra = do_opt && !no_ipra && nat::supports_ipra(os, isa) && np != 0;
    let mut g2 = if use_ipra {
        pkg.ipra_owner.truncate(0);
        pkg.ipra_owner.reserve(ns);
        pkg.ipra_clob.truncate(0);
        pkg.ipra_clob.reserve(ns);
        for s in 0..ns {
            pkg.ipra_owner.push(owner[s]);
            pkg.ipra_clob.push(~0u64);
        }
        // Piece-level SCC condensation over direct O_CALL edges (mirrors src/driver/emit.spc).
        let mut padj_at = Vector::<u32>::with_capacity(np + 1);
        let mut padj = Vector::<u32>::new();
        let mut pseen = Set::<u64>::new();
        for q in 0..np {
            padj_at.push(padj.len() as u32);
            let fs = pfs.at(q);
            for i in 0..fs.len() {
                let d = pkg.syms[fs[i] as usize].def;
                if d == lir_ir::NONE {
                    continue;
                }
                let b = &pkg.bodies[d as usize];
                for j in 0..b.insts.len() {
                    let it = b.insts[j];
                    if it.op != lir_ir::O_CALL {
                        continue;
                    }
                    let ow = pkg.ipra_owner[b.syms[it.a as usize] as usize];
                    if ow == lir_ir::NONE || ow == q as u32 {
                        continue;
                    }
                    let e = q as u64 << 32 | ow as u64;
                    if !pseen.contains(&e) {
                        pseen.insert(e);
                        padj.push(ow);
                    }
                }
            }
        }
        padj_at.push(padj.len() as u32);
        let mut tidx = Vector::<u32>::with_capacity(np);
        tidx.resize_default(np);
        let mut tlow = Vector::<u32>::with_capacity(np);
        tlow.resize_default(np);
        let mut on_stk = Vector::<bool>::with_capacity(np);
        on_stk.resize_default(np);
        let mut sub_scc = Vector::<u32>::with_capacity(np);
        sub_scc.resize_default(np);
        let mut tar_stk = Vector::<u32>::new();
        let mut dfs_n = Vector::<u32>::new();
        let mut dfs_e = Vector::<u32>::new();
        let mut timer: u32 = 0;
        let mut sid_next: u32 = 0;
        for root in 0..np {
            if tidx[root] != 0 {
                continue;
            }
            timer += 1;
            tidx.set(root, timer);
            tlow.set(root, timer);
            on_stk.set(root, true);
            tar_stk.push(root as u32);
            dfs_n.push(root as u32);
            dfs_e.push(padj_at[root]);
            for _ in 0..2 * np + padj.len() + 1 {
                let sl = dfs_n.len();
                if sl == 0 {
                    break;
                }
                let u = dfs_n[sl - 1] as usize;
                let ei = dfs_e[sl - 1];
                if ei < padj_at[u + 1] {
                    dfs_e.set(sl - 1, ei + 1);
                    let v = padj[ei as usize] as usize;
                    if tidx[v] == 0 {
                        timer += 1;
                        tidx.set(v, timer);
                        tlow.set(v, timer);
                        on_stk.set(v, true);
                        tar_stk.push(v as u32);
                        dfs_n.push(v as u32);
                        dfs_e.push(padj_at[v]);
                    } else if on_stk[v] && tidx[v] < tlow[u] {
                        tlow.set(u, tidx[v]);
                    }
                } else {
                    let _ = dfs_n.pop();
                    let _ = dfs_e.pop();
                    if dfs_n.len() != 0 {
                        let par = dfs_n[dfs_n.len() - 1] as usize;
                        if tlow[u] < tlow[par] {
                            tlow.set(par, tlow[u]);
                        }
                    }
                    if tlow[u] == tidx[u] {
                        let sid = sid_next;
                        if sid_next < 0xFFFD {
                            sid_next += 1;
                        }
                        for _ in 0..np + 1 {
                            let w = tar_stk.pop().unwrap() as usize;
                            on_stk.set(w, false);
                            sub_scc.set(w, sid);
                            if w == u {
                                break;
                            }
                        }
                    }
                }
            }
        }
        pkg.ipra_scc.truncate(0);
        pkg.ipra_scc.reserve(1 + np + 1);
        pkg.ipra_scc.push(0xFFFFu32);
        for q in 0..np {
            pkg.ipra_scc.push(sub_scc[q] + 1);
        }
        pkg.ipra_scc.push(1u32);
        let mut sk = Vector::<u128>::with_capacity(np);
        for q in 0..np {
            let sc = pkg.ipra_scc[1 + q] as u128;
            let sz = (0xFFFFFFFFu64 - pfs.at(q).len() as u64) as u128;
            sk.push(sc << 64 | sz << 32 | q as u64);
        }
        sk.sort();
        let mut order = Vector::<u32>::with_capacity(np);
        for i in 0..np {
            order.push((sk[i] & 0xFFFFFFFF) as u32);
        }
        let mut edges = Vector::<u64>::new();
        let mut seen_e = Set::<u64>::new();
        for q in 0..np {
            let qscc = pkg.ipra_scc[1 + q];
            let fs = pfs.at(q);
            for i in 0..fs.len() {
                let d = pkg.syms[fs[i] as usize].def;
                if d == lir_ir::NONE {
                    continue;
                }
                let b = &pkg.bodies[d as usize];
                for j in 0..b.syms.len() {
                    let cs = b.syms[j] as usize;
                    let ow = pkg.ipra_owner[cs];
                    if ow == lir_ir::NONE || ow == q as u32 {
                        continue;
                    }
                    let oscc = pkg.ipra_scc[1 + ow as usize];
                    if oscc < qscc {
                        let e = ow as u64 << 32 | q as u64;
                        if !seen_e.contains(&e) {
                            seen_e.insert(e);
                            edges.push(e);
                        }
                    }
                }
            }
        }
        let mut std_piece = Vector::<bool>::with_capacity(np);
        for _ in 0..np {
            std_piece.push(false);
        }
        let (gp_pool, fp_pool, min_free_gp) = nat::ipra_avoid_pool(os, isa);
        rgraph::compute(&mut pkg, gp_pool, fp_pool, min_free_gp, &std_piece, jobs);
        sch::Jobs::from_edges(np, &edges, order)
    } else {
        sch::Jobs::independent(np)
    };
    for q in 0..np {
        g2.cost.set(q, pfs.at(q).len() as u64 + 1);
    }
    let ipra_ptr: *mut u64 = if use_ipra {
        pkg.ipra_clob.as_mut_ptr()
    } else {
        null
    };
    let ipra_len = if use_ipra {
        pkg.ipra_clob.len()
    } else {
        0
    };
    let mut scs = Vector::<nat::ObjScratch>::with_capacity(jobs as usize);
    for _ in 0..jobs as usize {
        scs.push(nat::ObjScratch::new());
    }
    let asm_path = format("{}.asm", in_path.as_str());
    let mod_asm = switch read_all(asm_path.as_str()) {
        Some(s) => s,
        None => String::new(),
    };
    let mut mod_asm_imp = String::new();
    for line in mod_asm.as_str().lines() {
        let t = line.trim();
        if t.starts_with(".functype ") || t.starts_with(".import_module ") || t.starts_with(".import_name ") {
            mod_asm_imp.push_str(t);
            mod_asm_imp.push_byte(b'\n');
        }
    }
    let mut pctx = PieceCtx {
        pk: &pkg,
        os: os,
        isa: isa,
        pfs: &pfs,
        pds: &pds,
        bytes: &mut bytes,
        whys: &mut whys,
        oks: &mut oks,
        scs: &mut scs,
        ipra_ptr: ipra_ptr,
        ipra_len: ipra_len,
        use_ipra: use_ipra,
        mod_asm: &mod_asm,
        mod_asm_imp: &mod_asm_imp,
    };
    if trace_pieces {
        let mut sc = nat::ObjScratch::new();
        for q in 0..np {
            let fs_v = pfs.at(q);
            let ds_v = pds.at(q);
            let out = bytes.index_mut(q);
            let why = whys.index_mut(q);
            eprintln("TRACE_PIECE {} ({} funcs)", q, fs_v.len());
            let ok = if use_ipra {
                let my_scc = pkg.ipra_scc[1 + q];
                nat::object_with_scratch(&pkg, os, isa, fs_v[0..fs_v.len()], ds_v[0..ds_v.len()], "", out, why, &mut sc, ipra_ptr, ipra_len, q as u32, my_scc)
            } else {
                nat::object_with_scratch(&pkg, os, isa, fs_v[0..fs_v.len()], ds_v[0..ds_v.len()], "", out, why, &mut sc, null, 0, lir_ir::NONE, 0)
            };
            oks.set(q, ok);
        }
    } else {
        sch::run_jobs_workers(&mut g2, jobs, piece_job_w, &mut pctx, null);
    }

    for q in 0..np {
        if !oks[q] {
            eprintln("lir-cc: piece {} failed: {}", q, whys.at(q).as_str());
            prt::shutdown();
            return 1;
        }
    }

    if emit_objs_dir.len() != 0 {
        for q in 0..np {
            let p = format("{}/__p{}.o", emit_objs_dir.as_str(), q);
            let bs = bytes.at(q);
            let mut fh = switch fs::open(p.as_str(), fs::OpenOptions { write: true, create: true, truncate: true, mode: 0o644 }) {
                Ok(f) => f,
                Err(_) => {
                    eprintln("lir-cc: cannot open {}", p.as_str());
                    prt::shutdown();
                    return 1;
                },
            };
            let _ = fh.write_all(bs[0..bs.len()]);
            let _ = fh.close();
        }
        prt::shutdown();
        return 0;
    }

    let mut mem = lku::Mem::new();
    let mut objs = Vector::<String>::with_capacity(np);
    for q in 0..np {
        let name = format("__p{}.o", q);
        let bs = replace(bytes.index_mut(q), Vector::<u8>::new());
        mem.objs.insert(name.clone(), bs);
        objs.push(name);
    }

    let mut largs = Vector::<String>::new();
    let cg = bman::cg_effective(
        if do_opt {
            3
        } else {
            0
        },
        0,
        0,
    );
    bsys::link_head(&mut largs, out_path.as_str(), &objs, sysroot.as_str(), os, cg);
    if ldflags_path.len() != 0 {
        switch read_all(ldflags_path.as_str()) {
            Some(lf) => {
                for line in lf.as_str().lines() {
                    if line.len() != 0 && line != "-nostdlib" {
                        largs.push(String::from_str(line));
                    }
                }
            },
            None => {},
        }
    }

    let mut lwhy = String::new();
    let lr = lk::link_args(os, isa, &largs, do_strip, jobs, &mut mem, &mut lwhy);
    prt::shutdown();
    if lr != lk::LINKED {
        eprintln("lir-cc: link failed: {}", lwhy.as_str());
        return 1;
    }
    return 0;
}
