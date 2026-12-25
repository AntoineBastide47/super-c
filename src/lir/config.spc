// Shared target and budget configuration for the LIR optimizer (`lir::run`): populates `Package`'s
// target/ISA/ABI knobs and optimization budgets identically for Super-C builds (`emit::cemit`,
// `driver::emit`) and external LIR frontends (`api::lir::Program::optimize`).
import ast::ast as ast;
import build_system::manifest as bman;
import codegen::obj as cob;
import driver::sched as sch;
import ir::cpu_features as cf;
import lir::inline as il;
import lir::ir as lir_ir;
import lir::loops as lu;
import lir::opt as lopt;
import lir::run as lrun;
import target::native as nat;
import target::table as tgt;

/// Whether feature set `fs` of instruction set `arch` holds CPU feature `name`.
pub(package) const fn has_feature(arch: i32, fs: cf::CpuFeatureSet, name: str) bool {
    let k = cf::find(name, arch);
    return k >= 0 && cf::has(fs, k as usize);
}

/// What the processor features `fs` (closed) give `arch`'s native backend (`lir::ir::Cpu`).
pub(package) const fn cpu_facts_for(arch: i32, fs: cf::CpuFeatureSet) lir_ir::Cpu {
    let isa = tgt::isa(arch);
    let half = if has_feature(arch, fs, "fp16") {
        lir_ir::HALF_ARITH
    } else if isa.half_cvt || has_feature(arch, fs, "f16c") {
        lir_ir::HALF_CVT
    } else {
        lir_ir::HALF_NONE
    };
    let avx512 = has_feature(arch, fs, "avx512f") && has_feature(arch, fs, "avx512bw") && has_feature(
        arch,
        fs,
        "avx512dq",
    ) && has_feature(arch, fs, "avx512vl");
    let vnni = has_feature(arch, fs, "avx512vnni") && has_feature(arch, fs, "avx512vl");
    let dotprod = has_feature(arch, fs, "dotprod");
    let ssse3 = has_feature(arch, fs, "ssse3");
    return lir_ir::Cpu {
        own: false,
        vector: if avx512 {
            64u32
        } else if has_feature(arch, fs, "avx2") {
            32u32
        } else {
            isa.vector_bytes
        },
        vec_bits: isa.vector_bits | ast::pick(
            has_feature(arch, fs, "avx512cd") && has_feature(arch, fs, "avx512vl"),
            0x0Cu32,
            0u32,
        ),
        vec_perm3: if isa.vector_perm3 == 0 && has_feature(arch, fs, "ssse3") {
            9
        } else {
            isa.vector_perm3
        },
        vec_mulw: isa.vector_mulw | ast::pick(has_feature(arch, fs, "sse4.1"), 0x400u16, 0u16),
        vec_dot: isa.vector_dot | ast::pick(dotprod || ssse3 || vnni, 0x101u16, 0u16),
        vround: isa.vector_round || has_feature(arch, fs, "sse4.1"),
        popcnt: isa.popcount || has_feature(arch, fs, "popcnt"),
        sse41: has_feature(arch, fs, "sse4.1"),
        vtbl: has_feature(arch, fs, "ssse3"),
        addsub: has_feature(arch, fs, "sse3"),
        lzcnt: has_feature(arch, fs, "lzcnt"),
        lse: has_feature(arch, fs, "lse"),
        rcpc: has_feature(arch, fs, "rcpc"),
        half: half,
        fma: isa.scalar_fma || has_feature(arch, fs, "fma"),
        cssc: has_feature(arch, fs, "cssc"),
        bmi1: has_feature(arch, fs, "bmi1"),
        bmi2: has_feature(arch, fs, "bmi2"),
        movbe: has_feature(arch, fs, "movbe"),
        relaxed: has_feature(arch, fs, "relaxed-simd"),
        vpred: has_feature(arch, fs, "sve") || avx512,
        vnni: vnni,
        dot_sum: dotprod || vnni,
    };
}

/// Populate `pkg`'s target, ISA, ABI, float-math, and code-generation knobs for `(os, arch)` with
/// closed CPU feature set `fs`, optimization level `opt`, and effective codegen flags `cg`.
pub(package) const fn configure_target(
    pkg: &mut lir_ir::Package,
    os: i32,
    arch: i32,
    fs: cf::CpuFeatureSet,
    opt: i32,
    cg: u64,
    pic: bool,
) {
    let isa = tgt::isa(arch);
    let cc = tgt::callconv_of(os, arch);
    pkg.pic = pic;
    pkg.no_plt = (cg & bman::CG_NO_PLT) != 0;
    pkg.omit_fp = (cg & bman::CG_OMIT_FRAME_POINTER) != 0 && (cg & bman::CG_SAMPLE_PROFILE) == 0;
    pkg.tail = (cg & bman::CG_SIBLING_CALLS) != 0;
    pkg.fmath |= ast::pick((cg & bman::CG_ASSOC_MATH) != 0, lir_ir::FM_ASSOC, 0u8) | ast::pick(
        (cg & bman::CG_RECIP_MATH) != 0,
        lir_ir::FM_RECIP,
        0u8,
    ) | ast::pick((cg & bman::CG_FINITE_MATH) != 0, lir_ir::FM_FINITE, 0u8) | ast::pick(
        (cg & bman::CG_NO_SIGNED_ZEROS) != 0,
        lir_ir::FM_NSZ,
        0u8,
    ) | ast::pick((cg & bman::CG_FP_CONTRACT) != 0, lir_ir::FM_CONTRACT, 0u8);
    pkg.cpu = cpu_facts_for(arch, fs);
    pkg.dit = (switch tgt::target_of(os, arch) {
        Some(r) => r.dit,
        None => tgt::DIT_NONE,
    });
    pkg.vec_max = pkg.vec_max.max(pkg.cpu.vector);
    pkg.mul_high = isa.mul_high;
    pkg.bswap = isa.bswap;
    pkg.bitrev = isa.bitrev;
    pkg.vucmp = isa.vector_ucmp;
    pkg.ccmp = isa.ccmp;
    pkg.postinc = isa.post_index;
    pkg.store_pairs = isa.store_pair;
    pkg.fill_inline = isa.fill_inline;
    pkg.wide_ivs = isa.wide_counters;
    pkg.arg_copy = if cc.arg_copy != 0 {
        cc.arg_copy
    } else {
        isa.arg_copy
    };
    pkg.hfa_regs = cc.hfa_regs;
    pkg.apairs = isa.access_pairs;
    pkg.ret_regs = isa.ret_regs;
    pkg.c_ret_regs = if cc.c_ret_regs != 0 {
        cc.c_ret_regs
    } else {
        pkg.ret_regs
    };
    pkg.sum_trees = isa.sum_trees;
    pkg.vec_reduce = isa.vector_reduce;
    pkg.vops = isa.vector_ops;
    pkg.vec_mulh = isa.vector_mulh;
    pkg.vec_accs = isa.vector_accs;
    pkg.vec_homes = isa.vector_homes;
    pkg.vec_homes_call = isa.vector_homes_calls;
    pkg.vec_temps = isa.vector_temps;
    pkg.vec_sat = isa.vector_sat;
    pkg.vec_absd = isa.vector_absd;
    pkg.vec_sumw = isa.vector_sumw;
    pkg.vec_ld3 = isa.vector_ld3;
    pkg.vfloat = isa.vector_float;
    pkg.vround_away = pkg.vfloat && isa.vector_round_away;
    pkg.pairs = isa.pairs;
    pkg.align_loops = opt > 0 && opt != bman::OPT_S && opt != bman::OPT_Z;
    pkg.fit_lines = pkg.align_loops && nat::obj_kind(os) != nat::OBJ_MACHO;
    pkg.sw_prefetch = (switch tgt::target_of(os, arch) {
        Some(t) => t.sw_prefetch,
        None => false,
    });
    pkg.mask_bits = isa.mask_bits;
    pkg.cmp_bits = isa.cmp_bits;
    pkg.lane_insert = isa.lane_insert;
    pkg.lane_mem = isa.lane_mem;
    pkg.vminnum = isa.vminnum;
    pkg.isa = isa.name;
    pkg.switch_tree = isa.switch_tree;
    pkg.switch_tables = isa.switch_tables;
    pkg.split = ast::pick((cg & bman::CG_FUNCTION_SECTIONS) != 0, cob::SPLIT_FUNCS, 0u8) | ast::pick(
        (cg & bman::CG_DATA_SECTIONS) != 0,
        cob::SPLIT_DATA,
        0u8,
    );
    pkg.protect = if (cg & bman::CG_PROTECT_ALL) != 0 {
        lir_ir::PROTECT_ALL
    } else if (cg & bman::CG_PROTECT_STRONG) != 0 {
        lir_ir::PROTECT_SLOTS
    } else if (cg & bman::CG_PROTECT) != 0 {
        lir_ir::PROTECT_LARGE
    } else {
        lir_ir::PROTECT_NONE
    };
}

/// The inline budget for `arch`, optimization level `opt`, and effective codegen flags `cg`.
pub(package) const fn inline_budget(arch: i32, opt: i32, cg: u64) il::Budget {
    if (cg & bman::CG_INLINE) == 0 {
        return il::NONE_INLINES;
    }
    if (cg & bman::CG_INLINE_FUNCTIONS) == 0 {
        return il::SHRINK;
    }
    if opt == bman::OPT_S || opt == bman::OPT_Z {
        return il::SIZE;
    }
    if tgt::isa(arch).tight_regs {
        return if opt == 3 {
            il::X64_FAST
        } else {
            il::X64_SPEED
        };
    }
    return if opt == 3 {
        il::FAST
    } else {
        il::SPEED
    };
}

/// The loop transform budgets for `(os, arch)`, optimization level `opt`, and codegen flags `cg`.
pub(package) const fn loop_budgets(os: i32, arch: i32, opt: i32, cg: u64) lu::Budgets {
    let tight = tgt::isa(arch).tight_regs;
    return lu::Budgets {
        peel: if (cg & bman::CG_UNROLL) == 0 {
            0u32
        } else if opt == 3 {
            300u32
        } else {
            150u32
        },
        partial: if (cg & bman::CG_UNROLL) == 0 {
            0u32
        } else if opt == 3 {
            64u32
        } else {
            32u32
        },
        version: if (cg & bman::CG_VERSION_LOOPS) != 0 {
            200u32
        } else {
            0u32
        },
        version_checks: if opt == 3 {
            if tight {
                4u32
            } else {
                u32::MAX
            }
        } else {
            1u32
        },
        unswitch: if (cg & bman::CG_UNSWITCH) != 0 {
            if tight {
                36u32
            } else {
                50u32
            }
        } else {
            0u32
        },
        rotate: if opt == bman::OPT_S || opt == bman::OPT_Z {
            0u32
        } else {
            8u32
        },
        vector: if (cg & bman::CG_VECTORIZE) == 0 {
            0u32
        } else if opt == bman::OPT_S {
            1u32
        } else if tgt::os(os).darwin {
            4u32
        } else if tgt::callconv_of(os, arch).vector_copies != 0 {
            tgt::callconv_of(os, arch).vector_copies
        } else {
            tgt::isa(arch).vector_copies
        },
        interleave: if opt == bman::OPT_S {
            1u32
        } else if tight {
            2u32
        } else {
            4u32
        },
        fin: 512,
    };
}

/// Mark defined functions in a whole-package executable build that are not externally visible
/// (`used`, named section, `ext`, `main`, `_start`, test hooks, or sealed assembly unit) as
/// `Sym.pkg_internal`.
pub(package) fn mark_pkg_internal(pk: &mut lir_ir::Package, sealed: &Vector<bool>) {
    for s in 0..pk.syms.len() {
        let y = pk.syms[s];
        if y.kind != lir_ir::SK_FUNC || y.def == lir_ir::NONE || y.used || y.sect != lir_ir::NONE || y.ext {
            continue;
        }
        if y.unit < sealed.len() as u32 && sealed[y.unit as usize] {
            continue;
        }
        let nm = pk.spell(y.name);
        if nm == "main" || nm == "_start" || nm.starts_with("__sc_test_") {
            continue;
        }
        pk.syms.index_mut(s).pkg_internal = true;
    }
}

/// Configure `pkg` for `(os, arch)` and run the full LIR optimization pipeline (`lir::run`,
/// internalization/pruning when `whole_program`, cold outlining, and function merging). At `opt <= 0`,
/// only target configuration and `O_ASSUME` stripping run.
pub(package) fn optimize_package(
    pkg: &mut lir_ir::Package,
    os: i32,
    arch: i32,
    fs: cf::CpuFeatureSet,
    opt: i32,
    cg: u64,
    pic: bool,
    whole_program: bool,
    jobs: u32,
) {
    configure_target(pkg, os, arch, fs, opt, cg, pic);
    if opt <= 0 {
        for k in 0..pkg.bodies.len() {
            let _ = lopt::strip_assumes(&mut pkg.bodies[k]);
        }
        return;
    }
    let sealed = Vector::<bool>::new();
    if whole_program {
        mark_pkg_internal(pkg, &sealed);
    }
    let nworkers = jobs.max(1);
    let mut r = lrun::Run::new(
        pkg,
        &sealed,
        lopt::Config { inline: inline_budget(arch, opt, cg), loops: loop_budgets(os, arch, opt, cg), jobs: nworkers },
    );
    if nworkers <= 1 {
        for k in 0..r.order.len() {
            r.job(r.order[k]);
        }
    } else {
        let mut g = sch::Jobs::from_edges(r.order.len(), &r.edges, replace(&mut r.order, Vector::<u32>::new()));
        g.level.reserve(g.n);
        for j in 0..g.n {
            g.cost.set(j, r.cost(j as u32));
            g.level.push(r.level[j]);
        }
        g.sort_cost = true;
        sch::run_jobs_workers(&mut g, nworkers, lrun::job_w, &mut r, null);
    }
    r.finish(pkg);
    let held_ref = Vector::<bool>::new();
    if whole_program {
        lopt::internalize_and_prune(pkg, &held_ref, false);
    }
    lopt::outline_cold_jobs(pkg, nworkers);
    lopt::outline_cold_args(pkg);
    if whole_program {
        lopt::merge_funcs_jobs(pkg, &held_ref, false, nworkers);
    }
}
