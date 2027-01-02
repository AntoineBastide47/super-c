// Top-level compiler pipeline entrypoints (`run_package`, `check_package`, `prelude_stage`,
// `analyze_package_hotspot`, `inspect_package`), parallel file publication, and source-hash stamping.
import driver::emit::core as *;
import driver::emit::native as *;
import driver::emit::prove as *;
import driver::emit::borrowck_lint as *;
import driver::emit::cemit_workers as *;
import driver::emit::cemit_asm as *;
import driver::emit::cemit_pkg as *;
import link::util as lku;
import stdio;
import stdlib;
import std::platform::clock;
import std::platform::fs;
import std::platform::batch_fs as bfs;
import graph::items as gitems;
import driver::stats as bst;
import driver::audit as audit;
import driver::hotspot as hotspot;
import driver::inspect as inspect;
import lexer::token as tok;
import ast::ast as *;
import ast::facts as facts;
import module::loader as loader;
import target::table as tgt;
import typechecker::typechecker as tc;
import typechecker::gen_struct as gs;
import std::parallel::runtime as prt;
import std::parallel::sync as psync;
import ir::core as irc;
import ir::chash as irch;
import ir::lower as irl;
import lir::ct as lct;
import ir::capture as cap;
import ir::interp as iri;
import prove::prove as prv;
import emit::cemit as cbe;
import lir::lower as lw;
import lir::chash as ch;
import utils::opt_report as optr;
import utils::layout_report as layrep;
import utils::wasm_dts as wdts;
import target::native as nat;
import build_system::manifest as bman;
import build_system::objcache as ocache;
import emit::probe as prb;
import emit::simd_plan as sp;
import utils::errors as diag;
import driver::tuc as tuc;
import driver::prelude_image as pimg;
import driver::ws_image as wsim;
import driver::util as *;
import driver::extc as *;
import driver::test as *;
import utils::diag_codes as dc;
import build_system::ext as ext;

const PACK_UNIT: usize = SHARD_TARGET / 4;

const PCH_UNITS: usize = 4;

fn pack_plan(
    p: &loader::Package,
    co: &CemitOut,
    lm: &Vector<ModuleId>,
    iq: &Vector<ModuleId>,
    tsz: &Vector<u64>,
    isz: &Vector<u64>,
    unity: bool,
    alone: bool,
    prev: u32,
    tu_pk: &mut Vector<u32>,
    in_pk: &mut Vector<u32>,
    reg_pk: &mut u32,
) u32 {
    let n = p.modules.len();
    tu_pk.resize_default(n);
    in_pk.resize_default(n);
    if !unity && alone {
        return 0;
    }
    let small_reg = co.registry_c.len() != 0 && !co.reg_x && pack_small(unity, 1, co.registry_c.len() as u64);
    let mut bytes: u64 = pick(small_reg, co.registry_c.len() as u64, 0);
    let mut units: usize = small_reg as usize;
    for k in 0..lm.len() {
        let t = lm[k] as usize;
        let s9 = pack_small(unity, co.tu_heads.at(t).len(), tsz[t]) && !co.tu_x[t];
        bytes += pick(s9, tsz[t], 0);
        units += s9 as usize;
    }
    for k in 0..iq.len() {
        let q = iq[k] as usize;
        let s9 = pack_small(unity, co.inst_heads.at(q).len(), isz[q]) && !co.inst_x[q];
        bytes += pick(s9, isz[q], 0);
        units += s9 as usize;
    }
    if units < 2 {
        return 0;
    }
    let np = if unity {
        1u32
    } else {
        shard_policy(bytes as usize, prev)
    };
    for k in 0..lm.len() {
        let t = lm[k] as usize;
        if pack_small(unity, co.tu_heads.at(t).len(), tsz[t]) && !co.tu_x[t] {
            tu_pk.set(t, (fnv(&p.modules[t].path) % np as u64) as u32 + 1);
        }
    }
    for k in 0..iq.len() {
        let q = iq[k] as usize;
        if pack_small(unity, co.inst_heads.at(q).len(), isz[q]) && !co.inst_x[q] {
            in_pk.set(q, (fnv(format("{}__inst", p.modules[q].path.as_str()).as_str()) % np as u64) as u32 + 1);
        }
    }
    if small_reg {
        *reg_pk = (fnv("__sc_registry") % np as u64) as u32 + 1;
    }
    return np;
}

const fn pack_small(unity: bool, nsh: usize, bytes: u64) bool {
    return unity || nsh == 1 && bytes < PACK_UNIT as u64;
}

fn pack_join(packs: &mut Vector<String>, members: &mut Vector<String>, root: str, path: &String, pk: u32) {
    if pk != 0 {
        packs.index_mut(pk as usize - 1).format_into(
            "#include \"{}\"\n",
            path.as_str().slice(root.len() + 1, path.len()),
        );
        members.push(path.clone());
    }
}

fn packs_read(root: str) u32 {
    let textv = loader::read_file(build_out_path(root, "__sc_shards", "").as_str());
    if textv.is_none() {
        return 0;
    }
    let text = textv.unwrap();
    for line in text.as_str().lines() {
        if line.starts_with("packs\t") {
            return line.slice(6, line.len()).parse_u64_radix(10).unwrap_or(0) as u32;
        }
    }
    return 0;
}

fn shard_meta_text(p: &loader::Package, co: &CemitOut) String {
    let mut out = String::from_str("super-c-shards\t1\n");
    for m in 0..p.modules.len() {
        let tus = if co.tu_heads.at(m).len() > 1 {
            co.tu_heads.at(m).len()
        } else {
            1usize
        };
        let insts = if co.inst_heads.at(m).len() > 1 {
            co.inst_heads.at(m).len()
        } else {
            1usize
        };
        if tus == 1 && insts == 1 {
            continue;
        }
        out.push_str(&p.modules[m].path);
        out.push_byte(b'\t');
        out.push_u64(tus as u64);
        out.push_byte(b'\t');
        out.push_u64(insts as u64);
        out.push_byte(b'\n');
    }
    return out;
}

fn out_hash(text: str) u64 {
    return skey_mix(FNV_BASIS, str_id(text));
}

fn shard_text(co: &CemitOut, t: usize, x: u8, inst: bool, tail: str, sg: &ShardGroups, body: &mut String) bool {
    let head = if inst {
        co.inst_heads.at(t).at(x as usize).as_str()
    } else {
        co.tu_heads.at(t).at(x as usize).as_str()
    };
    let inc = if inst {
        co.inst_incs.at(t).as_str()
    } else {
        co.tu_incs.at(t).as_str()
    };
    let buf = if inst {
        co.inst_c.as_str()
    } else {
        co.tus.at(t).as_str()
    };
    let lo = sg.off[x as usize] as usize;
    let hi = sg.off[x as usize + 1] as usize;
    if x != 0 && head.len() + tail.len() == 0 && lo == hi {
        return false;
    }
    let mut n = inc.len() + head.len() + tail.len();
    for k in lo..hi {
        let i = sg.ord[k] as usize;
        n += (co.ck_end[i] - co.ck_off[i]) as usize;
    }
    body.clear();
    body.reserve(n);
    body.push_str(inc);
    body.push_str(head);
    for k in lo..hi {
        let i = sg.ord[k] as usize;
        body.push_str(buf.slice(co.ck_off[i] as usize, co.ck_end[i] as usize));
    }
    body.push_str(tail);
    return true;
}

// CSR grouping of C translation-unit items into balanced compilation shards (`off` slices `ord`).
struct ShardGroups {
    pub(package) off: Vector<u32>,
    pub(package) ord: Vector<u32>,
}

extend ShardGroups {
    pub(module) fn new() ShardGroups {
        return ShardGroups { off: Vector::<u32>::new(), ord: Vector::<u32>::new() };
    }

    pub(module) fn fill(self: &mut Self, ck_shard: &Vector<u8>, cks: &Vector<u32>, nsh: usize) {
        self.off.clear();
        self.off.resize_default(nsh + 2);
        for k in 0..cks.len() {
            let x = ck_shard[cks[k] as usize] as usize + 2;
            self.off.set(x, self.off[x] + 1);
        }
        for x in 2..nsh + 1 {
            self.off.set(x, self.off[x] + self.off[x - 1]);
        }
        self.ord.clear();
        self.ord.resize_default(cks.len());
        for k in 0..cks.len() {
            let x = ck_shard[cks[k] as usize] as usize + 1;
            self.ord.set(self.off[x] as usize, cks[k]);
            self.off.set(x, self.off[x] + 1);
        }
    }
}

fn man_line(man: &mut String, kind: str, root: str, path: str, h: u64, own: u32, shard: u32, text: str, extra: str) {
    man.push_str(kind);
    man.push_str("\t");
    man.push_str(path.slice(root.len() + 1, path.len()));
    man.push_str("\t");
    man.push_hex(h, false);
    man.push_str("\t");
    if own == 0xFFFF {
        man.push_str("-");
    } else {
        man.push_u64(own);
    }
    man.push_str("\t");
    man.push_u64(shard);
    man.push_str("\t");
    let n = text.len();
    let mut i: usize = 0;
    let mut first = true;
    while i + 10 < n {
        if (i == 0 || text.byte_at(i - 1) == 10) && text.slice(i, i + 10) == "#include \"" {
            let mut a = i + 10;
            while a + 3 <= n && text.slice(a, a + 3) == "../" {
                a += 3;
            }
            let mut e = a;
            while e < n && text.byte_at(e) != b'"' && text.byte_at(e) != 10 {
                e += 1;
            }
            if e > a && text.byte_at(a) != b'/' {
                if !first {
                    man.push_str(" ");
                }
                first = false;
                man.push_str(text.slice(a, e));
            }
            i = e;
        } else {
            i += 1;
        }
    }
    if extra.len() != 0 {
        man.push_str("\t");
        man.push_str(extra);
    }
    man.push_str("\n");
}

const LIBM_AS_WRITTEN: str<'static> = " -fno-builtin-sin -fno-builtin-cos -fno-builtin-tan -fno-builtin-asin -fno-builtin-acos -fno-builtin-atan -fno-builtin-atan2 -fno-builtin-sinh -fno-builtin-cosh -fno-builtin-tanh -fno-builtin-asinh -fno-builtin-acosh -fno-builtin-atanh -fno-builtin-exp -fno-builtin-exp2 -fno-builtin-expm1 -fno-builtin-log -fno-builtin-log2 -fno-builtin-log10 -fno-builtin-log1p -fno-builtin-pow -fno-builtin-cbrt -fno-builtin-hypot -fno-builtin-sinf -fno-builtin-cosf -fno-builtin-tanf -fno-builtin-asinf -fno-builtin-acosf -fno-builtin-atanf -fno-builtin-atan2f -fno-builtin-sinhf -fno-builtin-coshf -fno-builtin-tanhf -fno-builtin-asinhf -fno-builtin-acoshf -fno-builtin-atanhf -fno-builtin-expf -fno-builtin-exp2f -fno-builtin-expm1f -fno-builtin-logf -fno-builtin-log2f -fno-builtin-log10f -fno-builtin-log1pf -fno-builtin-powf -fno-builtin-cbrtf -fno-builtin-hypotf";

fn c_build_files(p: &loader::Package, root: str, members: &Vector<String>, keep: &mut Vector<String>, target: i32) bool {
    let mut ms = Set::<String>::new();
    for i in 0..members.len() {
        ms.insert(members.at(i).clone());
    }
    let mut stems = Vector::<String>::new();
    for m in 0..p.modules.len() {
        if p.is_libc(m as i32) {
            stems.push(build_out_path(root, &p.modules.at(m).path, ""));
        }
    }
    let mut units = String::new();
    let mut lib = String::new();
    for i in 0..keep.len() {
        let f = keep.at(i).as_str();
        if f.ends_with(".c") && !ms.contains(keep.at(i)) || f.ends_with(CT_OBJ) {
            let mut own = false;
            for k in 0..stems.len() {
                let s = stems.at(k).as_str();
                own = own || f.starts_with(s) && (f.slice(s.len(), f.len()).starts_with(".c") || f.slice(
                    s.len(),
                    f.len(),
                ).starts_with("__"));
            }
            if own {
                lib.push_str(f.slice(root.len() + 1, f.len()));
                lib.push_byte(b'\n');
            } else {
                units.push_str(f.slice(root.len() + 1, f.len()));
                units.push_byte(b'\n');
            }
        }
    }
    let mut fl = String::new();
    push_c_env(&mut fl, target);
    fl.push_str(" -ffp-contract=off -Werror=incompatible-pointer-types");
    fl.push_str(LIBM_AS_WRITTEN);
    if p.pic {
        fl.push_str(" -fPIC");
    }
    push_sdk_flags(&mut fl, target, p.arch, p.features);
    if p.opt == bman::OPT_S {
        fl.push_str(" -Os");
    } else if p.opt == bman::OPT_Z {
        fl.push_str(" -Oz");
    } else if p.opt >= 0 {
        fl.format_into(" -O{}", p.opt);
    }
    if p.debug_info {
        fl.push_str(" -g");
    }
    if (p.build_cfg >> (BC_OVERFLOW_CHECKS - BC_LOCKDEP) as u32 & 1u32) != 0 {
        fl.push_str(" -DSC_ARITH_WRAP");
    }
    fl.push_byte(b'\n');
    let lp = build_out_path(root, "__ldflags", "");
    let mut ld = loader::read_file(&lp).unwrap_or(String::new());
    let mut lw = Vector::<String>::new();
    split_args(&mut lw, tgt::os(target).exe_link);
    for i in 0..lw.len() {
        ld.format_into("{}\n", lw.at(i).as_str());
    }
    if p.rt_libc >= 0 {
        ld.push_str("-nostdlib\n");
    }
    let up = build_out_path(root, "__units", "");
    let fp = build_out_path(root, "__cflags", "");
    let bp = build_out_path(root, "__units_nobuiltin", "");
    if !write_file_atomic(&up, &units) || !write_file_atomic(&fp, &fl) || ld.len() != 0 && !write_file_atomic(&lp, &ld) || lib.len() != 0 && !write_file_atomic(
        &bp,
        &lib,
    ) {
        eprintln("super-c: cannot write the C build files under '{}'", root);
        return false;
    }
    keep.push(up);
    keep.push(fp);
    if lib.len() != 0 {
        keep.push(bp);
    }
    return true;
}

fn manifest_publish(root: str, man: &String, keep: &mut Vector<String>) {
    let mp = build_out_path(root, "__sc_manifest", "");
    switch loader::read_file(&mp) {
        Some(old) => {
            let os = old.as_str();
            let ns = man.as_str();
            let mut i: usize = 0;
            while i < os.len() {
                let mut e = i;
                while e < os.len() && os.byte_at(e) != 10 {
                    e += 1;
                }
                let line = os.slice(i, e);
                if line.len() > 7 && line.slice(0, 7) == "shards\t" {
                    let mut t2 = line.len();
                    let mut tabs = 0;
                    for k in 0..line.len() {
                        if line.byte_at(k) == b'\t' {
                            tabs += 1;
                            if tabs == 2 {
                                t2 = k + 1;
                            }
                        }
                    }
                    let mut pat = String::from_str("\n");
                    pat.push_str(line.slice(0, t2));
                    let mut full = String::from_str("\n");
                    full.push_str(line);
                    full.push_str("\n");
                    if ns.contains(&pat) && !ns.contains(&full) {
                        eprint(
                            "super-c: shard policy migration for {}: every shard of the module is rewritten\n",
                            line.slice(7, t2 - 1),
                        );
                    }
                }
                i = e + 1;
            }
        },
        None => {},
    }
    if write_file_atomic(&mp, man.as_str()) {
        keep.push(mp);
    }
}

// Stable sort key ordering constant-fold results by declaration hash `key` and original index `i`.
struct FoldRef {
    pub(package) key: u64,
    pub(package) i: u32,
}

const fn fold_ref_cmp(a: &FoldRef, b: &FoldRef) i32 {
    if a.key != b.key {
        return if a.key < b.key {
            -1
        } else {
            1
        };
    }
    return a.i as i32 - b.i as i32;
}

fn report_fold_errs(p: &mut loader::Package) {
    let cirp = p.cir as *mut iri::Interp;
    if cirp == null {
        return;
    }
    let fe = unsafe &(*cirp).fold_errs;
    let mut seen = Set::<u64>::new();
    let mut refs = Vector::<FoldRef>::new();
    for i in 0..fe.len() {
        let e = fe.at(i);
        let nk = e.m as u64 << 32 | e.id as u64;
        if !seen.contains(&nk) {
            seen.insert(nk);
            refs.push(FoldRef { key: e.m as u64 << 32 | e.span.start as u64, i: i as u32 });
        }
    }
    refs.sort_by(fold_ref_cmp);
    let mut inner = Vector::<bool>::new();
    inner.resize_default(refs.len());
    let mut prev_end: i64 = -1;
    let mut g: usize = 0;
    while g < refs.len() {
        let key = refs[g].key;
        if g != 0 && refs[g - 1].key >> 32 != key >> 32 {
            prev_end = -1;
        }
        let mut h = g;
        let mut group_end: i64 = -1;
        while h < refs.len() && refs[h].key == key {
            let end = fe.at(refs[h].i as usize).span.end as i64;
            if end > group_end {
                group_end = end;
            }
            h += 1;
        }
        for k in g..h {
            let end = fe.at(refs[k].i as usize).span.end as i64;
            inner.set(k, prev_end >= end || group_end > end);
        }
        if group_end > prev_end {
            prev_end = group_end;
        }
        g = h;
    }
    for i in 0..refs.len() {
        let e = fe.at(refs[i].i as usize);
        let sp = e.span;
        if inner[i] {
            continue;
        }
        let mut errs = diag::Errors::new();
        if iri::it_trap_is_ub(e.kind) {
            errs.emit_span(
                dc::EXPRESSION_HAS_UNDEFINED_BEHAVIOR_WHEN_EVALUATED,
                sp,
                format("expression has undefined behavior when evaluated: {}", e.detail.as_str()),
            );
        } else {
            errs.emit_span(
                dc::CONST_FN_CALL_HAS_COMPILE_TIME,
                sp,
                format(
                    "this 'const fn' call has compile-time-known arguments but failed to evaluate: {}",
                    e.detail.as_str(),
                ),
            );
        }
        errs.finalize(&p.modules[e.m as usize].source, &p.modules[e.m as usize].file);
        errs.log();
        p.ok = false;
    }
}

fn report_refusals(p: &loader::Package, rs: &mut Vector<cbe::Refusal>, depth: bool) bool {
    sort_refusals(rs);
    let mut any = false;
    for i in 0..rs.len() {
        let r = rs[i];
        if r.why == cbe::inst_depth_why() != depth || i > 0 && rs[i - 1].m == r.m && rs[i - 1].start == r.start && rs[i - 1].why == r.why {
            continue;
        }
        any = true;
        let msg = if depth {
            format("{}", r.why)
        } else {
            format("internal: the C backend cannot emit this body ({})", r.why)
        };
        let code = pick(depth, dc::INSTANCE_DEPTH_LIMIT, dc::BACKEND_REFUSAL);
        let mut errs = diag::Errors::new();
        errs.emit(code, r.start, r.end - r.start, msg);
        errs.finalize(&p.modules[r.m as usize].source, &p.modules[r.m as usize].file);
        errs.log();
    }
    return any;
}

fn sort_refusals(rs: &mut Vector<cbe::Refusal>) {
    let mut refs = Vector::<FoldRef>::new();
    refs.reserve(rs.len());
    for i in 0..rs.len() {
        refs.push(FoldRef { key: rs[i].m as u64 << 32 | rs[i].start as u64, i: i as u32 });
    }
    refs.sort_by(fold_ref_cmp);
    let mut out = Vector::<cbe::Refusal>::new();
    out.reserve(rs.len());
    for i in 0..refs.len() {
        out.push(rs[refs[i].i as usize]);
    }
    *rs = out;
}

/// Run resolve, typecheck, and generative-struct desugaring without borrowck or emission.
/// Returns `true` when clean.
pub(package) fn check_package(p: &mut loader::Package, target: i32) bool {
    defer {
        if p.jobs != 1 {
            prt::shutdown();
        }
    }
    p.platform_filter(target);
    if !audit::check_no_trusted_code(p) || !audit::check_forbid_capabilities(p) {
        return false;
    }
    let n = p.modules.len();
    let mut want = Vector::<bool>::new();
    want.resize_default(n);
    if p.jobs != 1 && n > 1 {
        resolve_lint_par(p, &want);
        if !p.ok {
            return false;
        }
    } else {
        for i in 0..n {
            p.ok = resolve_module(p, i, false, null) && p.ok;
        }
        if !p.ok {
            return false;
        }
        gitems::build_serial(p);
    }
    p.ok = typecheck_stage(p, &want, null, null) && p.ok;
    if p.ok {
        gs::materialize_caller_locations(p);
    }
    if p.ok && p.has_generative_structs() {
        p.ok = gs::desugar_package(p, null) && p.ok;
    }
    if p.ok && !tc::check_annotated_fns(p, null) {
        p.ok = false;
    }
    return p.ok;
}

/// Run frontend, borrowck, prover, Core IR hotspot analysis, and in-memory LIR optimization
/// (when `p.opt > 0` and native backend is supported) with zero disk writes.
pub(package) fn analyze_package_hotspot(
    p: &mut loader::Package,
    target: i32,
    profile_text: str,
    has_runtime: bool,
    include_std: bool,
    bin_syms: &hotspot::BinSymTable,
    out_report: &mut hotspot::HotspotReport,
) bool {
    defer {
        if p.jobs != 1 {
            prt::shutdown();
        }
    }
    let nat_ok = nat::supported(target, p.arch);
    p.native = nat_ok;
    let so = stdlib::get_env("SC_LIR_OPT");
    p.lir_opt = if so.is_some() {
        so.unwrap().as_str() == "1"
    } else {
        p.opt > 0
    };
    p.cg = bman::cg_effective(p.opt, p.cg_on, p.cg_off);
    stamp_source_hashes(p);
    p.platform_filter(target);
    p.tok_scratch = Vector::<tok::Token>::new();
    p.index_append();
    let n = p.modules.len();
    resolve_stage(p, false);
    if !p.ok {
        return false;
    }
    {
        let mut want = Vector::<bool>::with_capacity(n);
        for _i in 0..n {
            want.push(false);
        }
        p.ok = typecheck_stage(p, &want, null, null) && p.ok;
    }
    if p.ok {
        gs::materialize_caller_locations(p);
    }
    if p.ok && p.has_generative_structs() {
        p.ok = gs::desugar_package(p, null) && p.ok;
    }
    if p.ok {
        check_package_wide(p, n);
    }
    if !p.ok {
        return false;
    }
    let cirf = p.cir as *mut iri::Interp;
    if cirf != null {
        let cirp1 = unsafe &mut *cirf;
        cirp1.all_typed = true;
        cirp1.record_folds = true;
    }
    let mut irkeep = irl::Keep::new();
    irkeep.enable_spill();
    p.init_full_std();
    p.ok = borrowck_all(p, &mut irkeep, false, true) && p.ok;
    Global::trim();
    if !p.ok {
        return false;
    }
    layout_pass(p);
    let mut comp = Vector::<u32>::new();
    p.ok = check_recursion(p, &irkeep, -1, &mut comp) && p.ok;
    if !p.ok {
        return false;
    }
    let bm = if cirf != null {
        let c = unsafe &mut *cirf;
        let m = c.body_mark();
        let pv = p as *mut loader::Package;
        c.flush_asserts(flush_assert_err, pv);
        m
    } else {
        iri::BodyMark {}
    };
    if cirf != null {
        let pv = p as *mut loader::Package;
        flush_inst_asserts(p);
        unsafe (*cirf).flush_consts(flush_const_err, pv);
    }
    let mut shared_caps = cap::CaptureStore::new();
    if irkeep.kept.len() != 0 {
        shared_caps.build(p, &irkeep);
        p.cap_store = &shared_caps;
    }
    defer {
        p.cap_store = null;
    }
    if (p.cg & bman::CG_NO_PROVE) == 0 {
        let mut facts = Vector::<u64>::new();
        let empty_root = String::new();
        let shp = tuc::shapes_early(p, &empty_root);
        p.ok = prove_cached(p, &irkeep, &comp, target, false, &mut facts, &shp, null) && p.ok;
        let _ = apply_proved_facts(&mut irkeep, &facts);
        Global::trim();
    }
    skip_kept_contracts(p, &mut irkeep, p.pat_checks_run());
    if cirf != null {
        unsafe (*cirf).release_pass(bm);
    }
    for k in 0..irkeep.kept.len() {
        let o = irkeep.kept.at(k).owner;
        if p.ghost_fn(o) {
            *irkeep.kept.index_mut(k) = irl::KeptBody::empty(o.module, o.node);
        }
    }
    if !p.ok {
        return false;
    }

    let mut rep = hotspot::analyze(p, &irkeep, profile_text, has_runtime, include_std, bin_syms);

    if p.ok && p.native && p.lir_opt {
        p.gen_root = String::new();
        let live = compute_emit_live(p);
        if cirf != null {
            let cirp = unsafe &mut *cirf;
            cirp.call_memo.clear();
            cirp.item_memo.clear();
            cirp.ememo.clear();
            cirp.copy_kept = true;
            for m in 0..n {
                if !p.modules[m].has_ast {
                    continue;
                }
                let a = p.module_ast_const(m as ModuleId);
                for i in 0..a.nodes.len() {
                    let nd = a.at_const(i as NodeId);
                    if nd.kind != NodeKind::NODE_CONST || nd.as_const_def().is_extern {
                        continue;
                    }
                    let v = nd.as_data.const_def.value;
                    if v != NODE_NONE && !cirp.whole.contains(&(m as u64 << 32 | v as u64)) {
                        let _ = cirp.eval_const_in(m as ModuleId, i as NodeId);
                    }
                }
            }
            cirp.copy_kept = false;
            cirp.keep_view_clear();
        }
        native_header_facts(p);
        lir_lines(p);
        let plan = TestPlan::new(n);
        let mut co = CemitOut::new(n);
        let wms = Vector::<facts::FactsWatermark>::new();
        cemit_package(p, false, &plan, live.as_ptr(), target, &mut co, &mut irkeep);
        syntax_done(p, false, &wms, &mut co);
        lir_stage(p, &mut co);
        if p.ok && co.lir.is_some() {
            let post = hotspot::summarize_post_opt(&co.lir.as_ref().unwrap().deref().pkg, p.opt, p.jobs);
            hotspot::apply_post_opt(&mut rep, &post);
        }
    } else if cirf != null {
        unsafe (*cirf).keep_view_clear();
    }

    *out_report = rep;
    return p.ok;
}

/// Compile `p` in memory through LIR, optional `lir::opt`, and native/Wasm codegen, returning
/// textual LIR, optimized LIR, and disassembled machine code with source-line maps (`super-c inspect`).
pub(package) fn inspect_package(
    p: &mut loader::Package,
    target: i32,
    opts: &inspect::InspectOpts,
    out_res: &mut inspect::InspectResult,
) bool {
    defer {
        if p.jobs != 1 {
            prt::shutdown();
        }
    }
    let nat_ok = nat::supported(target, p.arch);
    if !nat_ok {
        eprintln("inspect: unsupported target/arch combination '{}/{}'", tgt::os(target).name, tgt::isa(p.arch).name);
        return false;
    }
    p.native = true;
    let so = stdlib::get_env("SC_LIR_OPT");
    p.lir_opt = if so.is_some() {
        so.unwrap().as_str() == "1"
    } else {
        p.opt > 0
    };
    p.cg = bman::cg_effective(p.opt, p.cg_on, p.cg_off);
    stamp_source_hashes(p);
    p.platform_filter(target);
    p.tok_scratch = Vector::<tok::Token>::new();
    p.index_append();
    let n = p.modules.len();
    resolve_stage(p, false);
    if !p.ok {
        return false;
    }
    {
        let mut want = Vector::<bool>::with_capacity(n);
        for _i in 0..n {
            want.push(false);
        }
        p.ok = typecheck_stage(p, &want, null, null) && p.ok;
    }
    if p.ok {
        gs::materialize_caller_locations(p);
    }
    if p.ok && p.has_generative_structs() {
        p.ok = gs::desugar_package(p, null) && p.ok;
    }
    if p.ok {
        check_package_wide(p, n);
    }
    if !p.ok {
        return false;
    }
    let cirf = p.cir as *mut iri::Interp;
    if cirf != null {
        let cirp1 = unsafe &mut *cirf;
        cirp1.all_typed = true;
        cirp1.record_folds = true;
    }
    let mut irkeep = irl::Keep::new();
    irkeep.enable_spill();
    p.init_full_std();
    p.ok = borrowck_all(p, &mut irkeep, false, true) && p.ok;
    Global::trim();
    if !p.ok {
        return false;
    }
    layout_pass(p);
    let mut comp = Vector::<u32>::new();
    p.ok = check_recursion(p, &irkeep, -1, &mut comp) && p.ok;
    if !p.ok {
        return false;
    }
    let bm = if cirf != null {
        let c = unsafe &mut *cirf;
        let m = c.body_mark();
        let pv = p as *mut loader::Package;
        c.flush_asserts(flush_assert_err, pv);
        m
    } else {
        iri::BodyMark {}
    };
    if cirf != null {
        let pv = p as *mut loader::Package;
        flush_inst_asserts(p);
        unsafe (*cirf).flush_consts(flush_const_err, pv);
    }
    let mut shared_caps = cap::CaptureStore::new();
    if irkeep.kept.len() != 0 {
        shared_caps.build(p, &irkeep);
        p.cap_store = &shared_caps;
    }
    defer {
        p.cap_store = null;
    }
    let mut iroot = ocache::inspect_dir(target, p.arch);
    let mut inspect_lock = Option::<fs::File>::None;
    if iroot.len() != 0 {
        mkdir_p(&iroot);
        if PLATFORM != Platform::Wasm {
            let lp = loader::join2(&iroot, ".lock");
            let opened = fs::open(&lp, fs::OpenOptions { read: true, write: true, create: true, mode: 0o644 });
            if let Ok(mut f) = opened {
                if f.lock_exclusive(30u64 * 1000000000u64).is_ok() {
                    inspect_lock = Some(f);
                } else {
                    iroot = String::new();
                }
            } else {
                iroot = String::new();
            }
        }
    }
    p.gen_root = iroot.clone();
    if (p.cg & bman::CG_NO_PROVE) == 0 {
        let mut facts = Vector::<u64>::new();
        let shp = tuc::shapes_early(p, &iroot);
        p.ok = prove_cached(p, &irkeep, &comp, target, false, &mut facts, &shp, null) && p.ok;
        let _ = apply_proved_facts(&mut irkeep, &facts);
        Global::trim();
    }
    skip_kept_contracts(p, &mut irkeep, p.pat_checks_run());
    if cirf != null {
        unsafe (*cirf).release_pass(bm);
    }
    for k in 0..irkeep.kept.len() {
        let o = irkeep.kept.at(k).owner;
        if p.ghost_fn(o) {
            *irkeep.kept.index_mut(k) = irl::KeptBody::empty(o.module, o.node);
        }
    }
    if !p.ok {
        if cirf != null {
            unsafe (*cirf).keep_view_clear();
        }
        return false;
    }

    let live = compute_emit_live(p);
    if cirf != null {
        let cirp = unsafe &mut *cirf;
        cirp.call_memo.clear();
        cirp.item_memo.clear();
        cirp.ememo.clear();
        cirp.copy_kept = true;
        for m in 0..n {
            if !p.modules[m].has_ast {
                continue;
            }
            let a = p.module_ast_const(m as ModuleId);
            for i in 0..a.nodes.len() {
                let nd = a.at_const(i as NodeId);
                if nd.kind != NodeKind::NODE_CONST || nd.as_const_def().is_extern {
                    continue;
                }
                let v = nd.as_data.const_def.value;
                if v != NODE_NONE && !cirp.whole.contains(&(m as u64 << 32 | v as u64)) {
                    let _ = cirp.eval_const_in(m as ModuleId, i as NodeId);
                }
            }
        }
        cirp.copy_kept = false;
        cirp.keep_view_clear();
    }
    native_header_facts(p);
    p.debug_info = true;
    lir_lines(p);
    let plan = TestPlan::new(n);
    let mut co = CemitOut::new(n);
    co.tuc_force_miss.reserve(n);
    for m in 0..n {
        co.tuc_force_miss.push(opts.include_std || inspect::is_user_module(p, m));
    }
    let wms = Vector::<facts::FactsWatermark>::new();
    cemit_package(p, false, &plan, live.as_ptr(), target, &mut co, &mut irkeep);
    syntax_done(p, false, &wms, &mut co);
    if !p.ok || co.lir.is_none() {
        if p.ok {
            eprintln("inspect: LIR lowering produced no package");
        }
        return false;
    }

    let mut res = inspect::InspectResult::empty();
    res.target_name = String::from_str(tgt::os(target).name);
    res.arch_name = String::from_str(tgt::isa(p.arch).name);
    res.opt = p.opt;
    let src_file = if p.root_module >= 0 && p.root_module as usize < p.modules.len() {
        p.modules.at(p.root_module as usize).file.clone()
    } else {
        String::new()
    };
    res.source_file = src_file.clone();

    if opts.want_lir {
        let pkg0 = &co.lir.as_ref().unwrap().deref().pkg;
        let pf0 = inspect::primary_lir_file(pkg0, &src_file);
        let f0 = inspect::select_funcs(p, pkg0, pf0, opts.include_std, &opts.fn_filter);
        res.lir = inspect::render_lir_stage(pkg0, f0[0..f0.len()], pf0);
        res.has_lir = true;
    }

    lir_stage(p, &mut co);
    let _ = co.oc_bg.join();
    if let Some(ok) = co.tuc_bg.join() {
        co.tuc_ok = ok;
    }
    if co.tuc_path.len() != 0 {
        let tmp = tmp_of(&co.tuc_path);
        let ok_tuc = p.ok && co.skips == 0 && co.tuc_ok;
        let _ = settle(&tmp, &co.tuc_path, ok_tuc);
        if ok_tuc && co.tuc_keys.len() != 0 && p.gen_root.len() != 0 {
            let mut rec_txt = String::new();
            let base = nat_base(p);
            for m in 0..p.modules.len() {
                rec_txt.format_into("{} {}\n", (co.tuc_keys[m] ^ base) & ~NAT_FLAGS, p.modules[m].path.as_str());
            }
            let nat_rp = build_out_path(&p.gen_root, NAT_RECORD, "");
            let _ = write_file_atomic(&nat_rp, &rec_txt);
        }
    }
    inspect_lock = None;
    if !p.ok || co.lir.is_none() {
        return false;
    }
    let mut l = replace(&mut co.lir, Option::<Box<lw::Lower>>::None).unwrap();
    let pkg1 = &mut l.deref_mut().pkg;
    pkg1.debug = true;
    let pf1 = inspect::primary_lir_file(pkg1, &src_file);
    let f1 = inspect::select_funcs(p, pkg1, pf1, opts.include_std, &opts.fn_filter);

    if opts.want_opt_lir {
        res.opt_lir = inspect::render_lir_stage(pkg1, f1[0..f1.len()], pf1);
        res.has_opt_lir = true;
    }

    if opts.want_asm {
        let mut why = String::new();
        if !nat::prepare(pkg1, target, p.arch, &mut why) {
            eprintln("inspect: prepare failed: {}", why.as_str());
            return false;
        }
        let (ok_asm, asm_stage) = inspect::render_asm_stage(pkg1, target, p.arch, f1[0..f1.len()], pf1, &mut why);
        if !ok_asm {
            eprintln("inspect: codegen failed: {}", why.as_str());
            return false;
        }
        res.disasm = asm_stage;
        res.has_asm = true;
    }

    *out_res = res;
    return true;
}

pub(module) fn sink_notify(sink: *mut EmitSink, pr: &mut prb::Probe, path: str, body: str, kind: i32, changed: bool) {
    if sink != null {
        let m9 = pr.start();
        let s = unsafe &*sink;
        let f = s.notify;
        f(s.ctx, path, body, kind, changed);
        pr.stop(prb::P_SYNC, m9);
    }
}

fn publish_out(sink: *mut EmitSink, pr: &mut prb::Probe, path: &mut String, body: str, kind: i32) bool {
    let rc = publish_file(path.as_str(), body);
    if rc < 0 {
        unsafe stdio::perror(path.cstr());
        return false;
    }
    sink_notify(sink, pr, path.as_str(), body, kind, rc == 1);
    return true;
}

const PUB_PAR_MIN: usize = 64;
const PUB_WORKERS: usize = 4;

// Parallel atomic file-write task publishing a range `[lo, hi)` of generated C/header artifacts to disk.
struct PubTask {
    pub(package) path: *const String,
    pub(package) text: *const usize,
    pub(package) len: *const usize,
    pub(package) rc: *mut i32,
    pub(package) lo: u64,
    pub(package) hi: u64,
}

unsafe extend PubTask as Send {}

fn pub_range(t: PubTask) {
    for i in t.lo as usize..t.hi as usize {
        let body = unsafe str::from_raw(t.text[i] as *const u8, t.len[i]);
        unsafe t.rc[i] = publish_file(unsafe t.path[i].as_str(), body);
    }
}

fn publish_batch(
    paths: &Vector<String>,
    texts: &Vector<usize>,
    lens: &Vector<usize>,
    rc: &mut Vector<i32>,
    jobs: u32,
    release: bool,
) {
    let n = paths.len();
    rc.resize_default(n);
    if n == 0 {
        return;
    }
    if n >= 32 && bfs::publish_files(paths, texts, lens, rc) {
        return;
    }
    let nw = if jobs == 1 || n < PUB_PAR_MIN {
        1
    } else {
        PUB_WORKERS.min(jobs as usize)
    };
    let t0 = PubTask {
        path: paths.as_ptr(),
        text: texts.as_ptr(),
        len: lens.as_ptr(),
        rc: rc.index_mut(0),
        lo: 0,
        hi: n as u64,
    };
    if nw == 1 {
        pub_range(t0);
        return;
    }
    let wg = psync::WaitGroup::new();
    for w in 0..nw {
        let mut t = t0;
        t.lo = (n * w / nw) as u64;
        t.hi = (n * (w + 1) / nw) as u64;
        wg.add(1);
        let wgc = wg.clone();
        launch || {
            pub_range(t);
            wgc.done();
        };
    }
    wg.wait_masked();
    if release {
        prt::shutdown();
    }
}

fn try_load_prelude(p: &mut loader::Package, e: &mut iri::Interp, dir: str, key: u64, cid: u64, touch: bool) bool {
    let mut at: usize = 0;
    let got = if touch {
        pimg::read(dir, key, cid, &p.std_root, &mut at)
    } else {
        pimg::read_bundled(dir, key, cid, &p.std_root, &mut at)
    };
    switch got {
        Some(b) => {
            let mut t = p.settings_copy();
            if pimg::load(&mut t, e, b.as_str().slice(at, b.len())) {
                *p = t;
                p.bind_types();
                return true;
            }
            e.pending.clear();
            e.pending_consts.clear();
            e.pending_strict.clear();
            e.inst_asserts.clear();
            return false;
        },
        None => {
            return false;
        },
    }
}

/// Load and check the std prelude up to the prelude gate (or restore it from the prelude cache
/// in `cache` or bundled `prelude/`), while speculatively parsing `root_file`'s closure in the background.
/// Runs prelude checks under default evaluator budgets; returns `false` on error.
pub(package) fn prelude_stage(
    p: &mut loader::Package,
    e: &mut iri::Interp,
    std_dir: str,
    root_file: str,
    target: i32,
    jobs: u32,
    cache: str,
) bool {
    let key = pimg::key(p, target);
    let bundled = pimg::bundled_dir(p);
    let cid = if cache.len() != 0 || bundled.len() != 0 {
        prelude_id()
    } else {
        0
    };
    let stats = stdlib::getenv("SC_CEMIT_STATS") != null;
    if cache.len() != 0 && cid != 0 && try_load_prelude(p, e, cache, key, cid, true) {
        if stats {
            eprintln("prelude: hit (cache)");
        }
        return true;
    }
    if bundled.len() != 0 && cid != 0 && try_load_prelude(p, e, &bundled, key, cid, false) {
        if stats {
            eprintln("prelude: hit (bundled)");
        }
        return true;
    }
    let _lk = pimg::lock_key(cache, key, cid);
    if cache.len() != 0 && cid != 0 && try_load_prelude(p, e, cache, key, cid, true) {
        if stats {
            eprintln("prelude: hit (cache)");
        }
        return true;
    }
    let mut img = String::new();
    let mut spec = loader::UserSpec::new();
    {
        let mut q = p.settings_copy();
        q.root_dir = q.std_root.clone();
        q.alt_root = String::new();
        let std_id = if cache.len() != 0 && cid != 0 {
            pimg::dir_id(std_dir)
        } else {
            0 as u64
        };
        let taken = clock::wall_ns();
        q.load_prelude_stage(std_dir, q.bootstrap, target);
        if !q.ok {
            p.ok = false;
            return false;
        }
        spec = p.spec_user(&q, root_file, target);
        q.jobs = jobs;
        let mut qe = iri::interp_master((&mut q) as *mut loader::Package, 0, 0);
        q.cir = &mut qe;
        if !check_prelude(&mut q, target) {
            spec.join();
            p.ok = false;
            return false;
        }
        img = pimg::save(&q, &qe);
        if cache.len() != 0 && cid != 0 && q.lint_warnings == 0 {
            pimg::write(cache, key, cid, &q, std_dir, std_id, taken, &img);
        }
    }
    let mut t = p.settings_copy();
    let ok = pimg::load(&mut t, e, &img);
    if !ok {
        panic("the prelude image did not load back");
    }
    *p = t;
    p.bind_types();
    p.adopt_user(spec);
    return true;
}

fn check_prelude(q: &mut loader::Package, target: i32) bool {
    if q.modules.len() == 0 {
        return true;
    }
    q.carry.keep = true;
    q.platform_filter(target);
    resolve_stage(q, false);
    if !q.ok {
        return false;
    }
    let mut want = Vector::<bool>::new();
    want.resize_default(q.modules.len());
    q.ok = typecheck_stage(q, &want, null, null) && q.ok;
    if !q.ok {
        return false;
    }
    let n = q.idx().items.len();
    let c = &mut q.carry;
    c.keep = false;
    c.items = n as u32;
    for i in 0..n {
        c.state.push(q.sched.state[i]);
        c.ret_attr.push(q.sched.ret_attr[i]);
    }
    let mut it = q.sched.dyn_edges.get_ref().iter();
    loop {
        switch it.next() {
            Some(d) => {
                c.dyn_edges.insert(*d);
            },
            None => {
                break;
            },
        }
    }
    let nm = q.modules.len();
    let mut pmh = Vector::<u64>::with_capacity(nm);
    let mut pnonfn = Vector::<u64>::with_capacity(nm);
    for m in 0..nm {
        let pnm = prove_mod_name(q, m, "", "");
        pmh.push(fnv_cont(FNV_BASIS, &pnm));
        pnonfn.push(irch::nonfn_mod_hash(q, m));
    }
    let mut psym = irch::build_sym_table(q, &pmh, 0);
    let mut pshell_h = Vector::<u64>::new();
    pshell_h.resize_default(nm);
    let mut pshells = Vector::<u64>::new();
    let mut seen_sh = Set::<NodeId>::new();
    for m in 0..nm {
        if !q.modules.at(m).has_ast {
            continue;
        }
        let a = q.module_ast_const(m as ModuleId);
        if a.contracts.len() == 0 {
            continue;
        }
        seen_sh.clear();
        let mut tcache = Map::<u32, u64>::new();
        for j in 0..a.contracts.len() {
            let o = a.contracts.at(j).owner;
            if (o & NODE_BODY) != 0 || a.at_const(o).kind != NodeKind::NODE_FUNCTION || a.ext(o).function.body != NODE_NONE {
                continue;
            }
            if seen_sh.contains(&o) {
                continue;
            }
            seen_sh.insert(o);
            let mut lw = irl::Lowerer::new(q, m as ModuleId, o);
            if !lw.lower_fn(o) {
                continue;
            }
            let sh_h = irch::body_hash(q, &lw.body, &pmh, &psym, &mut tcache);
            let sk_dk = m as u64 << 32 | o as u64;
            pshells.push(sk_dk);
            pshells.push(sh_h);
            let sk0 = psym.get(m, o);
            let sk = if sk0 != 0 {
                sk0
            } else {
                skey_mix(pmh[m], o)
            };
            let mh = ch::splitmix(sk ^ sh_h ^ 0x5348454C4C5F3031u64);
            pshell_h.set(m, pshell_h[m].wrapping_add(mh));
        }
    }
    q.carry.prove_mh = pmh;
    q.carry.prove_nonfn = pnonfn;
    q.carry.prove_shell_h = pshell_h;
    q.carry.prove_shells = pshells;
    q.carry.prove_sym_off = replace(&mut psym.mod_off, Vector::<u32>::new());
    q.carry.prove_sym_len = replace(&mut psym.mod_len, Vector::<u32>::new());
    q.carry.prove_sids = replace(&mut psym.sids, Vector::<u64>::new());
    return true;
}

// All non-std/non-ffi compiler source modules, used to stamp `COMPILER_SOURCE_HASH`.
const fn is_compiler_module(path: str) bool {
    return !path.starts_with("__std::") && !path.starts_with("std::") && !path.starts_with("ffi::") && !path.starts_with(
        "tests::",
    ) && !path.starts_with("ci::") && !path.starts_with("__test");
}

// Modules whose source changes can alter native codegen, object emission, or LIR piece keying for identical LIR.
const fn is_codegen_module(path: str) bool {
    return path.starts_with("codegen::") || path.starts_with("target::") || path == "lir::ir" || path == "lir::chash" || path == "lir::config" || path == "lir::inline" || path == "lir::opt" || path.starts_with(
        "lir::opt::",
    ) || path == "lir::rebuild" || path == "lir::switches" || path == "lir::verify" || path == "ir::core" || path == "ir::cpu_features" || path == "utils::bits" || path == "utils::names";
}

// Modules whose source changes can alter checked prelude semantics or `PlainPersist` struct layouts.
const fn is_prelude_module(path: str) bool {
    return path.starts_with("ast::") || path.starts_with("lexer::") || path.starts_with("resolver::") || path.starts_with(
        "typechecker::",
    ) || path.starts_with("pattern::") || path.starts_with("hir::") || path == "module::loader" || path.starts_with(
        "module::loader::",
    ) || path == "graph::items" || path == "ir::core" || path == "ir::cpu_features" || path == "ir::interp" || path.starts_with(
        "ir::interp::",
    ) || path == "ir::ctfe_vm" || path == "ir::layout" || path == "ir::lower" || path.starts_with("ir::lower::") || path == "ir::recursion" || path == "ir::contracts" || path == "ir::facts" || path == "ir::capture" || path == "ir::inline" || path == "ir::tailcall" || path == "driver::prelude_image" || path == "driver::util" || path == "target::table" || path == "build_system::manifest" || path == "build_system::objcache" || path == "utils::persist" || path == "utils::bits" || path == "utils::names" || path == "utils::diag_codes" || path == "utils::errors";
}

fn hash_matching_modules(p: &loader::Package, seed: u64, pred: fn(str) bool) u64 {
    let mut ms = Vector::<usize>::new();
    for m in 0..p.modules.len() {
        if pred(&p.modules.at(m).path) {
            ms.push(m);
        }
    }
    ms.sort_by(
        |a: &usize, b: &usize| {
            let sa = p.modules.at(*a).path.as_str();
            let sb = p.modules.at(*b).path.as_str();
            return if sa < sb {
                -1
            } else if sa > sb {
                1
            } else {
                0
            };
        },
    );
    let mut h = seed;
    for i in 0..ms.len() {
        let md = p.modules.at(ms[i]);
        let tid = pick(md.tok_id != 0, md.tok_id, md.src_id);
        h = skey_mix(fnv_cont(h, &md.path), tid);
    }
    h = ch::splitmix(h);
    return if h == 0 {
        1
    } else {
        h
    };
}

fn stamp_fn_u64(p: &mut loader::Package, u: usize, name: str, h: u64) {
    let a = p.module_ast_const(u as ModuleId);
    let items = a.at_const(a.root).as_data.program.items;
    let src = p.modules.at(u).source.as_str();
    let mut start: usize = usize::MAX;
    for i in 0..items.len {
        let id = a.list(items)[i as usize];
        let nd = a.at_const(id);
        if nd.kind != NodeKind::NODE_FUNCTION {
            continue;
        }
        let nsp = a.at_const(a.ext(id).function.name).as_data.name.text;
        if src.slice(nsp.start as usize, nsp.end as usize) != name {
            continue;
        }
        let b = a.ext(id).function.body;
        let mut bs_st: usize = 0;
        let mut bs_en: usize = 0;
        if b != NODE_NONE && a.valid(b) {
            let bs = a.at_const(b).span;
            bs_st = bs.start as usize;
            bs_en = bs.end as usize;
        } else if b != NODE_NONE && Ast::in_body(b) {
            if let Some(sp) = a.body_spans.get(&b) {
                bs_st = (*sp >> 32) as usize;
                bs_en = (*sp & 0xFFFFFFFF) as usize;
            }
        }
        if bs_st >= bs_en || bs_en > src.len() {
            return;
        }
        let pos = src.slice(bs_st, bs_en).find("0x0000000000000000u64");
        if pos < 0 {
            return;
        }
        start = bs_st + pos as usize + 2;
        break;
    }
    if start == usize::MAX {
        return;
    }
    let hex = "0123456789abcdef";
    let dst = &mut p.modules[u].source;
    for k in 0..16usize {
        let nib = (h >> ((15 - k) * 4) as u64 & 15u64) as usize;
        dst.set_byte(start + k, hex[nib]);
    }
}

// During self-compilation, patch `driver::util::{compiler,prover,codegen,prelude}_source_hash`'s
// 16-hex-digit zero literals inside their function bodies in memory without changing byte length
// (preserving spans), `Module.src_id` (matching disk), or `driver::util`'s declaration shape
// (preventing `.prove` invalidation cascades across all `driver::util` importers).
pub(module) fn stamp_source_hashes(p: &mut loader::Package) {
    let um = p.find("driver::util");
    if um < 0 || p.find("prove::prove") < 0 || p.find("driver::emit") < 0 {
        return;
    }
    let u = um as usize;
    if !p.modules.at(u).has_ast {
        return;
    }
    let ha = hash_matching_modules(p, 0x434F4D50494C4552u64, is_compiler_module);
    let hp = hash_matching_modules(p, 0x50524F56455F4944u64, is_prover_module);
    let hc = hash_matching_modules(p, 0x434F444547454E5Fu64, is_codegen_module);
    let hl = hash_matching_modules(p, 0x5052454C5544455Fu64, is_prelude_module);
    stamp_fn_u64(p, u, "compiler_source_hash", ha);
    stamp_fn_u64(p, u, "prover_source_hash", hp);
    stamp_fn_u64(p, u, "codegen_source_hash", hc);
    stamp_fn_u64(p, u, "prelude_source_hash", hl);
    p.stamp_mod = u as i32;
    p.stamp_hash = ch::splitmix(skey_mix(skey_mix(skey_mix(ha, hp), hc), hl)) | 1;
}

/// Compile `p` through the full pipeline into `<gen_root>`, pruning orphaned outputs.
/// Links into `out_bin` when non-empty, or builds and runs `@test` cases when `topts.enabled`
/// and `sink == null`. Returns the process exit code (0 on success).
pub(package) fn run_package(
    p: &mut loader::Package,
    topts: *const TestOpts,
    out_bin: str,
    target: i32,
    lint: bool,
    sink: *mut EmitSink,
) i32 {
    return run_package_ws(p, topts, out_bin, target, lint, sink, null);
}

/// Variant of `run_package` that optionally persists `.ws_image` / `.ws_objs` when `ws_cfg != null`.
pub(package) fn run_package_ws(
    p: &mut loader::Package,
    topts: *const TestOpts,
    out_bin: str,
    target: i32,
    lint: bool,
    sink: *mut EmitSink,
    ws_cfg: *mut WsSaveCfg,
) i32 {
    defer {
        if p.jobs != 1 {
            prt::shutdown();
        }
    }
    let tstat = stdlib::getenv("SC_CEMIT_STATS") != null;
    let mut tp0 = ticks_ms();
    let links = sink != null || out_bin.len() != 0 || topts != null && unsafe (*topts).enabled;
    if links && !nat::supported(target, p.arch) {
        eprintln(
            "super-c: no native backend for {} on {}: `--emit-c` writes the program's C",
            tgt::os(target).name,
            tgt::isa(p.arch).name,
        );
        return 1;
    }
    p.native = links;
    let so = stdlib::get_env("SC_LIR_OPT");
    p.lir_opt = if so.is_some() {
        so.unwrap().as_str() == "1"
    } else {
        p.opt > 0
    };
    p.cg = bman::cg_effective(p.opt, p.cg_on, p.cg_off);
    stamp_source_hashes(p);
    syntax_stats_report(p, "parse");
    p.platform_filter(target);
    if !audit::check_no_trusted_code(p) || !audit::check_forbid_capabilities(p) {
        return 1;
    }
    p.tok_scratch = Vector::<tok::Token>::new();
    p.index_append();
    let n = p.modules.len();
    let istats = stdlib::getenv("SC_ITEM_STATS") != null;
    p.icost_on = istats && p.jobs == 1;
    resolve_stage(p, lint);
    if !p.ok || p.lint_warnings != 0 && unsafe diag::WARN_AS_ERROR {
        return 1;
    }
    bst::mark(bst::B_RESOLVE);
    syntax_stats_report(p, "resolve");
    stage_ms(tstat, &mut tp0, "phase resolve");
    {
        let mut want = Vector::<bool>::with_capacity(n);
        for i in 0..n {
            want.push(lint && lint_reported(p, i, -1));
        }
        p.ok = typecheck_stage(p, &want, null, null) && p.ok;
    }
    if p.ok {
        gs::materialize_caller_locations(p);
    }
    if p.ok && p.has_generative_structs() {
        p.ok = gs::desugar_package(p, null) && p.ok;
    }
    if p.ok {
        let td0 = ticks_ms();
        check_package_wide(p, n);
        if tstat {
            eprint("typecheck-stage conformances+obligations: {} ms\n", ticks_ms() - td0);
        }
    }
    if !p.ok || p.lint_warnings != 0 && unsafe diag::WARN_AS_ERROR {
        return 1;
    }
    bst::mark(bst::B_TYPECHECK);
    syntax_stats_report(p, "typecheck");
    ts_phase("typecheck");
    if p.icost_on && p.cir != null {
        let ce9 = unsafe &*(p.cir as *const iri::Interp);
        eprint(
            "item-stats evaluation: {} bodies lowered from syntax during typecheck, {} refusals\n",
            ce9.st_fresh,
            ce9.body_miss_n,
        );
    }
    stage_ms(tstat, &mut tp0, "phase typecheck");
    let mut co = CemitOut::new(n);
    let mut wms = Vector::<facts::FactsWatermark>::new();
    facts_snapshot(p, &mut wms);
    // Set `all_typed` before borrowck so constant folds during lowering match backend evaluation.
    if p.cir != null {
        let cirp1 = unsafe &mut *(p.cir as *mut iri::Interp);
        cirp1.all_typed = true;
        cirp1.record_folds = true;
    }
    let mut irkeep = irl::Keep::new();
    irkeep.enable_spill();
    let testing = topts != null && unsafe (*topts).enabled;
    p.init_full_std();
    if ws_cfg != null && lint {
        compute_unique_lint_refs(p, unsafe &mut (*ws_cfg).mod_unique_lint);
    }
    let co_ptr = if ws_cfg != null {
        unsafe &mut (*ws_cfg).mod_co
    } else {
        null
    };
    p.ok = borrowck_all_co(p, &mut irkeep, testing, true, co_ptr) && p.ok;
    Global::trim();
    if !p.ok {
        return 1;
    }
    bst::mark(bst::B_BORROWCK);
    syntax_stats_report(p, "borrowck");
    ts_phase("borrowck");
    stage_ms(tstat, &mut tp0, "phase borrowck");
    if tstat && p.cir != null {
        let ce9 = unsafe &*(p.cir as *const iri::Interp);
        eprint(
            "interp bodies after borrowck: {} lookups, {} kept hits, {} fresh lowerings ({} generic instances, {} not kept)\n",
            ce9.st_lookups,
            ce9.st_kept_hits,
            ce9.st_fresh,
            ce9.st_fresh_generic,
            ce9.st_fresh_miss,
        );
    }
    if facts_verify(p, &wms, "borrowck") != 0 {
        return 1;
    }
    layout_pass(p);
    stage_ms(tstat, &mut tp0, "phase verify+layout");
    if lint {
        lint_unused_items(p, -1, null);
        lint_feature_unsafe(p, -1, null);
        stage_ms(tstat, &mut tp0, "phase lint");
        if p.lint_warnings != 0 && unsafe diag::WARN_AS_ERROR {
            return 1;
        }
    }
    for m in 0..n {
        if p.modules[m].has_ast {
            p.modules[m].ast.get_mut().release_checked_tables();
        }
    }
    let mut comp = Vector::<u32>::new();
    p.ok = check_recursion(p, &irkeep, -1, &mut comp) && p.ok;
    stage_ms(tstat, &mut tp0, "phase recursion");
    // Flush deferred asserts and constants before proving so `ce_sites` records are complete.
    let cirf = p.cir as *mut iri::Interp;
    let bm = if cirf != null {
        let c = unsafe &mut *cirf;
        let m = c.body_mark();
        let pv = p as *mut loader::Package;
        c.all_typed = true;
        c.flush_asserts(flush_assert_err, pv);
        m
    } else {
        iri::BodyMark {}
    };
    if cirf != null {
        let pv = p as *mut loader::Package;
        flush_inst_asserts(p);
        unsafe (*cirf).flush_consts(flush_const_err, pv);
    }
    if irkeep.kept.len() != 0 && stdlib::getenv("SC_LIR_EVAL") == null {
        p.release_bodies_early();
    }
    Global::trim();
    let mut shared_caps = cap::CaptureStore::new();
    if irkeep.kept.len() != 0 {
        shared_caps.build(p, &irkeep);
        p.cap_store = &shared_caps;
    }
    defer {
        p.cap_store = null;
    }
    if (p.cg & bman::CG_NO_PROVE) == 0 {
        let mut facts = Vector::<u64>::new();
        let groot = p.gen_root.clone();
        let shp = tuc::shapes_early(p, &groot);
        p.ok = prove_cached(p, &irkeep, &comp, target, tstat, &mut facts, &shp, ws_cfg) && p.ok;
        for j in 0..facts.len() {
            let o = irkeep.kept.at((facts[j] >> 32) as usize).owner;
            let key = o.module as u64 << 32 | o.node as u64;
            let h = ch::splitmix(key ^ (facts[j] & 0xFFFFFFFFu64) << 32 ^ 0x2545F4914F6CDD1Du64);
            let s = p.prove_fd.get(&key).map(|x: &u64| *x).unwrap_or(0);
            p.prove_fd.insert(key, s.wrapping_add(h));
        }
        let (n_chk, n_bin, n_asrt, n_sw) = apply_proved_facts(&mut irkeep, &facts);
        if tstat {
            eprint("prove facts: {} bounds, {} binop, {} assert, {} switch\n", n_chk, n_bin, n_asrt, n_sw);
        }
        Global::trim();
        stage_ms(tstat, &mut tp0, "phase prove");
    }
    if ws_cfg != null && p.ok && (p.cg & bman::CG_NO_PROVE) == 0 && prv::any_contracts(p) {
        let omi_ws = prv::omi_set_of(p, &irkeep);
        let imp_ws = prv::impure_const_set(p, &irkeep);
        unsafe (*ws_cfg).prove_blob = wsim::pack_prove_blob(p, &irkeep, &omi_ws, &imp_ws);
    }
    skip_kept_contracts(p, &mut irkeep, p.pat_checks_run());
    if tstat {
        let (mut nr, mut nrl, mut nnn, mut nfr, mut nfrl, mut nff) = (0u32, 0u32, 0u32, 0u32, 0u32, 0u32);
        let mut raw_ts = Vector::<u8>::new();
        let mut scr_ts = irc::CoreBody::new(DefId { module: 0, node: NODE_NONE }, 0);
        for k in 0..irkeep.kept.len() {
            if !irkeep.kept.at(k).has_entry_facts() {
                continue;
            }
            let b = irkeep.body_or_unpack(k, &mut raw_ts, &mut scr_ts);
            nr += (b.entry_ranges.len() / 3) as u32;
            nrl += b.entry_rels.len() as u32;
            nnn += b.entry_nonnull.count_ones() as u32;
            nfr += (b.entry_field_ranges.len() / 3) as u32;
            nfrl += b.entry_field_rels.len() as u32;
            nff += b.field_facts.len() as u32;
        }
        eprint(
            "contract bridge: {} ranges, {} rels, {} nonnull, {} field_ranges, {} field_rels, {} field_facts\n",
            nr,
            nrl,
            nnn,
            nfr,
            nfrl,
            nff,
        );
    }
    if cirf != null {
        let rd = replace(unsafe &mut (*cirf).reads, null);
        check_always_panics(p, -1);
        let cir_r = unsafe &mut *cirf;
        cir_r.reads = rd;
        stage_ms(tstat, &mut tp0, "phase panics");
        if tstat {
            eprint(
                "interp bodies: {} lookups, {} kept hits, {} fresh lowerings ({} generic instances, {} not kept), {} boxes retained by the master engine\n",
                cir_r.st_lookups,
                cir_r.st_kept_hits,
                cir_r.st_fresh,
                cir_r.st_fresh_generic,
                cir_r.st_fresh_miss,
                cir_r.bodies.len(),
            );
        }
        cir_r.release_pass(bm);
    }
    for k in 0..irkeep.kept.len() {
        let o = irkeep.kept.at(k).owner;
        if p.ghost_fn(o) {
            *irkeep.kept.index_mut(k) = irl::KeptBody::empty(o.module, o.node);
        } else {
            let kb = irkeep.kept.index_mut(k);
            if let Some(bx) = &mut kb.body_box {
                let b = bx.deref_mut();
                if b.user_moves.capacity() != 0 {
                    b.user_moves = Vector::<u64>::new();
                }
                if b.tail_jumps.capacity() != 0 {
                    b.tail_jumps = Vector::<u32>::new();
                }
                if b.quants.capacity() != 0 {
                    b.quants = Vector::<irc::QuantSite>::new();
                }
            }
        }
    }
    Global::trim();
    if !p.ok || p.lint_warnings != 0 && unsafe diag::WARN_AS_ERROR {
        return 1;
    }
    bst::mark(bst::B_CHECKS);
    ts_phase("checks");
    stage_ms(tstat, &mut tp0, "phase lint+panics");
    let mut plan = TestPlan::new(n);
    if testing {
        test_plan_build(p, &mut plan);
        if !plan.ok {
            return 1;
        }
    }

    default_gen_root(p);
    let gr9 = String::from_str(&p.gen_root);
    let fresh_tree = !is_dir(&gr9);
    let root = gr9.as_str();
    let mut keep = Vector::<String>::new();
    let mut err = false;
    if p.native {
        mkdir_p(root);
    } else {
        let rt9 = write_super_rt(&gr9, (p.cg & bman::CG_RELAXED_ACQUIRE) != 0);
        err = rt9 < 0;
        keep.push(build_out_path(root, "super_rt", ".h"));
        if !err {
            sink_notify(sink, &mut co.pr, keep.at(0).as_str(), "", 0, rt9 != 0);
        }
    }
    ext_c_collect(p, &mut err, target);
    stage_ms(tstat, &mut tp0, "phase rt+ext");
    let live = compute_emit_live(p);
    stage_ms(tstat, &mut tp0, "phase live");
    let mut order = Vector::<ModuleId>::new();
    p.emit_order(&mut order);
    syntax_stats_report(p, "prepare");
    if p.cir != null {
        let cirp = unsafe &mut *(p.cir as *mut iri::Interp);
        cirp.call_memo.clear();
        cirp.item_memo.clear();
        cirp.ememo.clear();
        cirp.copy_kept = true;
        for m in 0..n {
            if !p.modules[m].has_ast {
                continue;
            }
            let a = p.module_ast_const(m as ModuleId);
            for i in 0..a.nodes.len() {
                let nd = a.at_const(i as NodeId);
                if nd.kind != NodeKind::NODE_CONST || nd.as_const_def().is_extern {
                    continue;
                }
                let v = nd.as_data.const_def.value;
                if v != NODE_NONE && !cirp.whole.contains(&(m as u64 << 32 | v as u64)) {
                    let _ = cirp.eval_const_in(m as ModuleId, i as NodeId);
                }
            }
        }
        cirp.copy_kept = false;
        cirp.keep_view_clear();
    }
    if istats {
        gitems::finalize(p);
    }
    bst::mark(bst::B_PREPARE);
    ts_phase("prepare");
    {
        let cirg = p.cir as *mut iri::Interp;
        if cirg != null {
            unsafe (*cirg).record_folds = true;
        }
    }
    stage_ms(tstat, &mut tp0, "phase mid");
    if p.native || lct::loaded(p) {
        native_header_facts(p);
        stage_ms(tstat, &mut tp0, "phase native facts");
    }
    lir_lines(p);
    if !ext::run_stage(ext::STAGE_BEFORE_EMISSION, p, null) {
        return 1;
    }
    let orep = if p.opt_report.len() != 0 {
        optr::Report::on()
    } else {
        optr::Report::off()
    };
    p.opt_rep = if orep.on {
        &orep
    } else {
        null
    };
    if p.ok && p.layout_report.len() != 0 && !layrep::write(p, &p.layout_report) {
        p.ok = false;
    }
    if p.ok && p.dts_out.len() != 0 && !wdts::write(p, &p.dts_out) {
        p.ok = false;
    }
    cemit_package_ws(p, testing, &plan, live.as_ptr(), target, &mut co, &mut irkeep, ws_cfg);
    syntax_done(p, testing, &wms, &mut co);
    lir_stage(p, &mut co);
    p.opt_rep = null;
    if p.ok && orep.on && !orep.write(&p.opt_report) {
        p.ok = false;
    }
    report_fold_errs(p);
    if !p.ok {
        err = true;
    }
    let deep = report_refusals(p, &mut co.refused, true);
    if deep {
        err = true;
    }
    if co.skips != 0 && !co.len_faults {
        let _ = report_refusals(p, &mut co.refused, false);
        if !deep {
            eprint("error: internal: the backend refused {} emissions\n", co.skips);
            if p.bootstrap {
                eprint(
                    "  = note: under --bootstrap-tags, a body that calls an intrinsic this compiler does not know cannot be emitted\n",
                );
            }
        }
        err = true;
    }
    if testing && stdlib::getenv("SC_LIR") != null && stdlib::getenv("SC_LIR_EVAL") != null {
        return pick(err, 1, 0);
    }
    let osink = pick(!err, sink, null);
    let wtree = !err || sink == null;
    let mut keep_mod = live;
    for m9 in 0..n {
        if co.asm_has[m9] {
            keep_mod.set(m9, true);
        }
    }
    let mut eoff = Vector::<u32>::new();
    eoff.resize_default(n + 2);
    for e9 in 0..co.edges.len() {
        let src9 = ((co.edges[e9] >> 32) as usize).min(n);
        assert(e9 == 0 || ((co.edges[e9 - 1] >> 32) as usize).min(n) <= src9, "cross-TU edges are grouped by source");
        eoff.set(src9 + 1, eoff[src9 + 1] + 1);
    }
    for s9 in 0..n + 1 {
        eoff.set(s9 + 1, eoff[s9 + 1] + eoff[s9]);
    }
    let mut stack9 = Vector::<usize>::with_capacity(n + 1);
    stack9.push(n);
    for m9 in 0..n {
        if *keep_mod.at(m9) {
            stack9.push(m9);
        }
    }
    while let Some(s9) = stack9.pop() {
        for e9 in eoff[s9] as usize..eoff[s9 + 1] as usize {
            let dst9 = (co.edges[e9] & 0xFFFFFFFFu64) as usize;
            if dst9 < n && !*keep_mod.at(dst9) && (co.unit[dst9] & U_TU) != 0 {
                keep_mod.set(dst9, true);
                stack9.push(dst9);
            }
        }
    }
    let mut lm = Vector::<ModuleId>::new();
    for oi in 0..n {
        let mi = order[oi];
        if (co.unit[mi as usize] & U_TU) == 0 {
            continue;
        }
        if !*keep_mod.at(mi as usize) {
            continue;
        }
        lm.push(mi);
    }
    let mut tsz = Vector::<u64>::with_capacity(n);
    let mut isz = Vector::<u64>::with_capacity(n);
    for q in 0..n {
        tsz.push(co.tus.at(q).len() as u64);
        let mut b9: u64 = 0;
        for k in 0..co.inst_chunks.at(q).len() {
            let i = co.inst_chunks.at(q)[k] as usize;
            b9 += co.ck_end[i] - co.ck_off[i];
        }
        isz.push(b9);
    }
    sort_big_first(&mut lm, &tsz);
    let mut iq = Vector::<ModuleId>::new();
    for q in 0..n {
        if (co.unit[q] & U_INST) != 0 {
            iq.push(q as ModuleId);
        }
    }
    sort_big_first(&mut iq, &isz);
    let mut nat_objs = Vector::<NatObj>::new();
    let mut nat_mod = Vector::<bool>::new();
    let mut nat_rec = Map::<String, u64>::new();
    let nat_rp = build_out_path(root, NAT_RECORD, "");
    let nat_kp = build_out_path(root, NAT_KEYS, "");
    let mut nat_prev = Map::<String, NatKey>::new();
    let mut nat_lines = Map::<String, String>::new();
    let mut nat_write = false;
    let mut nat_all = false;
    if co.lir.is_some() && !err {
        nat_rec = replace(&mut co.nat_rec, Map::<String, u64>::new());
        if let Some(l) = &mut co.lir {
            let mut why = String::new();
            if !nat::prepare(&mut l.pkg, p.build_target, p.arch, &mut why) {
                eprint("error: the native objects do not compile: {}\n", why.as_str());
                return 1;
            }
        }
        if let Some(l) = &mut co.lir {
            if co.tuc_path.len() != 0 {
                nat_prev = nat_keys(&nat_kp, root);
            }
            if !native_plan(
                p,
                l,
                &lm,
                &iq,
                root,
                &co.tuc_hit,
                &nat_rec,
                &nat_prev,
                co.tuc_path.len() != 0,
                &mut co.asm_text,
                &mut nat_mod,
                &mut nat_objs,
                0,
                0,
            ) {
                return 1;
            }
        }
        bst::mark_sub(bst::S_GENERATED);
        let isnat = &nat_mod;
        let mut lm2 = Vector::<ModuleId>::new();
        for k in 0..lm.len() {
            if !isnat[lm[k] as usize] {
                lm2.push(lm[k]);
            }
        }
        lm = lm2;
        let mut iq2 = Vector::<ModuleId>::new();
        for k in 0..iq.len() {
            if !isnat[iq[k] as usize] {
                iq2.push(iq[k]);
            }
        }
        iq = iq2;
        nat_all = lm.len() == 0 && iq.len() == 0;
        co.lir = None;
    }
    let tw0 = ticks_ms();
    let pub9 = co.pr.start();
    let mut csize = co.registry_c.len() + co.inst_c.len();
    for k in 0..lm.len() {
        csize += co.tus.at(lm[k] as usize).len();
    }
    let mut umax = UNITY_MAX as u64;
    let ue = stdlib::get_env("SC_UNITY_MAX");
    if ue.is_some() {
        umax = ue.unwrap().as_str().parse_u64().unwrap_or(umax);
    }
    let unity = csize as u64 <= umax && lm.len() + iq.len() + (co.registry_c.len() != 0) as usize > 1;
    let mut tu_pk = Vector::<u32>::new();
    let mut in_pk = Vector::<u32>::new();
    let mut reg_pk: u32 = 0;
    let npk = pack_plan(
        p,
        &co,
        &lm,
        &iq,
        &tsz,
        &isz,
        unity,
        umax == 0,
        if p.native {
            0
        } else {
            packs_read(root)
        },
        &mut tu_pk,
        &mut in_pk,
        &mut reg_pk,
    );
    let mut man = String::new();
    man.push_str("super-c-manifest\t1\nshard-policy\t1\n");
    let mut shard_meta = shard_meta_text(p, &co);
    {
        let sm = shard_meta.as_str();
        let mut i: usize = 0;
        while i < sm.len() {
            let mut e = i;
            while e < sm.len() && sm.byte_at(e) != 10 {
                e += 1;
            }
            if i != 0 {
                man.push_str("shards\t");
                man.push_str(sm.slice(i, e));
                man.push_str("\n");
            }
            i = e + 1;
        }
    }
    if !unity && npk != 0 {
        shard_meta.format_into("packs\t{}\n", npk);
    }
    let mut fwd_units = npk as usize + (co.registry_c.len() != 0 && reg_pk == 0) as usize;
    for k in 0..lm.len() {
        fwd_units += pick(tu_pk[lm[k] as usize] == 0, co.tu_heads.at(lm[k] as usize).len(), 0);
    }
    for k in 0..iq.len() {
        fwd_units += pick(in_pk[iq[k] as usize] == 0, co.inst_heads.at(iq[k] as usize).len(), 0);
    }
    let pch = !unity && fwd_units >= PCH_UNITS;
    if pch {
        shard_meta.push_str("pch\t1\n");
    }
    man.format_into("cfg\t{}\t{}\t{}\n", target, p.opt, p.debug_info as u32);
    let mut members = Vector::<String>::new();
    if wtree && !p.native {
        let mut hps = Vector::<String>::new();
        let mut hts = Vector::<usize>::new();
        let mut hls = Vector::<usize>::new();
        let mut hos = Vector::<u32>::new();
        hps.push(build_out_path(root, "__sc_fwd", ".h"));
        hts.push(co.fwd_h.as_str().ptr() as usize);
        hls.push(co.fwd_h.len());
        hos.push(0xFFFF);
        for d in 0..co.defs_h.len() {
            if co.defs_h.at(d).len() == 0 {
                continue;
            }
            let mut hp = String::from_str(root);
            hp.push_str("/__sc_t/");
            hp.push_string(co.defs_stem.at(d));
            hp.push_str(".h");
            hps.push(hp);
            hts.push(co.defs_h.at(d).as_str().ptr() as usize);
            hls.push(co.defs_h.at(d).len());
            hos.push(co.defs_own[d]);
        }
        for m in 0..n {
            if co.protos_h.at(m).len() == 0 {
                continue;
            }
            hps.push(build_out_path(root, &p.modules[m].path, ".h"));
            hts.push(co.protos_h.at(m).as_str().ptr() as usize);
            hls.push(co.protos_h.at(m).len());
            hos.push(m as u32);
        }
        let mut hrc = Vector::<i32>::new();
        publish_batch(&hps, &hts, &hls, &mut hrc, p.jobs, true);
        for i in 0..hps.len() {
            let ht = unsafe str::from_raw(hts[i] as *const u8, hls[i]);
            let mut hp = replace(hps.index_mut(i), String::new());
            let rc = if hrc[i] < 0 {
                publish_file(&hp, ht)
            } else {
                hrc[i]
            };
            if rc < 0 {
                unsafe stdio::perror(hp.cstr());
                err = true;
                continue;
            }
            man_line(&mut man, "h", root, &hp, out_hash(ht), hos[i], 0, ht, "");
            sink_notify(osink, &mut co.pr, &hp, ht, pick(pch && i == 0, 2, 0), rc == 1);
            keep.push(hp);
        }
        let mut sg = ShardGroups::new();
        let mut sbody = String::new();
        let mut packs = Vector::<String>::new();
        for _k in 0..npk {
            packs.push(String::new());
        }
        for is_inst in [false, true] {
            let list = if is_inst {
                &iq
            } else {
                &lm
            };
            let kind = pick(is_inst, "i", "c");
            for k in 0..list.len() {
                let t = list[k] as usize;
                let nsh = if is_inst {
                    co.inst_heads.at(t).len()
                } else {
                    co.tu_heads.at(t).len()
                };
                sg.fill(
                    &co.ck_shard,
                    if is_inst {
                        co.inst_chunks.at(t)
                    } else {
                        co.tu_chunks.at(t)
                    },
                    nsh,
                );
                let pk = if is_inst {
                    in_pk[t]
                } else {
                    tu_pk[t]
                };
                let incs = if is_inst {
                    co.inst_incs.at(t).as_str()
                } else {
                    co.tu_incs.at(t).as_str()
                };
                for x in 0..nsh {
                    let mut stem = String::from_str(&p.modules[t].path);
                    if is_inst {
                        stem.push_str("__inst");
                    }
                    if x != 0 {
                        stem.push_str("__p");
                        stem.push_u64(x as u64);
                    }
                    let tail = if !is_inst && x == 0 {
                        co.tu_tail.at(t).as_str()
                    } else {
                        ""
                    };
                    if !shard_text(&co, t, x as u8, is_inst, tail, &sg, &mut sbody) {
                        continue;
                    }
                    let mut cp = build_out_path(root, &stem, ".c");
                    if publish_out(osink, &mut co.pr, &mut cp, &sbody, pick(pk != 0, 0, 1)) {
                        man_line(&mut man, kind, root, &cp, out_hash(&sbody), t as u32, x as u32, incs, "");
                        pack_join(&mut packs, &mut members, root, &cp, pk);
                        keep.push(cp);
                    } else {
                        err = true;
                    }
                }
            }
        }
        if co.registry_c.len() != 0 {
            let mut rp = build_out_path(root, "__sc_registry", ".c");
            if publish_out(osink, &mut co.pr, &mut rp, &co.registry_c, pick(reg_pk != 0, 0, 1)) {
                man_line(&mut man, "r", root, &rp, out_hash(&co.registry_c), 0xFFFF, 0, &co.registry_c, &co.reg_inputs);
                pack_join(&mut packs, &mut members, root, &rp, reg_pk);
                keep.push(rp);
            } else {
                err = true;
            }
        }
        for k in 0..npk as usize {
            let mut up = if unity {
                build_out_path(root, "__sc_unity", ".c")
            } else {
                build_out_path(root, format("__sc_pack{}", k).as_str(), ".c")
            };
            let mut ut = String::from_str(
                if unity {
                    "/* every unit of this program in one compile -- generated, do not edit */\n"
                } else {
                    "/* units of this program compiled as one: generated, do not edit */\n"
                },
            );
            ut.push_string(packs.at(k));
            if publish_out(osink, &mut co.pr, &mut up, &ut, 1) {
                man_line(&mut man, "u", root, &up, out_hash(&ut), 0xFFFF, 0, &ut, "");
                keep.push(up);
            } else {
                err = true;
            }
        }
    }
    let mut nat_paths = Vector::<String>::new();
    let mut rec_txt = String::new();
    let mut mem = lku::Mem::new();
    let memp: *mut lku::Mem = if sink != null {
        let o = unsafe (*sink).objs;
        if o != null {
            o
        } else {
            &mut mem
        }
    } else {
        &mut mem
    };
    if wtree {
        let mut ops = Vector::<String>::with_capacity(nat_objs.len());
        let mut ots = Vector::<usize>::new();
        let mut ols = Vector::<usize>::new();
        for k in 0..nat_objs.len() {
            let ob = nat_objs.at(k);
            let op = nat_obj_path(root, &p.modules[ob.m as usize].path, ob.own, ob.piece);
            if !ob.old && !ob.written {
                ots.push(ob.bytes.as_ptr() as usize);
                ols.push(ob.bytes.len());
            }
            ops.push(op);
        }
        let mut wps = Vector::<String>::with_capacity(ots.len());
        for k in 0..nat_objs.len() {
            if !nat_objs.at(k).old && !nat_objs.at(k).written {
                wps.push(ops.at(k).clone());
            }
        }
        let _ = fs::unlink(&nat_kp);
        let mut orc = Vector::<i32>::new();
        publish_batch(&wps, &ots, &ols, &mut orc, p.jobs, false);
        let mut w: usize = 0;
        for k in 0..nat_objs.len() {
            let ob = nat_objs.index_mut(k);
            let mut op = replace(ops.index_mut(k), String::new());
            if ob.old {
                sink_notify(osink, &mut co.pr, &op, "", 3, false);
                nat_paths.push(op.clone());
                if ob.bytes.len() != 0 {
                    unsafe (*memp).objs.insert(op.clone(), replace(&mut ob.bytes, Vector::<u8>::new()));
                }
                keep.push(op);
                continue;
            }
            let body = if ob.written {
                ""
            } else {
                unsafe str::from_raw(ob.bytes.as_ptr(), ob.bytes.len())
            };
            let rc = if ob.written {
                ob.pub_rc
            } else {
                let r = if orc[w] < 0 {
                    publish_file(&op, body)
                } else {
                    orc[w]
                };
                w += 1;
                r
            };
            if rc < 0 {
                unsafe stdio::perror(op.cstr());
                err = true;
                continue;
            }
            sink_notify(osink, &mut co.pr, &op, body, 3, rc == 1);
            nat_paths.push(op.clone());
            if ob.bytes.len() != 0 {
                unsafe (*memp).objs.insert(op.clone(), replace(&mut ob.bytes, Vector::<u8>::new()));
            }
            keep.push(op);
        }
        if nat_all && !err {
            let mut bytes = Vector::<u8>::new();
            let mut op = build_out_path(root, NAT_REGISTRY, ".o");
            if native_registry(p, &co.zst, &co.reg_inputs, co.has_ct, &mut bytes) && publish_out(
                osink,
                &mut co.pr,
                &mut op,
                unsafe str::from_raw(bytes.as_ptr(), bytes.len()),
                3,
            ) {
                nat_paths.push(op.clone());
                unsafe (*memp).objs.insert(op.clone(), bytes);
                keep.push(op);
            } else {
                err = true;
            }
        }
        if co.tuc_keys.len() != 0 && nat_mod.len() != 0 {
            let mut has = Vector::<u64>::new();
            has.resize_default(p.modules.len());
            for k in 0..nat_objs.len() {
                if nat_objs.at(k).own {
                    has.set(nat_objs.at(k).m as usize, has[nat_objs.at(k).m as usize] + 1);
                }
            }
            let base = nat_base(p);
            for m in 0..p.modules.len() {
                let fl = if has[m] != 0 {
                    has[m] - 1 << 1 | NAT_OBJ
                } else {
                    0
                };
                rec_txt.format_into("{} {}\n", (co.tuc_keys[m] ^ base) & ~NAT_FLAGS | fl, p.modules[m].path.as_str());
            }
        }
        if !err && rec_txt.len() != 0 {
            if write_file_atomic(&nat_rp, &rec_txt) {
                keep.push(nat_rp.clone());
            }
        } else {
            let _ = fs::unlink(&nat_rp);
        }
        if !err && co.tuc_path.len() != 0 {
            nat_write = true;
            for k in 0..nat_objs.len() {
                let ob = nat_objs.at(k);
                if ob.key != 0 {
                    let op = nat_obj_path(root, &p.modules[ob.m as usize].path, ob.own, ob.piece);
                    let ln = nat_key_line(ob.key, ob.chash, op.as_str().slice(root.len() + 1, op.len()));
                    nat_lines.insert(op, ln);
                }
            }
        }
    }
    if stdlib::getenv("SC_CEMIT_STATS") != null {
        eprint("cemit-stage write: {} ms\n", ticks_ms() - tw0);
        co.pr.stop(prb::P_PUBLISH, pub9);
        let mut rep9 = String::new();
        co.pr.report(&mut rep9);
        rep9.eprint();
    }
    // Publish `.tu_cache` atomically only after `.opt_cache` commits and emission finishes cleanly.
    let _ = co.oc_bg.join();
    if let Some(ok) = co.tuc_bg.join() {
        co.tuc_ok = ok;
    }
    if co.tuc_path.len() != 0 {
        let tmp = tmp_of(&co.tuc_path);
        if settle(&tmp, &co.tuc_path, !err && co.skips == 0 && co.tuc_ok) {
            keep.push(String::from_str(&co.tuc_path));
        }
    }
    if !err {
        manifest_publish(root, &man, &mut keep);
        let smp = build_out_path(root, "__sc_shards", "");
        if !p.native && write_file(&smp, &shard_meta) {
            keep.push(smp);
        }
    }
    if !err && !p.native && root.len() != 0 && co.ct_obj.len() != 0 {
        let op = build_out_path(root, CT_OBJ, "");
        if write_file_atomic_bytes(&op, &co.ct_obj) {
            keep.push(op);
        } else {
            eprintln("super-c: cannot write '{}'", op.as_str());
            err = true;
        }
    }
    if !err && !p.native && root.len() != 0 && !c_build_files(p, root, &members, &mut keep, target) {
        err = true;
    }
    if root.len() != 0 && !fresh_tree && wtree {
        prune_orphans(root, &keep);
    }
    if nat_write {
        write_nat_keys(&nat_kp, root, &nat_prev, &mut nat_lines);
    }
    let ws_saved = co.ws_saved;
    let mut ws_objs = Vector::<wsim::WsObjRec>::new();
    if ws_saved && nat_all && !err && root.len() != 0 {
        ws_objs.reserve(nat_objs.len() + 1);
        for k in 0..nat_objs.len() {
            let ob = nat_objs.at(k);
            let op = nat_obj_path(root, &p.modules[ob.m as usize].path, ob.own, ob.piece);
            let rel = if op.len() > root.len() + 1 {
                String::from_str(op.as_str().slice(root.len() + 1, op.len()))
            } else {
                op
            };
            ws_objs.push(wsim::make_obj_rec(root, rel, ob.m, ob.own, ob.piece, ob.chash));
        }
        let rop = build_out_path(root, NAT_REGISTRY, ".o");
        let rrel = if rop.len() > root.len() + 1 {
            String::from_str(rop.as_str().slice(root.len() + 1, rop.len()))
        } else {
            rop
        };
        ws_objs.push(wsim::make_obj_rec(root, rrel, 0xFFFFFFFFu32, false, 0, 0));
    }
    let ws_skips = co.skips;
    let mut opr = replace(&mut co.pr, prb::Probe::new(false, false));
    let _oc_bg = replace(&mut co.oc_bg, tuc::BgFlush::none());
    co = CemitOut::new(0);
    syntax_stats_report(p, "emit");
    let mut rc: i32 = err as i32;
    if testing && !err {
        if plan.cases.len() == 0 {
            unsafe stdio::fputs("super-c: no '@test' functions found\n".ptr() as *const char, stdio::stderr());
            rc = 1;
        } else {
            let mut op = build_out_path(root, "__test_main", ".o");
            let mut bytes = Vector::<u8>::new();
            if native_test_main(p, &plan, &mut bytes) && publish_out(
                sink,
                &mut opr,
                &mut op,
                unsafe str::from_raw(bytes.as_ptr(), bytes.len()),
                3,
            ) {
                nat_paths.push(op.clone());
                unsafe (*memp).objs.insert(op.clone(), bytes);
                keep.push(op);
                if sink == null {
                    rc = native_link_and_run(p, topts, &nat_paths, out_bin, target, memp);
                }
            } else {
                rc = 1;
            }
        }
    } else if out_bin.len() != 0 {
        if !err {
            rc = native_link_and_run(p, null, &nat_paths, out_bin, target, memp);
        }
    }
    p.unit_files = 0;
    for i in 0..keep.len() {
        p.unit_files += (keep.at(i).as_str().ends_with(".c") || keep.at(i).as_str().ends_with(".o")) as u64;
    }
    if ws_cfg != null {
        if ws_saved && nat_all && !err && ws_skips == 0 && wsim::publish_objs(
            root,
            unsafe (*ws_cfg).key,
            unsafe (*ws_cfg).nonce,
            p.unit_files,
            &ws_objs,
        ) {
            wsim::settle(root, true);
        } else {
            wsim::settle(root, false);
        }
    } else if root.len() != 0 && (stdlib::getenv("SC_NO_CACHE") != null || stdlib::getenv("SC_NO_TU_CACHE") != null || stdlib::getenv(
        "SC_NO_EMIT_CACHE",
    ) != null) {
        wsim::remove_all(root);
    }
    if istats {
        gitems::report(p, ITEM_TASK_NS);
    }
    let _ = facts_verify(p, &wms, "codegen");
    core_ir_report();
    return rc;
}

const ITEM_TASK_NS: u64 = 1000;
