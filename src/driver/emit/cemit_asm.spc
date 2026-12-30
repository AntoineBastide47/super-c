// C TU and instance shard assembly (`cemit_assemble`, `native_assemble`), forward-decl and
// cross-TU header scanners (`FwdDecls`, `DefSet`, `XDecls`, `Segs`), and shard policy.
import driver::emit::core as *;
import ast::ast as *;
import module::loader as loader;
import target::table as tgt;
import std::parallel::sync as psync;
import ir::layout as lay;
import emit::cemit as cbe;
import lir::chash as ch;
import emit::mangle as mbe;
import emit::tu as tbe;
import driver::util as *;
import driver::extc as *;
import driver::test as *;
import build_system::ext as ext;

fn struct_def_names(text: str, out: &mut Set<u64>) {
    let n = text.len();
    let mut i: usize = 0;
    while i + 7 <= n {
        if text.byte_at(i) == b's' && text.slice(i, i + 7) == "struct " {
            let mut j = i + 7;
            let s0 = j;
            while j < n {
                let c = text.byte_at(j);
                let idc = c >= b'a' && c <= b'z' || c >= b'A' && c <= b'Z' || c >= b'0' && c <= b'9' || c == b'_';
                if !idc {
                    break;
                }
                j += 1;
            }
            if j > s0 && j + 2 <= n && text.byte_at(j) == b' ' && text.byte_at(j + 1) == b'{' {
                out.insert(fnv(text.slice(s0, j)));
            }
            i = j;
        } else {
            i += 1;
        }
    }
}

const fn struct_def_hit(defined: &Set<u64>, nm: str) bool {
    return defined.contains(&fnv(nm));
}

// CSR index mapping each module to its packed generic instantiation record keys in `rec`.
struct InstRecs {
    pub(package) off: Vector<u32>,
    pub(package) rec: Vector<u64>,
}

fn inst_recs(p: &loader::Package) InstRecs {
    let n = p.modules.len();
    let mut r = InstRecs { off: Vector::<u32>::new(), rec: Vector::<u64>::new() };
    r.off.resize_default(n + 1);
    for pass in 0..2 {
        for om in 0..n {
            if !p.modules[om].has_ast {
                continue;
            }
            let a = p.modules[om].ast.get_ref();
            for ii in 0..a.ninstances() {
                let d = a.used_instance(ii).module as usize;
                if d != om && (a.gt.p == null || (a.used_inst[ii] & TYPE_PROV) != 0) {
                    continue;
                }
                if pass == 0 {
                    r.off.set(d, r.off[d] + 1);
                } else {
                    r.off.set(d, r.off[d] - 1);
                    r.rec.set(r.off[d] as usize, om as u64 << 32 | ii as u64);
                }
            }
        }
        if pass == 0 {
            for d in 1..n + 1 {
                r.off.set(d, r.off[d] + r.off[d - 1]);
            }
            r.rec.resize_default(r.off[n] as usize);
        }
    }
    return r;
}

fn cemit_layout_asserts(
    p: &mut loader::Package,
    cem: &mut cbe::CEmit,
    m: ModuleId,
    recs: &InstRecs,
    defined: &Set<u64>,
    ds: &DefSet,
    lay: &mut Vector<String>,
    out: &mut String,
) {
    let mut svc = lay::Svc::new(p);
    let mut decls = Vector::<NodeId>::new();
    let mut exts = Vector::<NodeId>::new();
    {
        let a = p.module_ast_const(m);
        let items = a.at_const(a.root).as_data.program.items;
        for i in 0..items.len {
            let nid = a.list(items)[i as usize];
            let nk = a.at_const(nid).kind;
            if nk == NodeKind::NODE_EXTERN_BLOCK {
                let inner = a.at_const(nid).as_data.extern_block.items;
                for j in 0..inner.len {
                    let iid = a.list(inner)[j as usize];
                    if a.at_const(iid).kind == NodeKind::NODE_ENUM {
                        decls.push(iid);
                        exts.push(iid);
                    }
                }
                continue;
            }
            if nk != NodeKind::NODE_STRUCT && nk != NodeKind::NODE_ENUM {
                continue;
            }
            if a.ext(nid).aggregate.generics.len != 0 {
                continue;
            }
            if nk == NodeKind::NODE_ENUM && !a.enum_has_payload(nid) {
                continue;
            }
            decls.push(nid);
        }
    }
    let mut any = false;
    for i in 0..decls.len() {
        let nid = decls[i];
        let nk = p.module_ast_const(m).at_const(nid).kind;
        let tkind = pick(nk == NodeKind::NODE_ENUM, TypeKind::TYPE_ENUM, TypeKind::TYPE_STRUCT);
        let t = p.modules[m as usize].ast.get_mut().intern_type(
            Ty { kind: tkind, module: m, as_data: TyAs { decl: nid } },
        );
        let lo = svc.layout(m, t);
        if !lo.ok {
            continue;
        }
        let mut nm = String::new();
        if !cem.mg.ctype(m, t, "", &mut nm) {
            continue;
        }
        let mut is_ext = false;
        for j in 0..exts.len() {
            if exts[j] == nid {
                is_ext = true;
                break;
            }
        }
        if !is_ext {
            if !struct_def_hit(defined, &nm) {
                continue;
            }
        }
        if is_ext {
            push_layout_assert(out, &nm, lo.size, lo.align);
            any = true;
        } else {
            push_layout_assert(lay.index_mut((*ds.idx.get(&nkey(fnv(&nm))).unwrap()) as usize), &nm, lo.size, lo.align);
        }
    }
    {
        let r0 = recs.off[m as usize] as usize;
        let r1 = recs.off[m as usize + 1] as usize;
        let mut tids = Vector::<TypeId>::with_capacity(r1 - r0);
        for k in r0..r1 {
            let it = *p.modules[(recs.rec[k] >> 32) as usize].ast.get_ref().used_instance(
                (recs.rec[k] & 0xFFFFFFFF) as usize,
            );
            tids.push(
                p.modules[m as usize].ast.get_mut().intern_instance(it.module, it.decl, it.args[0..it.n as usize]),
            );
        }
        tids.sort();
        tids.dedup();
        for ii in 0..tids.len() {
            let t = tids[ii];
            let lo = svc.layout(m, t);
            if !lo.ok {
                continue;
            }
            let mut nm = String::new();
            if !cem.mg.ctype(m, t, "", &mut nm) {
                continue;
            }
            if !struct_def_hit(defined, &nm) {
                continue;
            }
            push_layout_assert(lay.index_mut((*ds.idx.get(&nkey(fnv(&nm))).unwrap()) as usize), &nm, lo.size, lo.align);
        }
    }
    if any {
        out.push_str("\n");
    }
    svc.free();
}

fn push_layout_assert(out: &mut String, nm: str, size: u64, align: u64) {
    out.push_str("_Static_assert(sizeof(");
    out.push_str(nm);
    out.push_str(") == ");
    out.push_u64(size);
    out.push_str(" && _Alignof(");
    out.push_str(nm);
    out.push_str(") == ");
    out.push_u64(align);
    out.push_str(", \"super-c layout model mismatch: ");
    out.push_str(nm);
    out.push_str("\");\n");
}

fn simd_level_fn(p: &loader::Package, out: &mut String) {
    if p.simd_levels.len() == 0 || !p.names_vectors() || !p.levels_plan_vectors() {
        return;
    }
    out.push_str("void sc_cpu_words(uint64_t __out[2]);\n");
    out.format_into(
        "static __attribute__((noinline, cold, unused)) unsigned __sc_simd_lvl_init(void) {{\n  const char *__e = getenv(\"SC_SIMD_LEVEL\");\n  if (__e != 0 && *__e >= '0' && *__e <= '9') {{\n    unsigned __k = (unsigned)(*__e - '0');\n    return __k < {} ? __k : {};\n  }}\n  uint64_t __w[2];\n  sc_cpu_words(__w);\n",
        p.simd_levels.len(),
        p.simd_levels.len(),
    );
    let mut k = p.simd_levels.len();
    while k > 0 {
        let w = p.simd_levels[k - 1].w;
        out.format_into(
            "  if ((__w[0] & {}ULL) == {}ULL && (__w[1] & {}ULL) == {}ULL) return {};\n",
            w[0],
            w[0],
            w[1],
            w[1],
            k,
        );
        k -= 1;
    }
    out.push_str("  return 0;\n}\n");
    out.push_str(
        "static inline __attribute__((unused)) unsigned __sc_simd_lvl(void) {\n  static unsigned char __lv = 0xFF;\n  unsigned __v = __atomic_load_n(&__lv, __ATOMIC_RELAXED);\n  if (__builtin_expect(__v == 0xFF, 0)) {\n    __v = __sc_simd_lvl_init();\n    __atomic_store_n(&__lv, (unsigned char)__v, __ATOMIC_RELAXED);\n  }\n  return __v;\n}\n",
    );
}

pub(module) fn parallel_shutdown_mask(p: &loader::Package, live: *const bool) u32 {
    let mut mask: u32 = 0;
    let mi = p.find("std::parallel::io");
    if mi >= 0 && module_emits(p, live, mi as usize) {
        mask |= 1;
    }
    let mb = p.find("std::parallel::blocking");
    if mb >= 0 && module_emits(p, live, mb as usize) {
        mask |= 2;
    }
    let mr = p.find("std::parallel::runtime");
    if mr >= 0 && module_emits(p, live, mr as usize) {
        mask |= 4;
    }
    return mask;
}

pub(module) fn native_assemble(
    p: &loader::Package,
    cem: &mut cbe::CEmit,
    acc: &SeedAcc,
    cdefs: &Segs,
    sdefs: &Segs,
    reg_names: &Vector<String>,
    testing: bool,
    main_shut: u32,
    o: &mut CemitOut,
) {
    let n = p.modules.len();
    for i in 0..acc.ch.chunk_mod.len() {
        if acc.ch.chunk_mod[i] == 65534 {
            o.unit[acc.ch.chunk_own[i] as usize] |= U_INST;
        } else {
            o.unit[acc.ch.chunk_mod[i] as usize] |= U_TU;
        }
    }
    let mut pe: u32 = 0;
    for i in 0..cem.sh_blk_k.len() {
        if cem.sh_blk_e[i] != pe {
            o.unit[(cem.sh_blk_k[i] >> 32) as usize] |= U_INST;
        }
        pe = cem.sh_blk_e[i];
    }
    for i in 0..cdefs.end.len() {
        o.unit[cdefs.own[i] as usize] |= U_INST;
    }
    for i in 0..sdefs.end.len() {
        o.unit[sdefs.own[i] as usize] |= U_INST;
    }
    pe = 0;
    for i in 0..cem.sh_dyt_k.len() {
        if cem.sh_dyt_e[i] != pe {
            o.unit[cem.dyt_own[i] as usize] |= U_INST;
        }
        pe = cem.sh_dyt_e[i];
        if let Some(l) = &mut cem.lir {
            l.claim_data(cem.dyt_sym.at(i).as_str(), cem.dyt_own[i]);
        }
    }
    for t in 0..n {
        if module_has_asm(p, t) {
            o.unit[t] |= U_TU;
        }
    }
    if acc.have_main && !testing {
        let mm = acc.main_mod as usize;
        if acc.main_argv {
            cem.mg.mark_ctx = mm as i64;
            let g9 = p.prelude_lookup("Global", true);
            let s9 = p.prelude_lookup("str", true);
            let v9 = p.prelude_lookup("Vector", true);
            cem.mg.mark_used(g9.mid);
            cem.mg.mark_used(g9.mid | 0x8000);
            cem.mg.mark_used(s9.mid);
            cem.mg.mark_used(s9.mid | 0x8000);
            cem.mg.mark_used(v9.mid | 0x8000);
        }
        o.unit[mm] |= U_TU;
        cem.lir_main_wrapper(mm as ModuleId, acc.main_argv, main_shut);
        cem.lir_claim(mm as u32, "the C `main`", false);
    }
    let mut zi = cem.sent_seen.iter();
    while let Some(a) = zi.next() {
        o.zst.push(*a);
    }
    o.zst.sort();
    let mut ord = Vector::<KeyIdx>::with_capacity(reg_names.len());
    for i in 0..reg_names.len() {
        ord.push(KeyIdx { key: reg_names[i].as_str(), idx: i as u32 });
    }
    ord.sort_by(key_idx_cmp);
    for k in 0..ord.len() {
        if k != 0 {
            o.reg_inputs.push_str(" ");
        }
        o.reg_inputs.push_str(ord[k].key);
    }
}

pub(module) fn cemit_assemble(
    p: &mut loader::Package,
    cem: &mut cbe::CEmit,
    em: &mut tbe::TuEmit,
    acc: &mut SeedAcc,
    ext_incs: &String,
    gated_incs: &String,
    xhdrs: &Vector<XHdr>,
    si_names: &Vector<String>,
    si_defs: &Vector<String>,
    si_packs: &mut Vector<mbe::WrapReq>,
    macros_out: &String,
    cdefs: &Segs,
    sdefs: &Segs,
    tdecl: &Segs,
    reg_names: &Vector<String>,
    reg_decls: &Vector<String>,
    vis9: str,
    testing: bool,
    main_shut: u32,
    o: &mut CemitOut,
) {
    let n = p.modules.len();
    let mut prev_tus = Vector::<u32>::new();
    let mut prev_insts = Vector::<u32>::new();
    shard_meta_read(&p.gen_root, p, &mut prev_tus, &mut prev_insts);
    let ps = acc.protos.as_str();
    let mut poff = Vector::<u64>::new();
    {
        let mut c0: usize = 0;
        for _i in 0..acc.ch.chunk_mod.len() {
            poff.push(c0 as u64);
            while c0 < ps.len() && ps.byte_at(c0) != 10 {
                c0 += 1;
            }
            if c0 < ps.len() {
                c0 += 1;
            }
        }
        poff.push(c0 as u64);
    }
    for src_em in [false, true] {
        let mut ri: usize = 0;
        while ri < if src_em {
            em.mg.agg_reqs.len()
        } else {
            cem.mg.agg_reqs.len()
        } {
            let (pm, it, ns) = if src_em {
                let r = em.mg.agg_reqs.at(ri);
                (r.pm, r.it, r.subs.len())
            } else {
                let r = cem.mg.agg_reqs.at(ri);
                (r.pm, r.it, r.subs.len())
            };
            for si in 0..ns {
                let sb = if src_em {
                    *em.mg.agg_reqs.at(ri).subs.at(si)
                } else {
                    *cem.mg.agg_reqs.at(ri).subs.at(si)
                };
                em.mg.push_msub(sb);
            }
            let _ = em.emit_agg_inst(pm, it);
            em.mg.pop_subs(ns);
            ri += 1;
        }
    }
    o.skips += em.refused;
    let mut ds = DefSet::new();
    let mut fd = FwdDecls::new();
    let nx = xhdrs.len() as u32;
    for i in 0..xhdrs.len() {
        let mut nm = String::from_str("__scx");
        let mut w: usize = 1000;
        while w > 1 && i < w {
            nm.push_str("0");
            w /= 10;
        }
        nm.push_u64(i as u64);
        let mut body = xhdrs[i].defs.clone();
        body.push_string(&xhdrs[i].checks);
        let d = ds.add(&nm, &body, p.core_module);
        assert(d == i as u32, "the extern headers are the first definition headers");
        for k in 0..xhdrs[i].names.len() {
            fd.add_header(&xhdrs[i].names[k], d);
        }
    }
    let mut ws = Vector::<mbe::WrapReq>::new();
    {
        let mut seen = Set::<u64>::new();
        wrap_collect(&mut em.mg.wrap_reqs, &mut seen, &mut ws);
        wrap_collect(&mut cem.mg.wrap_reqs, &mut seen, &mut ws);
    }
    ws.sort_by(wrap_req_cmp);
    let mut wfirst = Map::<u64, u32>::new();
    for j in 0..ws.len() {
        let k = nkey(fnv(&ws[j].elem));
        if !wfirst.contains_key(&k) {
            wfirst.insert(k, j as u32);
        }
    }
    let mut wplaced = Vector::<bool>::new();
    wplaced.resize_default(ws.len());
    let nck = em.chunk_off.len();
    for i in 0..nck {
        let a = em.chunk_off[i] as usize;
        let b = if i + 1 < nck {
            em.chunk_off[i + 1] as usize
        } else {
            em.out.len()
        };
        let body = em.out.as_str().slice(a, b);
        let nm = em.chunk_name.as_str().slice(
            cap_pe(&em.chunk_name_end, i as u32) as usize,
            em.chunk_name_end[i] as usize,
        );
        let w0 = switch wfirst.get(&nkey(fnv(nm))) {
            Some(v) => (*v) as usize,
            None => ws.len(),
        };
        let mut w1 = w0;
        while w1 < ws.len() && ws[w1].elem.as_str() == nm {
            w1 += 1;
        }
        let d = if w0 == w1 {
            ds.add(nm, body, em.chunk_own[i])
        } else {
            let mut wt = String::new();
            for j in w0..w1 {
                wrap_typedef(struct_def_name(&ws[j].body), &mut wt);
            }
            wt.push_str(body);
            for j in w0..w1 {
                wt.push_string(&ws[j].body);
            }
            ds.add(nm, &wt, em.chunk_own[i])
        };
        for j in w0..w1 {
            let mut line = String::new();
            let wn = struct_def_name(&ws[j].body);
            wrap_typedef(wn, &mut line);
            fd.add(wn, &line, d);
            wplaced.set(j, true);
        }
        if em.chunk_enum[i] {
            fd.add(nm, body, d);
        }
        if nm == "str" {
            ds.body.txt.push_str(
                "static inline bool __sc_str_eq(str a, str b) { return a.len == b.len && (a.len == 0 || memcmp(a.ptr, b.ptr, a.len) == 0); }\n",
            );
            ds.body.end.set(d as usize, ds.body.txt.len() as u32);
        }
    }
    for bi in 0..acc.env_bodies.len() {
        if !em.env_done(*acc.env_names.at(bi)) {
            em.mark_env_done(*acc.env_names.at(bi));
            let body = acc.env_bodies.at(bi).as_str();
            let _ = ds.add(struct_def_name(body), body, acc.env_own[bi]);
        }
    }
    for j in 0..ws.len() {
        if !wplaced[j] {
            let mut line = String::new();
            let wn = struct_def_name(&ws[j].body);
            wrap_typedef(wn, &mut line);
            fd.add(wn, &line, ANY_HOME);
        }
    }
    let mut lp0 = 0xFFFFFFFFFFFFFFFFu64 as usize;
    {
        let mut pks = Vector::<mbe::WrapReq>::new();
        let mut seen = Set::<u64>::new();
        wrap_collect(&mut em.mg.pack_reqs, &mut seen, &mut pks);
        wrap_collect(&mut cem.mg.pack_reqs, &mut seen, &mut pks);
        pks.sort_by(wrap_req_cmp);
        let np = pks.len();
        let mut spk = Vector::<mbe::WrapReq>::new();
        wrap_collect(si_packs, &mut seen, &mut spk);
        spk.sort_by(wrap_req_cmp);
        for j in 0..spk.len() {
            pks.push(replace(spk.index_mut(j), mbe::WrapReq { h: 0, elem: String::new(), body: String::new() }));
        }
        for j in 0..pks.len() {
            let d = ds.add(&pks[j].elem, &pks[j].body, p.core_module);
            if j == np {
                lp0 = d as usize;
            }
            let mut line = String::new();
            wrap_typedef(&pks[j].elem, &mut line);
            fd.add(&pks[j].elem, &line, d);
        }
    }
    let si0 = ds.key.len();
    for i in 0..si_names.len() {
        let def = si_defs.at(i).as_str();
        let mut body = gated_incs.clone();
        body.push_str(def);
        let d = ds.add(si_names.at(i).as_str(), &body, p.core_module);
        let mut line = String::from_str(def.slice(0, def.find("{") as usize).trim_end());
        line.push_str(";\n");
        fd.add(si_names.at(i).as_str(), &line, d);
    }
    for j in 0..cem.stat_items.len() {
        if p.modules[cem.stat_items.at(j).def.module as usize].backend {
            let sl = cem.stat_decls.as_str().slice(cap_pe(&cem.stat_end, j as u32) as usize, cem.stat_end[j] as usize);
            fd.add(&cem.stat_items.at(j).sym, sl, ANY_HOME);
        }
    }
    let nd = ds.key.len();
    let mut def_used = Vector::<u8>::new();
    def_used.resize_default(nd);
    ds.stems();
    let mut tf = Vector::<u32>::with_capacity(nd);
    tf.resize_default(nd);
    for pass in 0..2 {
        let src = if pass == 0 {
            em.fwd2.as_str()
        } else {
            cem.env_fwd.as_str()
        };
        let mut a: usize = 0;
        while a < src.len() {
            let mut b = a;
            while src.byte_at(b) != 10 {
                b += 1;
            }
            let line = src.slice(a, b + 1);
            let name = typedef_name(line);
            let home = switch ds.idx.get(&nkey(fnv(name))) {
                Some(v) => *v,
                None => ANY_HOME,
            };
            if fd.add(name, line, home) && home != ANY_HOME {
                tf.set(home as usize, fd.seg.end.len() as u32);
            }
            a = b + 1;
        }
    }
    let mut incd = Vector::<u8>::new();
    incd.resize_default(nd);
    let mut needp = Vector::<Vector<u32>>::with_capacity(n);
    needp.resize_default(n);
    for i in 0..cem.hdr_k.len() {
        let own = cem.hdr_k[i] as usize;
        let k = nkey(cem.hdr_h[i]);
        switch ds.idx.get(&k) {
            Some(d) => needp.index_mut(own).push(*d),
            None => {},
        }
    }
    let mut ph = Vector::<String>::with_capacity(n);
    for _i in 0..n {
        ph.push(String::new());
    }
    let mut fwd_aux = String::new();
    {
        let mut pe: u32 = 0;
        for i in 0..cem.sh_aux_k.len() {
            let e = cem.sh_aux_e[i];
            let text = cem.aux.as_str().slice(pe as usize, e as usize);
            if cem.aux_own[i] == 0xFFFF as ModuleId {
                fwd_aux.push_str(text);
            } else {
                ph.index_mut(cem.aux_own[i] as usize).push_str(text);
            }
            pe = e;
        }
    }
    for i in 0..acc.ch.chunk_mod.len() {
        let pl = ps.slice(poff[i] as usize, poff[i + 1] as usize);
        if !(pl.len() >= 7 && pl.slice(0, 7) == "static ") {
            ph.index_mut(acc.ch.chunk_own[i] as usize).push_str(pl);
        }
    }
    for j in 0..cem.stat_items.len() {
        let sl = cem.stat_decls.as_str().slice(cap_pe(&cem.stat_end, j as u32) as usize, cem.stat_end[j] as usize);
        ph.index_mut(emit_owner(p, cem.stat_items.at(j).def.module) as usize).push_str(sl);
    }
    for i in 0..tdecl.end.len() {
        ph.index_mut(tdecl.own[i] as usize).push_str(tdecl.at(i));
    }
    let mut xd = XDecls::new();
    for i in 0..xhdrs.len() {
        for k in 0..xhdrs[i].names.len() {
            xd.add_header(&xhdrs[i].names[k], i as u32);
        }
    }
    for m in 0..n {
        xd.add_all(&ph[m], &fd);
    }
    {
        let mut protos = String::new();
        let mut xp = String::new();
        let mut deps = Vector::<u32>::new();
        split_protos(&cem.extern_protos, &mut fd, &mut incd, &mut deps, &mut protos, &mut xp);
        if cem.blk_protos.len() != 0 {
            protos.push_str("void __sc_blocking_run(void (*__r)(void *), void *__e);\n");
        }
        split_protos(&cem.blk_protos, &mut fd, &mut incd, &mut deps, &mut protos, &mut xp);
        xd.add_all(&xp, &fd);
        let mut rest = String::new();
        rest.reserve(
            cem.dyn_defs.len() + macros_out.len() + fwd_aux.len() + protos.len() + cem.dyn_decls.len() + cem.sent_decls.len(),
        );
        rest.push_string(&cem.dyn_defs);
        rest.push_string(macros_out);
        rest.push_string(&fwd_aux);
        rest.push_string(&protos);
        rest.push_string(&cem.dyn_decls);
        rest.push_string(&cem.sent_decls);
        let mut fh = String::from_str(
            "#ifndef SC_CEMIT_FWD_H\n#define SC_CEMIT_FWD_H\n#include \"super_rt.h\"\n#include <math.h>\n#include <pthread.h>\ntypedef struct { const uint8_t *ptr; size_t len; } SCslice;\ninline void *__sc_wrap(const void *p) { return (void *)p; }\n#pragma GCC diagnostic ignored \"-Wunused-but-set-variable\"\n#pragma GCC diagnostic ignored \"-Wunused-variable\"\n#pragma GCC diagnostic ignored \"-Wunused-function\"\n#pragma GCC diagnostic ignored \"-Wunused-parameter\"\n#pragma GCC diagnostic ignored \"-Wunused-label\"\n",
        );
        fh.push_string(ext_incs);
        fh.push_string(&cem.dyn_pairs);
        deps.clear();
        fd.scan_def(ext_incs.as_str(), NO_HOME, 0, &mut incd, &mut deps);
        fd.scan_def(&rest, NO_HOME, 0, &mut incd, &mut deps);
        ds.sort_by_stem(&mut deps);
        for k in 0..deps.len() {
            if deps[k] < nx {
                def_inc(0, &ds.stem[deps[k] as usize], &mut fh);
            }
            incd.set(deps[k] as usize, 0);
        }
        simd_level_fn(p, &mut fh);
        fd.copy(&rest, NO_HOME, &incd, &mut fh);
        fh.push_string(&rest);
        fh.push_str("#endif\n");
        o.fwd_h = fh;
    }
    for i in 0..acc.ch.chunk_mod.len() {
        o.ck_off.push(acc.ch.chunk_off[i] as u32);
        o.ck_end.push(acc.ch.chunk_end[i] as u32);
        o.ck_shard.push(0);
        if acc.ch.chunk_mod[i] == 65534 {
            o.inst_chunks.index_mut(acc.ch.chunk_own[i] as usize).push(i as u32);
        } else {
            o.tu_chunks.index_mut(acc.ch.chunk_mod[i] as usize).push(i as u32);
        }
    }
    for m in 0..n {
        let has_tu = o.tu_chunks[m].len() != 0 || acc.have_main && !testing && m as u64 == acc.main_mod;
        if ph[m].len() == 0 && !has_tu {
            continue;
        }
        let path = p.modules[m].path.as_str();
        let d = mod_depth(path);
        let mut t = String::new();
        t.reserve(ph[m].len() + 256);
        hdr_open("SC_P_", path, &mut t);
        inc_line(d, "__sc_fwd", ".h", &mut t);
        let np = needp.index_mut(m);
        np.sort();
        np.dedup();
        for k in 0..np.len() {
            incd.set(np[k] as usize, 1);
        }
        fd.scan_def(&ph[m], NO_HOME, 0, &mut incd, np);
        ds.sort_by_stem(np);
        for k in 0..np.len() {
            def_inc(d, &ds.stem[np[k] as usize], &mut t);
        }
        fd.flush_unseen(NO_HOME, &incd, &mut t);
        for k in 0..np.len() {
            incd.set(np[k] as usize, 0);
        }
        t.push_string(&ph[m]);
        t.push_str("#endif\n");
        o.protos_h.set(m, t);
    }
    let mut sdefs9 = Set::<u64>::new();
    struct_def_names(&ds.body.txt, &mut sdefs9);
    let recs9 = inst_recs(p);
    let mut ih = Vector::<String>::with_capacity(n);
    for _i in 0..n {
        ih.push(String::new());
    }
    {
        let mut pe: u32 = 0;
        for i in 0..cem.sh_blk_k.len() {
            let e = cem.sh_blk_e[i];
            ih.index_mut((cem.sh_blk_k[i] >> 32) as usize).push_str(
                cem.blk_defs.as_str().slice(pe as usize, e as usize),
            );
            pe = e;
        }
        for i in 0..cdefs.end.len() {
            ih.index_mut(cdefs.own[i] as usize).push_str(cdefs.at(i));
        }
        for i in 0..sdefs.end.len() {
            ih.index_mut(sdefs.own[i] as usize).push_str(sdefs.at(i));
        }
        pe = 0;
        for i in 0..cem.sh_dyt_k.len() {
            let e = cem.sh_dyt_e[i];
            ih.index_mut(cem.dyt_own[i] as usize).push_str(cem.dyn_tabs.as_str().slice(pe as usize, e as usize));
            pe = e;
            if let Some(l) = &mut cem.lir {
                l.claim_data(cem.dyt_sym.at(i).as_str(), cem.dyt_own[i]);
            }
        }
    }
    if acc.have_main && !testing && acc.main_argv {
        cem.mg.mark_ctx = acc.main_mod as i64;
        let g9 = p.prelude_lookup("Global", true);
        let s9 = p.prelude_lookup("str", true);
        let v9 = p.prelude_lookup("Vector", true);
        cem.mg.mark_used(g9.mid);
        cem.mg.mark_used(g9.mid | 0x8000);
        cem.mg.mark_used(s9.mid);
        cem.mg.mark_used(s9.mid | 0x8000);
        cem.mg.mark_used(v9.mid | 0x8000);
        cem.mg.need_name(fnv("Vector__str"), true);
        cem.mg.need_name(fnv("str"), true);
        cem.mg.need_name(fnv("Global"), false);
    }
    let tnr = TnRows::new(&cem.mg, 2 * n + 1);
    let mut pend = Vector::<u32>::new();
    let mut dv = Vector::<u32>::new();
    let mut tu_dv = Vector::<Vector<u32>>::new();
    tu_dv.resize_default(n);
    let mut inst_dv = Vector::<Vector<u32>>::new();
    inst_dv.resize_default(n);
    let mut tail9 = String::new();
    if acc.have_main && !testing {
        cemit_main_wrapper(&mut tail9, acc.main_argv, main_shut);
    }
    let mut rsel = Vector::<Vector<u32>>::new();
    xd_rows(
        &xd,
        &o.tu_chunks,
        &o.inst_chunks,
        &acc.ch.bufs,
        &o.ck_off,
        &o.ck_end,
        &ih,
        acc.main_mod as usize,
        &tail9,
        p.jobs,
        &mut rsel,
    );
    let mut lay = Vector::<String>::with_capacity(nd);
    lay.resize_default(nd);
    for pass in 0..2 {
        for t in 0..n {
            let is_inst = pass == 1;
            let has_wrap = !is_inst && acc.have_main && !testing && t as u64 == acc.main_mod;
            let cks = if is_inst {
                o.inst_chunks.at(t)
            } else {
                o.tu_chunks.at(t)
            };
            if cks.len() == 0 && !has_wrap && (!is_inst || ih[t].len() == 0) && (is_inst || !module_has_asm(p, t)) {
                continue;
            }
            let path = p.modules[t].path.as_str();
            let d = mod_depth(path);
            let src9 = if is_inst {
                (mbe::CTX_INST | t as i64) as u64
            } else {
                t as u64
            };
            let mut has_top_asm = false;
            if !is_inst && p.modules[t].has_ast {
                let a9 = p.module_ast_const(t as ModuleId);
                let its9 = a9.at_const(a9.root).as_data.program.items;
                for i9 in 0..its9.len {
                    if a9.at_const(a9.list(its9)[i9 as usize]).kind == NodeKind::NODE_ASM {
                        has_top_asm = true;
                        break;
                    }
                }
            }
            let mut nsh = if has_top_asm {
                1usize
            } else {
                shard_rule(p, t, is_inst) as usize
            };
            if nsh == 0 {
                let mut bytes: usize = 0;
                for k in 0..cks.len() {
                    let i = cks[k] as usize;
                    bytes += (o.ck_end[i] - o.ck_off[i]) as usize + (poff[i + 1] - poff[i]) as usize;
                }
                let prev = if is_inst {
                    prev_insts[t]
                } else {
                    prev_tus[t]
                };
                nsh = shard_policy(bytes, prev) as usize;
            }
            let mut heads = Vector::<String>::with_capacity(nsh);
            for _k in 0..nsh {
                heads.push(String::new());
            }
            let mut last: u8 = 0;
            for k in 0..cks.len() {
                let i = cks[k] as usize;
                let pl = ps.slice(poff[i] as usize, poff[i + 1] as usize);
                let is_static = pl.len() >= 7 && pl.slice(0, 7) == "static ";
                if !is_static {
                    last = if nsh == 1 {
                        0u8
                    } else {
                        (item_hash(pl) % nsh as u64) as u8
                    };
                } else {
                    heads.index_mut(last as usize).push_str(pl);
                }
                o.ck_shard.set(i, last);
            }
            if is_inst {
                heads.index_mut(0).push_string(&ih[t]);
                let inc = unit_incs(
                    cem,
                    &ds,
                    &mut fd,
                    &mut incd,
                    &xd,
                    rsel.at(n + t),
                    src9,
                    d,
                    &tnr,
                    &mut pend,
                    &mut dv,
                    &mut def_used,
                );
                o.inst_incs.set(t, inc);
                inst_dv.set(t, dv.clone());
                o.inst_heads.set(t, heads);
                o.unit[t] |= U_INST;
                continue;
            }
            if p.modules[t].has_ast {
                let head0 = heads.index_mut(0);
                let a9 = p.module_ast_const(t as ModuleId);
                let its9 = a9.at_const(a9.root).as_data.program.items;
                for i9 in 0..its9.len {
                    let nid9 = a9.list(its9)[i9 as usize];
                    if a9.at_const(nid9).kind == NodeKind::NODE_ASM {
                        let tsp9 = a9.at_const(a9.ext(nid9).asm_stmt.template).as_data.literal.raw;
                        head0.push_str("__asm__(");
                        cbe::push_c_asm_str(
                            p.modules[t].source.as_str().slice(tsp9.start as usize, tsp9.end as usize),
                            head0,
                        );
                        head0.push_str(");\n");
                        continue;
                    }
                    if a9.at_const(nid9).kind != NodeKind::NODE_STATIC_ASSERT {
                        continue;
                    }
                    let bd9 = a9.at_const(nid9).as_binary();
                    head0.push_str("_Static_assert(true, ");
                    if bd9.right != NODE_NONE {
                        let rsp9 = a9.at_const(bd9.right).as_data.literal.raw;
                        head0.push_str(p.modules[t].source.as_str().slice(rsp9.start as usize, rsp9.end as usize));
                    } else {
                        head0.push_str("\"static assertion failed\"");
                    }
                    head0.push_str(");\n");
                }
                cem.mg.mark_ctx = t as i64;
                cem.mg.no_edges = true;
                cemit_layout_asserts(p, cem, t as ModuleId, &recs9, &sdefs9, &ds, &mut lay, head0);
                cem.mg.no_edges = false;
            }
            let mut tail = String::new();
            if has_wrap {
                cemit_main_wrapper(&mut tail, acc.main_argv, main_shut);
                cem.lir_main_wrapper(t as ModuleId, acc.main_argv, main_shut);
                cem.lir_claim(t as u32, "the C `main`", false);
            }
            let inc = unit_incs(
                cem,
                &ds,
                &mut fd,
                &mut incd,
                &xd,
                rsel.at(t),
                src9,
                d,
                &tnr,
                &mut pend,
                &mut dv,
                &mut def_used,
            );
            o.tu_incs.set(t, inc);
            tu_dv.set(t, dv.clone());
            o.tu_heads.set(t, heads);
            o.tu_tail.set(t, tail);
            o.unit[t] |= U_TU;
        }
    }
    let mut deps = Vector::<u32>::new();
    let mut ddeps = Vector::<Vector<u32>>::new();
    ddeps.resize_default(nd);
    let ne = nd - si0;
    let lazy = if lp0 < si0 {
        si0 - lp0
    } else {
        0
    };
    for j in 0..ne + lazy {
        let x = if j < ne {
            si0 + j
        } else {
            lp0 + j - ne
        };
        if def_used[x] == 0 {
            continue;
        }
        deps.clear();
        fd.scan_def(ds.body.at(x), x as u32, pick(j < ne, 2u32, 1u32), &mut incd, &mut deps);
        for k in 0..deps.len() {
            def_used.set(deps[k] as usize, 1);
            incd.set(deps[k] as usize, 0);
        }
    }
    for d in 0..nd {
        if (d >= si0 || d >= lp0) && def_used[d] == 0 {
            o.defs_h.push(String::new());
            o.defs_own.push(ds.body.own[d]);
            continue;
        }
        let body = ds.body.at(d);
        deps.clear();
        fd.scan_def(body, d as u32, pick(d >= si0, 2u32, 1u32), &mut incd, &mut deps);
        ddeps.set(d, deps.clone());
        if d as u32 < nx {
            for k in 0..xhdrs[d].pre.len() {
                let x = xhdrs[d].pre[k];
                if incd[x as usize] == 0 {
                    incd.set(x as usize, 1);
                    deps.push(x);
                }
            }
        }
        ds.sort_by_stem(&mut deps);
        let mut t = String::new();
        t.reserve(body.len() + 64 * deps.len() + 128);
        def_guard(&ds.stem[d], &mut t);
        t.push_str("#include \"../__sc_fwd.h\"\n");
        for k in 0..deps.len() {
            let x = deps[k] as usize;
            t.push_str("#include \"");
            t.push_string(&ds.stem[x]);
            t.push_str(".h\"\n");
        }
        if d as u32 < nx {
            t.push_string(&xhdrs[d].line);
        }
        if tf[d] != 0 {
            t.push_str(fd.seg.at((tf[d] - 1) as usize));
        }
        fd.flush_unseen(d as u32, &incd, &mut t);
        t.push_str(body);
        t.push_string(&lay[d]);
        t.push_str("#endif\n");
        for k in 0..deps.len() {
            incd.set(deps[k] as usize, 0);
        }
        o.defs_h.push(t);
        o.defs_own.push(ds.body.own[d]);
    }
    let xr = x_reach(nx, &ddeps);
    for t in 0..n {
        let lc = p.is_libc(t as i32);
        o.tu_x.set(t, lc || x_any(&xr, &tu_dv[t]));
        o.inst_x.set(t, lc || x_any(&xr, &inst_dv[t]));
    }
    let used = unit_reach(ddeps.len(), &ddeps, &tu_dv, &inst_dv);
    let mut xall = String::new();
    for d in 0..nx {
        if xhdrs[d as usize].checks.len() != 0 && (!used[d as usize] || p.native) {
            def_inc(0, &ds.stem[d as usize], &mut xall);
        }
    }
    o.reg_x = xall.len() != 0;
    o.defs_stem = replace(&mut ds.stem, Vector::<String>::new());
    for t in 0..n {
        o.tus.set(t, replace(acc.ch.bufs.index_mut(t), String::new()));
    }
    o.inst_c = replace(acc.ch.bufs.index_mut(n), String::new());
    {
        let mut rg = String::new();
        rg.push_string(&cem.sent_defs);
        let mut zi = cem.sent_seen.iter();
        while let Some(a) = zi.next() {
            o.zst.push(*a);
        }
        o.zst.sort();
        if reg_names.len() != 0 {
            let mut ord = Vector::<u32>::with_capacity(reg_names.len());
            for i in 0..reg_names.len() {
                ord.push(i as u32);
            }
            {
                let mut kv = Vector::<KeyIdx>::with_capacity(ord.len());
                for i in 0..ord.len() {
                    kv.push(KeyIdx { key: reg_names[i].as_str(), idx: i as u32 });
                }
                kv.sort_by(key_idx_cmp);
                for i in 0..ord.len() {
                    ord.set(i, kv[i].idx);
                }
            }
            for k in 0..ord.len() {
                rg.push_str("extern ");
                rg.push_str(vis9);
                rg.push_str("const ");
                rg.push_string(&reg_decls[ord[k] as usize]);
                rg.push_str(";\n");
            }
            rg.push_str("static const void *const __sc_reflect_roots[] = {");
            for k in 0..ord.len() {
                rg.push_str(mbe::if_s(k == 0, " &", ", &"));
                rg.push_string(&reg_names[ord[k] as usize]);
                if k != 0 {
                    o.reg_inputs.push_str(" ");
                }
                o.reg_inputs.push_string(&reg_names[ord[k] as usize]);
            }
            rg.push_str(
                " };\n__attribute__((constructor)) static void __sc_reflect_init(void) { __sc_reflect_register(__sc_reflect_roots, sizeof(__sc_reflect_roots) / sizeof(__sc_reflect_roots[0])); }\n",
            );
        }
        if dit_byte(p, has_ct_attr(p)) {
            rg.push_str(
                "unsigned long getauxval(unsigned long);\nunsigned char __sc_dit;\n__attribute__((constructor)) static void __sc_dit_init(void) { __sc_dit = (getauxval(16) & ",
            );
            rg.format_into("{}UL) != 0; }}\n", tgt::DIT_HWCAP_BIT);
        }
        if cbe::sve_byte(p) {
            rg.push_str(
                "unsigned long getauxval(unsigned long);\nunsigned char __sc_sve;\n__attribute__((constructor)) static void __sc_sve_init(void) { __sc_sve = (getauxval(16) & ",
            );
            rg.format_into("{}UL) != 0; }}\n", tgt::SVE_HWCAP_BIT);
        }
        let mut rc = String::from_str("#include \"__sc_fwd.h\"\n");
        rc.push_string(&xall);
        rc.push_str("SC_RT_EXTERNS\nSC_RT_X(__sc_wrap)\n");
        fd.copy(&rg, NO_HOME, &incd, &mut rc);
        rc.push_string(&rg);
        o.registry_c = rc;
    }
}

const fn nkey(h: u64) u64 {
    return h & 0xFFFFFFFFFFFFFFFE;
}

const NO_HOME: u32 = 0xFFFFFFFF;
const ANY_HOME: u32 = 0xFFFFFFFE;

fn c_next_key(filt: &Vector<u64>, keys: &Map<u64, u32>, text: str, i: &mut usize, track_depth: bool, depth: &mut u32) u32 {
    let n = text.len();
    while *i < n {
        let c = text.byte_at(*i);
        let cls = C_CLASS[c as usize];
        if cls != C_IDENT {
            if track_depth {
                if c == b'(' {
                    *depth += 1;
                } else if c == b')' && *depth > 0 {
                    *depth -= 1;
                }
            }
            *i = if cls == C_OPEN {
                c_skip(text, *i)
            } else {
                *i + 1
            };
            continue;
        }
        let mut h: u64 = 0xcbf29ce484222325;
        while *i < n && c_ident_byte(text.byte_at(*i)) {
            h = (h ^ text.byte_at(*i) as u64).wrapping_mul(0x100000001b3);
            *i += 1;
        }
        h = nkey(h);
        if (filt[(h & 0xFFFF) as usize / 64] >> (h & 63) & 1) == 0 {
            continue;
        }
        switch keys.get(&h) {
            Some(v) => {
                return *v;
            },
            None => {},
        }
    }
    return 0xFFFFFFFFu32;
}

// Deduplicated table of emitted C forward declarations with per-TU bloom/stamp filtering so each
// shard header includes only forward declarations referenced by its bodies.
struct FwdDecls {
    pub(package) seg: Segs,
    pub(package) home: Vector<u32>, // owning module index per forward declaration
    pub(package) always: Vector<bool>,
    keys: Map<u64, u32>,
    filt: Vector<u64>,
    stamp: Vector<u32>, // per-entry generation tag matched against `serial`
    hits: Vector<u32>,
    serial: u32,
}

extend FwdDecls {
    pub(module) fn new() FwdDecls {
        let mut filt = Vector::<u64>::new();
        filt.resize_default(1024);
        return FwdDecls { seg: Segs::new(), filt: filt };
    }

    fn add_in(self: &mut Self, name: str, text: str, home: u32, always: bool) bool {
        let h = nkey(fnv(name));
        if self.keys.contains_key(&h) {
            return false;
        }
        self.keys.insert(h, self.seg.end.len() as u32);
        let w = (h & 0xFFFF) as usize / 64;
        self.filt.set(w, self.filt[w] | 1u64 << (h & 63));
        if always {
            self.seg.push_empty(0);
        } else {
            self.seg.txt.push_str(text);
            self.seg.close(0);
        }
        self.home.push(home);
        self.always.push(always);
        self.stamp.push(0);
        return true;
    }

    pub(module) fn add(self: &mut Self, name: str, text: str, home: u32) bool {
        return self.add_in(name, text, home, false);
    }

    fn add_header(self: &mut Self, name: str, home: u32) bool {
        return self.add_in(name, "", home, true);
    }

    pub(module) const fn seen(self: &Self, k: u32, own: u32, inc: &Vector<u8>) bool {
        let home = self.home[k as usize];
        return home == own || home == NO_HOME || home != ANY_HOME && inc[home as usize] != 0;
    }

    fn copy(self: &mut Self, text: str, own: u32, inc: &Vector<u8>, out: &mut String) {
        self.serial += 1;
        self.hits.clear();
        let mut i: usize = 0;
        let mut dummy: u32 = 0;
        loop {
            let k = c_next_key(&self.filt, &self.keys, text, &mut i, false, &mut dummy);
            if k == 0xFFFFFFFF {
                break;
            }
            if self.stamp[k as usize] == self.serial {
                continue;
            }
            self.stamp.set(k as usize, self.serial);
            if !self.seen(k, own, inc) {
                self.hits.push(k);
            }
        }
        self.flush(out);
    }

    fn scan_def(self: &mut Self, text: str, own: u32, by_val: u32, inc: &mut Vector<u8>, deps: &mut Vector<u32>) {
        self.begin();
        self.scan(text, own, by_val, inc, deps);
    }

    fn scan(self: &mut Self, text: str, own: u32, by_val: u32, inc: &mut Vector<u8>, deps: &mut Vector<u32>) {
        let n = text.len();
        let mut i: usize = 0;
        let mut depth: u32 = 0;
        loop {
            let k = c_next_key(&self.filt, &self.keys, text, &mut i, true, &mut depth);
            if k == 0xFFFFFFFF {
                break;
            }
            let home = self.home[k as usize];
            if home < ANY_HOME && home != own && inc[home as usize] == 0 {
                let mut j = i;
                while j < n && text.byte_at(j) == b' ' {
                    j += 1;
                }
                if self.always[k as usize] || depth < by_val && j < n && c_ident_byte(text.byte_at(j)) || arr_declarator(
                    text,
                    j,
                ) {
                    inc.set(home as usize, 1);
                    deps.push(home);
                }
            }
            if self.stamp[k as usize] != self.serial {
                self.stamp.set(k as usize, self.serial);
                self.hits.push(k);
            }
        }
    }

    fn flush_unseen(self: &mut Self, own: u32, inc: &Vector<u8>, out: &mut String) {
        self.hits.sort();
        for j in 0..self.hits.len() {
            if !self.seen(self.hits[j], own, inc) {
                out.push_str(self.seg.at(self.hits[j] as usize));
            }
        }
    }

    pub(module) fn find(self: &Self, h: u64) u32 {
        return switch self.keys.get(&h) {
            Some(v) => *v,
            None => 0xFFFFFFFFu32,
        };
    }

    pub(module) fn want(self: &mut Self, k: u32, own: u32, inc: &Vector<u8>) {
        if self.stamp[k as usize] != self.serial && !self.seen(k, own, inc) {
            self.stamp.set(k as usize, self.serial);
            self.hits.push(k);
        }
    }

    fn begin(self: &mut Self) {
        self.serial += 1;
        self.hits.clear();
    }

    fn flush(self: &mut Self, out: &mut String) {
        self.hits.sort();
        for j in 0..self.hits.len() {
            out.push_str(self.seg.at(self.hits[j] as usize));
        }
    }
}

// Topologically ordered C type-definition table mapping definition hashes (`key`) to emitted name
// and body segments; `order` stores the final dependency-respecting emission sequence.
struct DefSet {
    pub(package) name: Segs,
    pub(package) body: Segs,
    pub(package) key: Vector<u64>,
    pub(package) idx: Map<u64, u32>,
    pub(package) stem: Vector<String>,
    rank: Vector<u32>,
    order: Vector<u32>,
}

extend DefSet {
    pub(module) const fn new() DefSet {
        return DefSet { name: Segs::new(), body: Segs::new() };
    }

    pub(module) fn add(self: &mut Self, nm: str, body: str, own: ModuleId) u32 {
        let d = self.key.len() as u32;
        let h = nkey(fnv(nm));
        assert(!self.idx.contains_key(&h));
        self.idx.insert(h, d);
        self.key.push(h);
        self.name.txt.push_str(nm);
        self.name.own.push(own);
        self.name.end.push(self.name.txt.len() as u32);
        self.body.txt.push_str(body);
        self.body.own.push(own);
        self.body.end.push(self.body.txt.len() as u32);
        return d;
    }

    pub(module) fn stems(self: &mut Self) {
        let nd = self.key.len();
        let mut fv = Vector::<u64>::with_capacity(nd);
        for d in 0..nd {
            let mut st = String::new();
            stem_of(self.name.at(d), self.key[d], false, &mut st);
            fv.push(fold_hash(&st));
            self.stem.push(st);
        }
        let mut sorted = fv.clone();
        sorted.sort();
        let mut clash = false;
        for d in 1..nd {
            if sorted[d] == sorted[d - 1] {
                clash = true;
            }
        }
        if clash {
            let mut cnt = Map::<u64, u32>::new();
            for d in 0..nd {
                let c = switch cnt.get(&fv[d]) {
                    Some(v) => *v,
                    None => 0u32,
                };
                cnt.insert(fv[d], c + 1);
            }
            let mut again = Set::<u64>::new();
            for d in 0..nd {
                if *cnt.get(&fv[d]).unwrap() > 1 {
                    let mut st = String::new();
                    stem_of(self.name.at(d), self.key[d], true, &mut st);
                    self.stem.set(d, st);
                }
                let f = fold_hash(&self.stem[d]);
                assert(!again.contains(&f));
                again.insert(f);
            }
        }
        let mut pre = Vector::<u64>::with_capacity(nd);
        for d in 0..nd {
            let st = self.stem[d].as_str();
            let mut w: u64 = 0;
            for b in 0..pick(st.len() < 8, st.len(), 8) {
                w = w | st.byte_at(b) as u64 << 56 - 8 * b as u64;
            }
            pre.push(w);
        }
        let mut src = Vector::<u32>::with_capacity(nd);
        let mut dst = Vector::<u32>::with_capacity(nd);
        for d in 0..nd {
            src.push(d as u32);
            dst.push(0);
        }
        let mut width: usize = 1;
        while width < nd {
            let mut lo: usize = 0;
            while lo < nd {
                let mid = pick(lo + width < nd, lo + width, nd);
                let hi = pick(lo + 2 * width < nd, lo + 2 * width, nd);
                let mut i = lo;
                let mut j = mid;
                for k in lo..hi {
                    let take_left = j >= hi || i < mid && self.stem_le(&pre, src[i], src[j]);
                    if take_left {
                        dst.set(k, src[i]);
                        i += 1;
                    } else {
                        dst.set(k, src[j]);
                        j += 1;
                    }
                }
                lo = hi;
            }
            let t = src;
            src = dst;
            dst = t;
            width *= 2;
        }
        self.order = src;
        self.rank.resize_default(nd);
        for r in 0..nd {
            self.rank.set(self.order[r] as usize, r as u32);
        }
    }

    const fn stem_le(self: &Self, pre: &Vector<u64>, a: u32, b: u32) bool {
        let pa = pre[a as usize];
        let pb = pre[b as usize];
        if pa != pb {
            return pa < pb;
        }
        return str_cmp(&self.stem[a as usize], &self.stem[b as usize]) <= 0;
    }

    fn sort_by_stem(self: &Self, v: &mut Vector<u32>) {
        for i in 0..v.len() {
            v.set(i, self.rank[v[i] as usize]);
        }
        v.sort();
        for i in 0..v.len() {
            v.set(i, self.order[v[i] as usize]);
        }
    }
}

const STEM_MAX: usize = 40;
const STEM_KEEP: usize = 23;

fn stem_of(nm: str, h: u64, hashed: bool, out: &mut String) {
    if !hashed && nm.len() <= STEM_MAX {
        out.push_str(nm);
        return;
    }
    out.push_str(nm.slice(0, pick(nm.len() < STEM_KEEP, nm.len(), STEM_KEEP)));
    out.push_str("_");
    out.push_hex(h, false);
}

const fn fold_hash(s: str) u64 {
    let mut h: u64 = 0xcbf29ce484222325;
    for i in 0..s.len() {
        let c = s.byte_at(i);
        h = (h ^ pick(c >= b'A' && c <= b'Z', c + 32, c) as u64).wrapping_mul(0x100000001b3);
    }
    return h;
}

fn unit_incs(
    cem: &cbe::CEmit,
    ds: &DefSet,
    fd: &mut FwdDecls,
    incd: &mut Vector<u8>,
    xd: &XDecls,
    sel: &Vector<u32>,
    src: u64,
    d: u32,
    rows: &TnRows,
    pend: &mut Vector<u32>,
    dv: &mut Vector<u32>,
    used: &mut Vector<u8>,
) String {
    let mut inc = String::new();
    inc_line(d, "__sc_fwd", ".h", &mut inc);
    pend.clear();
    dv.clear();
    {
        let r = cem.mg.um_row(src);
        for k in rows.off[r] as usize..rows.off[r + 1] as usize {
            let key = rows.key[k];
            let dk = fd.find(nkey(key));
            if dk == 0xFFFFFFFF {
                continue;
            }
            let home = fd.home[dk as usize];
            if (key & 1) == 0 && !fd.always[dk as usize] || home >= ANY_HOME {
                pend.push(dk);
            } else if incd[home as usize] == 0 {
                incd.set(home as usize, 1);
                used.set(home as usize, 1);
                dv.push(home);
            }
        }
    }
    let mut tdefs = String::new();
    let mut decls = String::new();
    for k in 0..sel.len() {
        let xh = xd.hdr[sel[k] as usize];
        if xh != NO_HOME {
            if incd[xh as usize] == 0 {
                incd.set(xh as usize, 1);
                used.set(xh as usize, 1);
                dv.push(xh);
            }
            continue;
        }
        let dt = xd.seg.at(sel[k] as usize);
        if xd.tdef[sel[k] as usize] {
            tdefs.push_str(dt);
        } else {
            decls.push_str(dt);
        }
    }
    fd.begin();
    fd.scan(&tdefs, NO_HOME, 1, incd, dv);
    fd.scan(&decls, NO_HOME, 0, incd, dv);
    for k in 0..pend.len() {
        fd.want(pend[k], NO_HOME, incd);
    }
    for k in 0..dv.len() {
        used.set(dv[k] as usize, 1);
    }
    ds.sort_by_stem(dv);
    for k in 0..dv.len() {
        def_inc(d, &ds.stem[dv[k] as usize], &mut inc);
    }
    fd.flush_unseen(NO_HOME, incd, &mut inc);
    inc.push_string(&tdefs);
    inc.push_string(&decls);
    for k in 0..dv.len() {
        incd.set(dv[k] as usize, 0);
    }
    return inc;
}

// Deduplicated extern C declarations indexed by symbol hash and owning `#include` header `hdr`.
struct XDecls {
    pub(package) seg: Segs,
    pub(package) tdef: Vector<bool>,
    pub(package) hdr: Vector<u32>,
    keys: Map<u64, u32>,
    filt: Vector<u64>,
}

extend XDecls {
    pub(module) fn new() XDecls {
        let mut filt = Vector::<u64>::new();
        filt.resize_default(1024);
        return XDecls { seg: Segs::new(), filt: filt };
    }

    fn add_header(self: &mut Self, name: str, d: u32) {
        let h = nkey(fnv(name));
        if self.keys.contains_key(&h) {
            return;
        }
        self.keys.insert(h, self.seg.end.len() as u32);
        let w = (h & 0xFFFF) as usize / 64;
        self.filt.set(w, self.filt[w] | 1u64 << (h & 63));
        self.seg.push_empty(0);
        self.tdef.push(false);
        self.hdr.push(d);
    }

    fn add_all(self: &mut Self, text: str, fd: &FwdDecls) {
        let mut a: usize = 0;
        let mut b: usize = 0;
        while b < text.len() {
            let blk = b == a && text.slice(a, text.len()).starts_with("#ifndef ");
            if blk {
                let k = text.slice(a, text.len()).find("\n#endif\n");
                assert(k >= 0, "a guarded declaration block ends with its '#endif' line");
                b = a + k as usize + 7;
            } else {
                while b < text.len() && text.byte_at(b) != 10 {
                    b += 1;
                }
            }
            let end = pick(b < text.len(), b + 1, b);
            if !blk && b > a && text.byte_at(b - 1) != b';' && end < text.len() {
                b = end;
                continue;
            }
            let dl = text.slice(a, end);
            let h = nkey(fnv(decl_name(dl)));
            if fd.find(h) == 0xFFFFFFFF && !self.keys.contains_key(&h) {
                self.keys.insert(h, self.seg.end.len() as u32);
                let w = (h & 0xFFFF) as usize / 64;
                self.filt.set(w, self.filt[w] | 1u64 << (h & 63));
                self.seg.txt.push_str(dl);
                self.seg.close(0);
                self.tdef.push(dl.starts_with("typedef "));
                self.hdr.push(NO_HOME);
            }
            a = end;
            b = end;
        }
    }

    pub(module) fn spells(self: &Self, text: str, stamp: &mut Vector<u32>, serial: u32, out: &mut Vector<u32>) {
        let mut i: usize = 0;
        let mut dummy: u32 = 0;
        loop {
            let k = c_next_key(&self.filt, &self.keys, text, &mut i, false, &mut dummy);
            if k == 0xFFFFFFFF {
                break;
            }
            if stamp[k as usize] != serial {
                stamp.set(k as usize, serial);
                out.push(k);
            }
        }
    }
}

// Parallel slice task scanning C shard bodies `[lo, hi)` to determine which `XDecls` each TU references.
struct XdTask {
    pub(package) xd: *const XDecls,
    pub(package) tu: *const Vector<Vector<u32>>,
    pub(package) inst: *const Vector<Vector<u32>>,
    pub(package) bufs: *const Vector<String>,
    pub(package) off: *const Vector<u32>,
    pub(package) end: *const Vector<u32>,
    pub(package) ih: *const Vector<String>,
    pub(package) main_mod: usize,
    pub(package) tail: *const u8,
    pub(package) tail_len: usize,
    pub(package) out: *mut Vector<u32>,
    pub(package) rows: *const u32,
    pub(package) n: usize,
    pub(package) lo: usize,
    pub(package) hi: usize,
}

unsafe extend XdTask as Send {}

fn xd_range(t: XdTask) {
    let xd = unsafe &*t.xd;
    let n = t.n;
    let mut stamp = Vector::<u32>::new();
    stamp.resize_default(xd.tdef.len());
    for j in t.lo..t.hi {
        let r = (unsafe t.rows[j]) as usize;
        let inst = r >= n;
        let m = if inst {
            r - n
        } else {
            r
        };
        let cks = if inst {
            unsafe (*t.inst).at(m)
        } else {
            unsafe (*t.tu).at(m)
        };
        let buf = unsafe (*t.bufs).at(pick(inst, n, m)).as_str();
        let out = unsafe &mut t.out[r];
        let serial = (r + 1) as u32;
        for k in 0..cks.len() {
            let i = cks[k] as usize;
            xd.spells(buf.slice((unsafe (*t.off)[i]) as usize, (unsafe (*t.end)[i]) as usize), &mut stamp, serial, out);
        }
        if inst {
            xd.spells(unsafe (*t.ih).at(m).as_str(), &mut stamp, serial, out);
        } else if m == t.main_mod {
            xd.spells(unsafe str::from_raw(t.tail, t.tail_len), &mut stamp, serial, out);
        }
        let nsel = out.len();
        for k in 0..nsel {
            if !xd.tdef[out[k] as usize] {
                xd.spells(xd.seg.at(out[k] as usize), &mut stamp, serial, out);
            }
        }
        out.sort();
    }
}

fn xd_rows(
    xd: &XDecls,
    tu: &Vector<Vector<u32>>,
    inst: &Vector<Vector<u32>>,
    bufs: &Vector<String>,
    off: &Vector<u32>,
    end: &Vector<u32>,
    ih: &Vector<String>,
    main_mod: usize,
    tail: str,
    jobs: u32,
    out: &mut Vector<Vector<u32>>,
) {
    let n = tu.len();
    out.resize_default(2 * n);
    let nw = pick(jobs == 1, 1, jobs.max(1) as usize);
    let mut size = Vector::<u64>::with_capacity(2 * n);
    for r in 0..2 * n {
        let cks = if r < n {
            tu.at(r)
        } else {
            inst.at(r - n)
        };
        let mut b: u64 = pick(r < n, 0, ih.at(r % n).len() as u64);
        for k in 0..cks.len() {
            b += end[cks[k] as usize] - off[cks[k] as usize];
        }
        size.push(b);
    }
    let mut ord = Vector::<ModuleId>::with_capacity(2 * n);
    for r in 0..2 * n {
        ord.push(r as ModuleId);
    }
    sort_big_first(&mut ord, &size);
    let mut load = Vector::<u64>::new();
    load.resize_default(nw);
    let mut cnt = Vector::<usize>::new();
    cnt.resize_default(nw + 1);
    let mut wof = Vector::<u32>::with_capacity(2 * n);
    for k in 0..ord.len() {
        let mut w: usize = 0;
        for v in 1..nw {
            if load[v] < load[w] {
                w = v;
            }
        }
        load.set(w, load[w] + size[ord[k] as usize]);
        cnt.set(w + 1, cnt[w + 1] + 1);
        wof.push(w as u32);
    }
    for w in 0..nw {
        cnt.set(w + 1, cnt[w + 1] + cnt[w]);
    }
    let mut rows = Vector::<u32>::new();
    rows.resize_default(2 * n);
    let mut at = cnt.clone();
    for k in 0..ord.len() {
        let w = wof[k] as usize;
        rows.set(at[w], ord[k]);
        at.set(w, at[w] + 1);
    }
    let t0 = XdTask {
        xd: xd,
        tu: tu,
        inst: inst,
        bufs: bufs,
        off: off,
        end: end,
        ih: ih,
        main_mod: main_mod,
        tail: tail.ptr(),
        tail_len: tail.len(),
        out: out.index_mut(0),
        rows: rows.as_ptr(),
        n: n,
        lo: 0,
        hi: 2 * n,
    };
    if nw == 1 {
        xd_range(t0);
        return;
    }
    let wg = psync::WaitGroup::new();
    for w in 0..nw {
        let mut t = t0;
        t.lo = cnt[w];
        t.hi = cnt[w + 1];
        wg.add(1);
        let wgc = wg.clone();
        launch || {
            xd_range(t);
            wgc.done();
        };
    }
    wg.wait_masked();
}

const fn decl_name(dl: str) str {
    let n = dl.len();
    let mut i: usize = 0;
    if dl.starts_with("typedef ") {
        let mut e = n;
        while e > 0 && dl.byte_at(e - 1) != b';' {
            e -= 1;
        }
        let mut s = e - 1;
        while s > 0 && c_ident_byte(dl.byte_at(s - 1)) {
            s -= 1;
        }
        return dl.slice(s, e - 1);
    }
    let obj = dl.starts_with("extern ");
    let mut last = dl.slice(0, 0);
    while i < n {
        let c = dl.byte_at(i);
        if c == b'[' || c == b'=' || c == b';' {
            break;
        }
        if c == b'(' && i + 1 < n && dl.byte_at(i + 1) == b'*' {
            let mut j = i + 2;
            while j < n && (dl.byte_at(j) == b' ' || dl.byte_at(j) == b'*') {
                j += 1;
            }
            let s = j;
            while j < n && c_ident_byte(dl.byte_at(j)) {
                j += 1;
            }
            if j > s && j < n && dl.byte_at(j) == b')' {
                return dl.slice(s, j);
            }
        }
        if c == b'(' && !obj {
            let mut j = i + 1;
            while j < n && c_ident_byte(dl.byte_at(j)) {
                j += 1;
            }
            if j > i + 1 && j + 1 < n && dl.byte_at(j) == b')' && dl.byte_at(j + 1) == b'(' {
                return dl.slice(i + 1, j);
            }
        }
        if !c_ident_byte(c) {
            i += 1;
            continue;
        }
        let s = i;
        while i < n && c_ident_byte(dl.byte_at(i)) {
            i += 1;
        }
        let id = dl.slice(s, i);
        if i < n && dl.byte_at(i) == b'(' {
            if obj || id == "__attribute__" {
                let mut depth: i32 = 0;
                while i < n {
                    let c2 = dl.byte_at(i);
                    i += 1;
                    if c2 == b'(' {
                        depth += 1;
                    } else if c2 == b')' {
                        depth -= 1;
                        if depth == 0 {
                            break;
                        }
                    }
                }
                continue;
            }
            return id;
        }
        last = id;
    }
    return last;
}

// CSR table of referenced type-name hashes per C translation unit for minimal header inclusion.
struct TnRows {
    pub(package) off: Vector<u32>,
    pub(package) key: Vector<u64>,
}

extend TnRows {
    pub(module) fn new(mg: &mbe::Mangler, nrows: usize) TnRows {
        let mut off = Vector::<u32>::new();
        off.resize_default(nrows + 1);
        for i in 0..mg.tn_row.len() {
            let r = mg.tn_row[i] as usize + 1;
            off.set(r, off[r] + 1);
        }
        for r in 0..nrows {
            off.set(r + 1, off[r + 1] + off[r]);
        }
        let mut at = off.clone();
        let mut key = Vector::<u64>::new();
        key.resize_default(mg.tn_key.len());
        for i in 0..mg.tn_key.len() {
            let r = mg.tn_row[i] as usize;
            key.set(at[r] as usize, mg.tn_key[i]);
            at.set(r, at[r] + 1);
        }
        return TnRows { off: off, key: key };
    }
}

fn split_protos(
    text: str,
    fd: &mut FwdDecls,
    incd: &mut Vector<u8>,
    deps: &mut Vector<u32>,
    fwd: &mut String,
    unit: &mut String,
) {
    let mut a: usize = 0;
    while a < text.len() {
        let mut b = a;
        while text.byte_at(b) != 10 {
            b += 1;
        }
        let line = text.slice(a, b + 1);
        deps.clear();
        fd.scan_def(line, NO_HOME, 0, incd, deps);
        for k in 0..deps.len() {
            incd.set(deps[k] as usize, 0);
        }
        if deps.len() == 0 {
            fwd.push_str(line);
        } else {
            unit.push_str(
                if line.starts_with("extern ") {
                    line.slice(7, line.len())
                } else {
                    line
                },
            );
        }
        a = b + 1;
    }
}

fn def_inc(depth: u32, stem: str, out: &mut String) {
    out.push_str("#include \"");
    for _d in 0..depth {
        out.push_str("../");
    }
    out.push_str("__sc_t/");
    out.push_str(stem);
    out.push_str(".h\"\n");
}

fn def_guard(stem: str, out: &mut String) {
    out.push_str("#ifndef SC_D_");
    out.push_str(stem);
    out.push_str("\n#define SC_D_");
    out.push_str(stem);
    out.push_str("\n");
}

fn wrap_collect(src: &mut Vector<mbe::WrapReq>, seen: &mut Set<u64>, out: &mut Vector<mbe::WrapReq>) {
    for i in 0..src.len() {
        if !seen.contains(&src[i].h) {
            seen.insert(src[i].h);
            out.push(replace(src.index_mut(i), mbe::WrapReq { h: 0, elem: String::new(), body: String::new() }));
        }
    }
}

const fn wrap_req_cmp(a: &mbe::WrapReq, b: &mbe::WrapReq) i32 {
    let c = str_cmp(&a.elem, &b.elem);
    if c != 0 {
        return c;
    }
    return str_cmp(&a.body, &b.body);
}

fn wrap_typedef(nm: str, out: &mut String) {
    out.push_str("typedef struct ");
    out.push_str(nm);
    out.push_str(" ");
    out.push_str(nm);
    out.push_str(";\n");
}

const fn struct_def_name(body: str) str {
    let mut e: usize = 7;
    while body.byte_at(e) != b' ' {
        e += 1;
    }
    return body.slice(7, e);
}

const C_IDENT: u8 = 1;
const C_OPEN: u8 = 2;
const C_CLASS: [u8; 256] = c_classes();

const fn c_classes() [u8; 256] {
    let mut t = [0u8; 256];
    for i in 0..256usize {
        let c = i as u8;
        if c >= b'a' && c <= b'z' || c >= b'A' && c <= b'Z' || c >= b'0' && c <= b'9' || c == b'_' {
            t[i] = C_IDENT;
        } else if c == b'"' || c == b'\'' || c == b'/' {
            t[i] = C_OPEN;
        }
    }
    return t;
}

const fn c_ident_byte(c: u8) bool {
    return C_CLASS[c as usize] == C_IDENT;
}

const fn c_skip(text: str, i: usize) usize {
    let n = text.len();
    let c = text.byte_at(i);
    if c == b'"' || c == b'\'' {
        let mut j = i + 1;
        while j < n && text.byte_at(j) != c {
            j += pick(text.byte_at(j) == b'\\', 2, 1);
        }
        return pick(j < n, j + 1, n);
    }
    if c == b'/' && i + 1 < n && text.byte_at(i + 1) == b'*' {
        let mut j = i + 2;
        while j + 1 < n && !(text.byte_at(j) == b'*' && text.byte_at(j + 1) == b'/') {
            j += 1;
        }
        return pick(j + 1 < n, j + 2, n);
    }
    if c == b'/' && i + 1 < n && text.byte_at(i + 1) == b'/' {
        let mut j = i + 2;
        while j < n && text.byte_at(j) != b'\n' {
            j += 1;
        }
        return j;
    }
    return i + 1;
}

const fn arr_declarator(text: str, j0: usize) bool {
    let n = text.len();
    let mut j = j0;
    while j + 6 <= n && text.slice(j, j + 5) == "const" && text.byte_at(j + 5) == b' ' {
        j += 6;
        while j < n && text.byte_at(j) == b' ' {
            j += 1;
        }
    }
    if j < n && text.byte_at(j) == b'(' {
        let mut depth: u32 = 0;
        while j < n {
            let c = text.byte_at(j);
            j += 1;
            if c == b'(' {
                depth += 1;
            } else if c == b')' {
                depth -= 1;
                if depth == 0 {
                    break;
                }
            }
        }
    } else {
        while j < n && c_ident_byte(text.byte_at(j)) {
            j += 1;
        }
    }
    while j < n && text.byte_at(j) == b' ' {
        j += 1;
    }
    return j < n && text.byte_at(j) == b'[';
}

const fn typedef_name(line: str) str {
    let e = line.len() - 2;
    let mut b = e;
    while b > 0 && line.byte_at(b - 1) != b' ' {
        b -= 1;
    }
    return line.slice(b, e);
}

// Concatenated text arena storing emitted C segments back-to-back with per-segment end offsets and owners.
pub(module) struct Segs {
    pub(package) txt: String,
    pub(package) own: Vector<ModuleId>,
    pub(package) end: Vector<u32>, // exclusive byte end offset into `txt` per segment
    pub(module) keep: bool,
    pub(module) base: u32,
}

extend Segs {
    pub(module) const fn new() Segs {
        return Segs::keeping(true);
    }

    pub(module) const fn keeping(keep: bool) Segs {
        return Segs { keep: keep };
    }

    pub(module) fn close(self: &mut Self, own: ModuleId) {
        if self.base + self.txt.len() as u32 != cap_pe(&self.end, self.end.len() as u32) {
            self.own.push(own);
            self.end.push(self.base + self.txt.len() as u32);
            self.drop_text();
        }
    }

    fn push_empty(self: &mut Self, own: ModuleId) {
        self.own.push(own);
        self.end.push(self.base + self.txt.len() as u32);
        self.drop_text();
    }

    const fn drop_text(self: &mut Self) {
        if !self.keep {
            self.base += self.txt.len() as u32;
            self.txt.truncate(0);
        }
    }

    pub(module) const fn at(self: &Self, i: usize) str {
        return self.txt.as_str().slice(cap_pe(&self.end, i as u32) as usize, self.end[i] as usize);
    }
}

// Sort key ordering C emission shards by descending byte `size` (tie-broken by `pos`) for bin-packing.
struct SizePos {
    pub(package) size: u64,
    pub(package) pos: u32,
    pub(package) m: ModuleId,
}

const fn size_pos_cmp(a: &SizePos, b: &SizePos) i32 {
    if a.size != b.size {
        return pick(a.size > b.size, -1, 1);
    }
    return a.pos as i32 - b.pos as i32;
}

pub(module) fn sort_big_first(idx: &mut Vector<ModuleId>, size: &Vector<u64>) {
    let mut kv = Vector::<SizePos>::with_capacity(idx.len());
    for i in 0..idx.len() {
        kv.push(SizePos { size: size[idx[i] as usize], pos: i as u32, m: idx[i] });
    }
    kv.sort_by(size_pos_cmp);
    for i in 0..idx.len() {
        idx.set(i, kv[i].m);
    }
}

// Borrowed string key and dense index pair used for lexicographical sorting before canonical emission.
struct KeyIdx<'a> {
    pub(package) key: str<'a>,
    pub(package) idx: u32,
}

const fn key_idx_cmp(a: &KeyIdx, b: &KeyIdx) i32 {
    return str_cmp(a.key, b.key);
}

const fn str_cmp(a: str, b: str) i32 {
    let n = if a.len() < b.len() {
        a.len()
    } else {
        b.len()
    };
    for i in 0..n {
        if a.byte_at(i) != b.byte_at(i) {
            return a.byte_at(i) as i32 - b.byte_at(i) as i32;
        }
    }
    return a.len() as i32 - b.len() as i32;
}

const fn mod_depth(mod_path: str) u32 {
    let mut depth: u32 = 0;
    let mut i: usize = 0;
    while i + 1 < mod_path.len() {
        if mod_path.byte_at(i) == b':' && mod_path.byte_at(i + 1) == b':' {
            depth += 1;
            i += 2;
        } else {
            i += 1;
        }
    }
    return depth;
}

fn inc_line(depth: u32, mod_path: str, suffix: str, out: &mut String) {
    out.push_str("#include \"");
    for _d in 0..depth {
        out.push_str("../");
    }
    let n = mod_path.len();
    let mut i: usize = 0;
    while i < n {
        if mod_path.byte_at(i) == b':' && i + 1 < n && mod_path.byte_at(i + 1) == b':' {
            out.push_byte(b'/');
            i += 2;
        } else {
            out.push_byte(mod_path.byte_at(i));
            i += 1;
        }
    }
    out.push_str(suffix);
    out.push_str("\"\n");
}

fn hdr_open(pfx: str, mod_path: str, out: &mut String) {
    let mut g = String::from_str(pfx);
    for i in 0..mod_path.len() {
        let c = mod_path.byte_at(i);
        let idc = c >= b'a' && c <= b'z' || c >= b'A' && c <= b'Z' || c >= b'0' && c <= b'9';
        g.push_byte(pick(idc, c, b'_'));
    }
    out.push_str("#ifndef ");
    out.push_string(&g);
    out.push_str("\n#define ");
    out.push_string(&g);
    out.push_str("\n");
}

const fn item_hash(pl: str) u64 {
    let mut e: usize = 0;
    while e < pl.len() && pl.byte_at(e) != b'(' {
        e += 1;
    }
    let mut s = e;
    while s > 0 {
        let c = pl.byte_at(s - 1);
        let idc = c >= b'a' && c <= b'z' || c >= b'A' && c <= b'Z' || c >= b'0' && c <= b'9' || c == b'_';
        if !idc {
            break;
        }
        s -= 1;
    }
    return fnv(pl.slice(s, e));
}

const fn shard_rule(p: &loader::Package, m: usize, inst: bool) u32 {
    for i in 0..p.shard_rules.len() {
        if p.shard_rules.at(i).module.as_str() == p.modules[m].path.as_str() {
            return if inst {
                p.shard_rules.at(i).insts
            } else {
                p.shard_rules.at(i).tus
            };
        }
    }
    return 0;
}

pub(module) const SHARD_TARGET: usize = 262144;

pub(module) const fn shard_policy(bytes: usize, prev: u32) u32 {
    if prev != 0 {
        let per = bytes / prev as usize;
        if per < SHARD_TARGET + SHARD_TARGET / 2 && (prev == 1 || per >= SHARD_TARGET / 2) {
            return prev;
        }
    }
    let want = ((bytes + SHARD_TARGET - 1) / SHARD_TARGET) as u32;
    if want < 1 {
        return 1;
    }
    if want > SHARD_MAX {
        return SHARD_MAX;
    }
    return want;
}

fn x_reach(nx: u32, ddeps: &Vector<Vector<u32>>) Vector<bool> {
    let nd = ddeps.len();
    let mut r = Vector::<bool>::new();
    r.resize_default(nd);
    for d in 0..nx as usize {
        r.set(d, true);
    }
    for _pass in 0..nd + 1 {
        let mut changed = false;
        for d in 0..nd {
            if !r[d] && x_any(&r, &ddeps[d]) {
                r.set(d, true);
                changed = true;
            }
        }
        if !changed {
            return r;
        }
    }
    panic("the definition headers include each other in a cycle");
}

fn unit_reach(nd: usize, ddeps: &Vector<Vector<u32>>, tu_dv: &Vector<Vector<u32>>, inst_dv: &Vector<Vector<u32>>) Vector<
    bool
> {
    let mut seen = Vector::<bool>::new();
    seen.resize_default(nd);
    let mut stack = Vector::<u32>::new();
    for dv in [tu_dv, inst_dv] {
        for t in 0..dv.len() {
            for k in 0..dv[t].len() {
                let d = dv[t][k];
                if !seen[d as usize] {
                    seen.set(d as usize, true);
                    stack.push(d);
                }
            }
        }
    }
    while let Some(d) = stack.pop() {
        for k in 0..ddeps[d as usize].len() {
            let x = ddeps[d as usize][k];
            if !seen[x as usize] {
                seen.set(x as usize, true);
                stack.push(x);
            }
        }
    }
    return seen;
}

const fn x_any(r: &Vector<bool>, ds: &Vector<u32>) bool {
    for k in 0..ds.len() {
        if r[ds[k] as usize] {
            return true;
        }
    }
    return false;
}

fn shard_meta_read(root: str, p: &loader::Package, tus: &mut Vector<u32>, insts: &mut Vector<u32>) {
    tus.resize_default(p.modules.len());
    insts.resize_default(p.modules.len());
    if root.len() == 0 {
        return;
    }
    let mp = build_out_path(root, "__sc_shards", "");
    let textv = loader::read_file(&mp);
    if textv.is_none() {
        return;
    }
    let text = textv.unwrap();
    tus.as_mut_slice().fill(1);
    insts.as_mut_slice().fill(1);
    let s = text.as_str();
    let mut i: usize = 0;
    while i < s.len() {
        let mut e = i;
        while e < s.len() && s.byte_at(e) != 10 {
            e += 1;
        }
        let line = s.slice(i, e);
        i = e + 1;
        let t1 = line.find_byte(b'\t');
        if t1 <= 0 {
            continue;
        }
        let rest = line.slice((t1 + 1) as usize, line.len());
        let t2 = rest.find_byte(b'\t');
        if t2 <= 0 {
            continue;
        }
        let a = rest.slice(0, t2 as usize).parse_u64_radix(10);
        let b = rest.slice((t2 + 1) as usize, rest.len()).parse_u64_radix(10);
        if a.is_none() || b.is_none() {
            continue;
        }
        let name = line.slice(0, t1 as usize);
        for m in 0..p.modules.len() {
            if p.modules[m].path.as_str() == name {
                let av: u64 = a.unwrap();
                let bv: u64 = b.unwrap();
                tus.set(m, av as u32);
                insts.set(m, bv as u32);
            }
        }
    }
}

pub(module) fn cemit_main_wrapper(out: &mut String, argv: bool, shut: u32) {
    if (shut & 1) != 0 {
        out.push_str("void __sc_parallel_io_auto_shutdown(void);\n");
    }
    if (shut & 2) != 0 {
        out.push_str("void __sc_parallel_blocking_auto_shutdown(void);\n");
    }
    if (shut & 4) != 0 {
        out.push_str("void __sc_parallel_runtime_auto_shutdown(void);\n");
    }
    if !argv {
        if shut == 0 {
            out.push_str("int main(int argc, char **argv) { (void)argc; (void)argv; return __sc_user_main(); }\n");
            return;
        }
        out.push_str("int main(int argc, char **argv) { (void)argc; (void)argv; int __r = __sc_user_main(); ");
    } else {
        out.push_str(
            "static Vector__str __sc_argv_to_vector(int argc, char **argv) {\n  Vector__str out = (Vector__str){0};\n  if (argc > 0) {\n    out.ptr = (str *)Global__alloc((Global *)&__sc_zst_1, sizeof(str) * (size_t)argc, _Alignof(str));\n    out.len = (size_t)argc;\n    out.cap = (size_t)argc;\n    for (int i = 0; i < argc; i++) { out.ptr[i] = str__from_cstr(argv[i]); }\n  }\n  return out;\n}\n",
        );
        if shut == 0 {
            out.push_str(
                "int main(int argc, char **argv) { return __sc_user_main(__sc_argv_to_vector(argc, argv)); }\n",
            );
            return;
        }
        out.push_str("int main(int argc, char **argv) { int __r = __sc_user_main(__sc_argv_to_vector(argc, argv)); ");
    }
    if (shut & 1) != 0 {
        out.push_str("__sc_parallel_io_auto_shutdown(); ");
    }
    if (shut & 2) != 0 {
        out.push_str("__sc_parallel_blocking_auto_shutdown(); ");
    }
    if (shut & 4) != 0 {
        out.push_str("__sc_parallel_runtime_auto_shutdown(); ");
    }
    out.push_str("return __r; }\n");
}
