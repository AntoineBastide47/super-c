// Demand-driven C/LIR emission workers (`SeedShard`, `DropCtx`), per-TU cache replay,
// parallel seeding/draining/relowering pools, and generic instance static_assert checking.
import driver::emit::core as *;
import driver::emit::prove as *;
import atomic;
import stdlib;
import std::platform::fs;
import graph::items as gitems;
import driver::stats as bst;
import lexer::token as tok;
import ast::ast as *;
import ast::facts as facts;
import module::loader as loader;
import target::table as tgt;
import typechecker::gen_struct as gs;
import borrowck::flow_ir as bfi;
import std::parallel::runtime as prt;
import ir::core as irc;
import ir::contracts as ir_ct;
import ir::lower as irl;
import ir::print as irp;
import ir::verify as irv;
import ir::drops as ird;
import ir::tailcall as irt;
import ir::bce as bce;
import ir::h2s as ir_h2s;
import ir::inline as inl;
import ir::interp as iri;
import ir::layout as lay;
import ir::cpu_features as cf;
import emit::cemit as cbe;
import lir::lower as lw;
import lir::chash as ch;
import bindgen::ctarget as ct;
import build_system::manifest as bman;
import emit::cflow as cfl;
import emit::probe as prb;
import emit::mangle as mbe;
import emit::simd_plan as sp;
import graph::instances as ig;
import borrowck::move_paths as bmp;
import borrowck::facts as bfx;
import borrowck::dataflow as bdf;
import utils::errors as diag;
import driver::tuc as tuc;
import driver::sched as sch;
import driver::util as *;
import driver::extc as *;
import driver::test as *;
import utils::diag_codes as dc;
import build_system::ext as ext;

fn body_uses_static_c(p: &loader::Package, b: &irc::CoreBody) bool {
    let ma = p.module_ast_const(b.module);
    for i in 0..b.locals_len() {
        let l = b.local(i as u32);
        if l.storage == irc::LS_STATIC_REF && l.item.node != NODE_NONE && p.module_ast_const(l.item.module).attr_of(
            l.item.node,
            AttrKind::ATTR_THREAD_LOCAL,
        ) != null {
            return true;
        }
        if l.ty != TYPE_NONE {
            let y = *ma.type_at(l.ty);
            if y.is_vec() || y.dyn_owns() {
                return true;
            }
        }
    }
    for i in 0..b.stmts_len() {
        let s = b.stmt(i as u32);
        if s.kind == irc::ST_ASSIGN {
            let rv = b.rvalue(s.rvalue);
            if rv.kind == irc::RV_SIMD || rv.kind == irc::RV_INTRINSIC && (rv.c == irc::IN_BOUNDS && rv.item.node == irc::CHECK_LANES || rv.c == irc::IN_BOUNDS_GROUP && rv.item.node == irc::CHECK_VEC) {
                return true;
            }
            if rv.kind == irc::RV_BINARY && (rv.c == TokenType::EqualEqual as u8 || rv.c == TokenType::BangEqual as u8) && rv.a < b.operands_len() as u32 {
                let ot = b.operand(rv.a).ty;
                if ot != TYPE_NONE {
                    let oy = *ma.type_at(ot);
                    if oy.kind == TypeKind::TYPE_STRUCT && p.is_prelude_item(
                        DefId { module: oy.module, node: oy.as_data.decl },
                        "str",
                    ) {
                        return true;
                    }
                }
            }
        }
    }
    for i in 0..b.blocks_len() {
        let t = b.block(i as u32).term;
        if t.kind == irc::TM_ASSERT && t.args_len == 4 {
            return true;
        }
        if t.kind == irc::TM_CALL && t.callee.node != NODE_NONE && p.module_ast_const(t.callee.module).attr_of(
            t.callee.node,
            AttrKind::ATTR_BLOCKING,
        ) != null {
            return true;
        }
    }
    return false;
}

pub(module) fn cemit_fn_attrs(
    p: &loader::Package,
    m: ModuleId,
    nid: NodeId,
    b: &irc::CoreBody,
    fs: cf::CpuFeatureSet,
    out: &mut String,
) {
    let a = p.module_ast_const(m);
    let naked = (a.unsafe_claims(nid) & UNSAFE_NAKED) != 0;
    let mut always = false;
    let mut inl = false;
    let mut noinl = naked;
    let mut cold = false;
    let mut used = false;
    let mut unused = false;
    let mut sec = tok::Span { start: 0, end: 0 };
    for k in 0..a.attrs.len() {
        if a.attrs.at(k).owner != nid {
            continue;
        }
        let kd = a.attrs.at(k).kind;
        if kd == AttrKind::ATTR_ALWAYS_INLINE as u8 {
            always = true;
        } else if kd == AttrKind::ATTR_INLINE as u8 {
            inl = true;
        } else if kd == AttrKind::ATTR_NOINLINE as u8 {
            noinl = true;
        } else if kd == AttrKind::ATTR_COLD as u8 {
            cold = true;
        } else if kd == AttrKind::ATTR_USED as u8 {
            used = true;
        } else if kd == AttrKind::ATTR_UNUSED as u8 {
            unused = true;
        } else if kd == AttrKind::ATTR_UNSAFE as u8 && (a.attrs.at(k).arg & UNSAFE_LINK_SECTION) != 0 {
            sec = a.attrs.at(k).str_span;
            used = true;
        }
    }
    if (inl || always) && body_uses_static_c(p, b) {
        inl = false;
        always = false;
    }
    if inl || always {
        out.push_str("inline ");
    }
    let mut g = String::new();
    if naked {
        g.push_str("naked");
    }
    if always {
        g.push_str("always_inline");
    }
    if noinl {
        if g.len() != 0 {
            g.push_str(", ");
        }
        g.push_str("noinline");
    }
    if cold {
        if g.len() != 0 {
            g.push_str(", ");
        }
        if noinl || always {
            g.push_str("cold");
        } else {
            g.push_str("cold, noinline");
        }
    }
    if used {
        if g.len() != 0 {
            g.push_str(", ");
        }
        g.push_str("used");
    }
    if unused {
        if g.len() != 0 {
            g.push_str(", ");
        }
        g.push_str("unused");
    }
    if sec.end > sec.start {
        if g.len() != 0 {
            g.push_str(", ");
        }
        g.push_str("section(\"");
        g.push_str(p.modules.at(m as usize).source.as_str().slice(sec.start as usize, sec.end as usize));
        g.push_str("\")");
    }
    let mut ta = String::new();
    cf::push_target_attr(fs, p.features, p.build_target, &mut ta);
    if ta.len() != 0 {
        if g.len() != 0 {
            g.push_str(", ");
        }
        g.push_string(&ta);
    }
    if g.len() != 0 {
        out.push_str("__attribute__((");
        out.push_string(&g);
        out.push_str(")) ");
    }
}

fn cemit_ty_disp(p: &loader::Package, m: ModuleId, t: TypeId, out: &mut String) {
    let a = p.module_ast_const(m);
    let y = *a.type_at(t);
    let mut dm = y.module;
    let mut dn = NODE_NONE;
    let mut it = TyInstance {};
    if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
        dn = y.as_data.decl;
    } else if a.targs_of(t, &mut it) {
        dm = it.module;
        dn = it.decl;
    } else if y.kind == TypeKind::TYPE_BUILTIN {
        out.push_str(bt_name(y.builtin()));
        return;
    } else if y.kind == TypeKind::TYPE_CONST {
        out.format_into("{}", y.cval());
        return;
    }
    if dn == NODE_NONE {
        out.push_str("?");
        return;
    }
    let da = p.module_ast_const(dm);
    let nm = if da.at_const(dn).kind == NodeKind::NODE_TYPE_ALIAS {
        da.at_const(dn).as_data.type_alias.name
    } else {
        da.ext_name(dn)
    };
    let ns = da.at_const(nm).as_data.name.text;
    out.push_str(p.modules[dm as usize].source.as_str().slice(ns.start as usize, ns.end as usize));
    for i in 0..it.n {
        out.push_str(pick(i == 0, "<", ", "));
        cemit_ty_disp(p, m, it.args[i as usize], out);
    }
    if it.n != 0 {
        out.push_str(">");
    }
}

fn inst_where(
    p: &loader::Package,
    pmod: ModuleId,
    prm: &Array<NodeId, 8>,
    ams: &Array<ModuleId, 8>,
    ats: &Array<TypeId, 8>,
    np: u8,
) String {
    let mut tn = String::from_str("in the instantiation where ");
    let pa = p.module_ast_const(pmod);
    let psrc = p.modules[pmod as usize].source.as_str();
    let mut names = Array::<u64, 8> {};
    let mut nn: usize = 0;
    for k in 0..np {
        let pn = pa.at_const(prm[k as usize]);
        let gn = if pn.kind == NodeKind::NODE_GENERIC_PARAM {
            let gs = pa.at_const(pa.ext_name(prm[k as usize])).as_data.name.text;
            psrc.slice(gs.start as usize, gs.end as usize)
        } else {
            "Self"
        };
        let mut seen = false;
        for j in 0..nn {
            seen = seen || names[j] == fnv(gn);
        }
        if seen {
            continue;
        }
        names[nn] = fnv(gn);
        nn += 1;
        if nn != 1 {
            tn.push_str(", ");
        }
        tn.push_str(gn);
        tn.push_str(" = ");
        cemit_ty_disp(p, ams[k as usize], ats[k as usize], &mut tn);
    }
    return tn;
}

pub(module) fn cemit_inst_error(p: &mut loader::Package, d: DefId, subs: &Vector<mbe::MSub>, lw: &irl::Lowerer) {
    if lw.user_err == NODE_NONE {
        return;
    }
    let a = p.module_ast_const(d.module);
    let mut prm = Array::<NodeId, 8> {};
    let mut ams = Array::<ModuleId, 8> {};
    let mut ats = Array::<TypeId, 8> {};
    let mut np: u8 = 0;
    for k in 0..subs.len() {
        let sb = *subs.at(k);
        if sb.pm == d.module && np < 8 {
            prm[np as usize] = sb.pnode;
            ams[np as usize] = sb.am;
            ats[np as usize] = sb.at;
            np += 1;
        }
    }
    let mut errs = diag::Errors::new();
    errs.emit_span(dc::STATIC_ASSERTION_FAILED, a.at_const(lw.user_err).span, format("{}", lw.user_msg));
    errs.note(inst_where(p, d.module, &prm, &ams, &ats, np));
    errs.finalize(&p.modules[d.module as usize].source, &p.modules[d.module as usize].file);
    errs.log();
    p.ok = false;
}

pub(module) fn cemit_inst_asserts(
    p: &mut loader::Package,
    mg: *mut mbe::Mangler,
    d_def: DefId,
    subs: &Vector<mbe::MSub>,
    dk: u64,
    seen: &mut Map<u64, u64>,
) {
    let hit = seen.contains_key(&dk);
    if hit || p.cir == null || subs.len() == 0 || unsafe (*(p.cir as *mut iri::Interp)).inst_asserts_failed {
        return;
    }
    let a = p.module_ast_const(d_def.module);
    if a.at_const(d_def.node).kind != NodeKind::NODE_FUNCTION {
        return;
    }
    let cev = unsafe &mut *(p.cir as *mut iri::Interp);
    let ia = &mut cev.sa_list;
    let ia_built = &mut cev.sa_built;
    if ia_built.len() == 0 {
        ia.resize_default(p.modules.len());
        ia_built.resize_default(p.modules.len());
    }
    let dm = d_def.module as usize;
    if !*ia_built.at(dm) {
        ia_built.set(dm, true);
        let lst = ia.index_mut(dm);
        for k0 in 0..a.nnodes() {
            let nid0 = a.nth_id(k0);
            if a.at_const(nid0).kind == NodeKind::NODE_STATIC_ASSERT {
                lst.push(nid0);
            }
        }
    }
    if ia.at(dm).len() == 0 {
        seen.insert(dk, 1);
        return;
    }
    let fsp = a.at_const(d_def.node).span;
    let mut held = false;
    for ni in 0..ia.at(dm).len() {
        let sp = a.at_const(*ia.at(dm).at(ni)).span;
        held = held || sp.start >= fsp.start && sp.end <= fsp.end;
    }
    if !held {
        seen.insert(dk, 1);
        return;
    }
    let pmod = d_def.module;
    let mut prm = Array::<NodeId, 8> {};
    let mut ams = Array::<ModuleId, 8> {};
    let mut ats = Array::<TypeId, 8> {};
    let mut np: u8 = 0;
    let mut saved = Vector::<mbe::MSub>::new();
    if mg != null {
        let mgr = unsafe &mut *mg;
        saved = mbe::subs_copy(&mgr.subs);
        mgr.clear_subs();
        for k in 0..subs.len() {
            mgr.push_msub(*subs.at(k));
        }
    }
    for k in 0..subs.len() {
        let sb = *subs.at(k);
        let mut inner = true;
        for j in k + 1..subs.len() {
            inner = inner && (subs.at(j).pm != sb.pm || subs.at(j).pnode != sb.pnode);
        }
        if sb.pm != pmod || !inner || np >= 8 {
            continue;
        }
        let mut at = sb.at;
        if mg != null && !unsafe (*mg).ground_l(sb.am, sb.at, sb.am, sb.lim as usize, &mut at, 0) {
            continue;
        }
        prm[np as usize] = sb.pnode;
        ams[np as usize] = sb.am;
        ats[np as usize] = at;
        np += 1;
    }
    if mg != null {
        let mgr = unsafe &mut *mg;
        mgr.clear_subs();
        for k in 0..saved.len() {
            mgr.push_msub(*saved.at(k));
        }
    }
    let mut ek = skey_mix(0, d_def.module as u64 << 32 | d_def.node as u64);
    for k in 0..np as usize {
        ek = skey_mix(skey_mix(ek, prm[k]), ams[k] as u64 << 32 | ats[k] as u64);
    }
    if cev.sa_done.contains(&ek) {
        seen.insert(dk, 1);
        return;
    }
    let src = p.modules[d_def.module as usize].source.as_str();
    let mut decided = true;
    let mut failed = false;
    let n_sa = cev.sa_list.at(dm).len();
    for ni in 0..n_sa {
        let nid = *cev.sa_list.at(dm).at(ni);
        let n = a.at_const(nid);
        if n.span.start < fsp.start || n.span.end > fsp.end {
            continue;
        }
        let bd = n.as_binary();
        let cv = cev.eval_typed(d_def.module, bd.left, pmod, &prm[0], &ams[0], &ats[0], np);
        if cv.kind != iri::IV_INT && cv.kind != iri::IV_BOOL {
            decided = false;
            continue;
        }
        if cv.i != 0 {
            continue;
        }
        let mut msg = "static assertion failed";
        if bd.right != NODE_NONE {
            let rsp = a.at_const(bd.right).as_data.literal.raw;
            if rsp.end > rsp.start + 2 {
                msg = diag::span_str(src, rsp.start + 1, rsp.end - 1);
            }
        }
        let mut errs = diag::Errors::new();
        errs.emit_span(dc::STATIC_ASSERTION_FAILED, n.span, format("static assertion failed: {}", msg));
        if np > 0 {
            errs.note(inst_where(p, pmod, &prm, &ams, &ats, np));
        }
        errs.finalize(src, &p.modules[d_def.module as usize].file);
        errs.log();
        failed = true;
    }
    if failed {
        p.ok = false;
    }
    if decided {
        seen.insert(dk, 1);
        cev.sa_done.insert(ek);
    }
}

pub(module) fn flush_inst_asserts(p: &mut loader::Package) {
    if p.cir == null {
        return;
    }
    let cev = unsafe &mut *(p.cir as *mut iri::Interp);
    if cev.inst_asserts.len() == 0 {
        return;
    }
    let recs = replace(&mut cev.inst_asserts, Vector::<iri::InstAssert>::new());
    let mut seen = Map::<u64, u64>::new();
    let mut subs = Vector::<mbe::MSub>::new();
    for i in 0..recs.len() {
        let r = recs.at(i);
        subs.clear();
        let mut dk = skey_mix(0, r.f.module as u64 << 32 | r.f.node as u64);
        for k in 0..r.np {
            let at = r.ats[k as usize];
            subs.push(mbe::MSub { pnode: r.prm[k as usize], at: at, lim: 0, pm: r.f.module, am: r.ams[k as usize] });
            dk = skey_mix(dk, r.ams[k as usize] as u64 << 32 | at as u64);
        }
        cemit_inst_asserts(p, null, r.f, &subs, dk, &mut seen);
    }
}

pub(module) fn graph_inst_asserts(p: &mut loader::Package, g: &mut ig::InstGraph) u64 {
    let cev = p.cir as *mut iri::Interp;
    if cev == null {
        return 0;
    }
    let mut n: u64 = 0;
    let ok0 = p.ok;
    p.ok = true;
    let mut seen = Map::<u64, u64>::new();
    let mut subs = Vector::<mbe::MSub>::new();
    let mut prm = Vector::<NodeId>::new();
    let mut tys = Vector::<TypeId>::new();
    for id in 0..g.recs.len() {
        prm.clear();
        tys.clear();
        if !g.assert_binds(id as u32, &mut prm, &mut tys) {
            continue;
        }
        let f = g.recs.at(id).def;
        subs.clear();
        let mut dk = skey_mix(0, f.module as u64 << 32 | f.node as u64);
        for k in 0..prm.len() {
            subs.push(mbe::MSub { pnode: prm[k], at: tys[k], lim: 0, pm: f.module, am: f.module });
            dk = skey_mix(dk, tys[k]);
        }
        cemit_inst_asserts(p, null, f, &subs, dk, &mut seen);
        n += 1;
    }
    unsafe (*cev).inst_asserts_failed = !p.ok;
    p.ok = ok0 && p.ok;
    return n;
}

const fn relowered(b: &irc::CoreBody) bool {
    return b.has_reflect || b.has_lists || b.has_zst_cond;
}

pub(module) fn count_template(b: &irc::CoreBody, pr: &mut prb::Probe) {
    if b.has_reflect || b.has_lists {
        pr.count(prb::C_TPL_REFLECT, 1);
    } else if b.has_zst_cond {
        pr.count(prb::C_TPL_ZST, 1);
    }
}

pub(module) fn cemit_relower_census(
    p: &loader::Package,
    cem: &cbe::CEmit,
    lws: &Vector<irl::Lowerer>,
    lw_cache: &Map<u64, u64>,
    done: &Map<u64, u64>,
    pr: &mut prb::Probe,
) {
    let n = lws.len();
    let mut base = Vector::<u64>::new();
    let mut hashes = Vector::<u64>::new();
    let mut nrel = Vector::<u64>::new();
    let mut nsame = Vector::<u64>::new();
    let mut nbytes = Vector::<u64>::new();
    let mut ninst = Vector::<u64>::new();
    for i in 0..n {
        let d = lws.at(i).body.owner;
        let b = switch lw_cache.get(&skey_mix(0, d.module as u64 << 32 | d.node as u64)) {
            Some(v) => *v,
            None => i as u64,
        };
        base.push(b);
        hashes.push(0);
        nrel.push(0);
        nsame.push(0);
        nbytes.push(0);
        ninst.push(0);
    }
    for i in 0..n {
        let b = base[i];
        if b == i as u64 || b >= n as u64 {
            continue;
        }
        let txt = irp::print_body(&lws.at(i).body);
        let ts = txt.as_str();
        let h = fnv(ts);
        hashes.set(i, h);
        let mut same = false;
        for j in 0..i {
            if base[j] == b && base[j] != j as u64 && hashes[j] == h {
                same = true;
                break;
            }
        }
        nrel.set(b as usize, nrel[b as usize] + 1);
        if same {
            nsame.set(b as usize, nsame[b as usize] + 1);
        }
        nbytes.set(b as usize, nbytes[b as usize] + lws.at(i).retained_bytes());
    }
    let mut seen = Set::<u64>::new();
    for di in 0..cem.demand.len() {
        let ds = cem.demand.at(di).sym.as_str();
        let dk = fnv(ds);
        if !done.contains_key(&dk) || seen.contains(&dk) {
            continue;
        }
        seen.insert(dk);
        let d = cem.demand.at(di).def;
        let b = switch lw_cache.get(&skey_mix(0, d.module as u64 << 32 | d.node as u64)) {
            Some(v) => *v,
            None => n as u64,
        };
        if b < n as u64 {
            ninst.set(b as usize, ninst[b as usize] + 1);
        }
    }
    for b in 0..n {
        if base[b] != b as u64 {
            continue;
        }
        let body = &lws.at(b).body;
        let reflect = body.has_reflect || body.has_lists;
        if !reflect && !body.has_zst_cond {
            continue;
        }
        pr.count(
            if reflect {
                prb::C_INST_REFLECT
            } else {
                prb::C_INST_ZST
            },
            ninst[b],
        );
        pr.count(
            if reflect {
                prb::C_SAME_REFLECT
            } else {
                prb::C_SAME_ZST
            },
            nsame[b],
        );
        pr.count(
            if reflect {
                prb::C_KEEP_REFLECT
            } else {
                prb::C_KEEP_ZST
            },
            nbytes[b],
        );
        let d = body.owner;
        let a = p.module_ast_const(d.module);
        let src = p.modules.at(d.module as usize).source.as_str();
        let nsp = a.at_const(a.ext_name(d.node)).as_data.name.text;
        eprint(
            "cemit-relower {}::{} ({}): {} instances, {} re-lowerings, {} identical, {} KiB retained\n",
            p.modules.at(d.module as usize).path.as_str(),
            src.slice(nsp.start as usize, nsp.end as usize),
            if reflect {
                "reflection"
            } else {
                "zero-size"
            },
            ninst[b],
            nrel[b],
            nsame[b],
            nbytes[b] >> 10,
        );
    }
}

fn demand_set(p: &loader::Package, d: &cbe::Demand) cf::CpuFeatureSet {
    if !cf::is_empty(d.fs) {
        return d.fs;
    }
    return p.fn_set(d.def.module, d.def.node);
}

pub(module) fn cemit_take_body(
    g: &mut ig::InstGraph,
    p: *const loader::Package,
    m: ModuleId,
    nid: NodeId,
    closure: bool,
    lw_out: &mut irl::Lowerer,
    pr: &mut prb::Probe,
) bool {
    let am = pr.start();
    let key = skey_mix(0, m as u64 << 32 | nid as u64);
    let ki = switch g.kept_ix.get(&key) {
        Some(v) => (*v) as i64,
        None => (-2) as i64,
    };
    if ki >= 0 && g.try_claim_kept(ki as usize) {
        let sp = g.spill_ptr();
        lw_out.take_kept_with_spill(g.kept_mut(ki as usize), sp);
        pr.count(prb::C_TAKEN, 1);
        pr.stop(prb::P_ACQUIRE, am);
        return true;
    }
    if !closure {
        let pk = unsafe &*p;
        if pk.inl_store != null {
            if let Some(vb) = (unsafe &*(pk.inl_store as *const inl::InlineStore)).vec_body_ref(
                DefId { module: m, node: nid },
            ) {
                lw_out.body = irc::CoreBody::compact_from(vb);
                pr.count(prb::C_TAKEN, 1);
                pr.stop(prb::P_ACQUIRE, am);
                return true;
            }
        }
    }
    let ok = if closure {
        lw_out.lower_closure_body(nid)
    } else {
        lw_out.lower_fn(nid)
    };
    pr.count(prb::C_LOWERED, 1);
    pr.stop(prb::P_ACQUIRE, am);
    return ok;
}

pub(module) fn reach_roots(
    p: &loader::Package,
    g: &ig::InstGraph,
    live: *const bool,
    testing: bool,
    fns: &mut Vector<DefId>,
) {
    let mut entry = testing || p.lib_build;
    for m in 0..p.modules.len() {
        if !entry && p.is_root_module(m as ModuleId) && p.modules[m].has_ast {
            let a = p.module_ast_const(m as ModuleId);
            let its = a.at_const(a.root).as_data.program.items;
            for i in 0..its.len {
                let nid = a.list(its)[i as usize];
                entry = entry || a.at_const(nid).kind == NodeKind::NODE_FUNCTION && p.is_entry(m as ModuleId, nid);
            }
        }
    }
    for m in 0..p.modules.len() {
        if !module_emits(p, live, m) {
            continue;
        }
        let a = p.module_ast_const(m as ModuleId);
        let proj = p.modules[m].pkg == loader::PKG_PROJECT;
        let lib = p.lib_build && !p.lib_exports_c && proj;
        let all = !entry && proj;
        let its = a.at_const(a.root).as_data.program.items;
        for i in 0..its.len {
            let nid = a.list(its)[i as usize];
            let n = a.at_const(nid);
            if n.kind == NodeKind::NODE_FUNCTION {
                if reach_root(p, a, m as ModuleId, nid, testing, all || lib && vis_exported(a.ext(nid).function.vis)) {
                    fns.push(DefId { module: m as ModuleId, node: nid });
                }
            } else if n.kind == NodeKind::NODE_CONST {
                if !n.as_const_def().is_extern && reach_root(p, a, m as ModuleId, nid, false, false) {
                    fns.push(DefId { module: m as ModuleId, node: nid });
                }
            } else if n.kind == NodeKind::NODE_EXTEND && a.ext(nid).extend_def.generics.len == 0 && !p.is_gen_tmpl_ext(
                m as ModuleId,
                nid,
            ) {
                let ms = a.ext(nid).extend_def.items;
                for j in 0..ms.len {
                    let mid = a.list(ms)[j as usize];
                    let mn = a.at_const(mid);
                    if mn.kind == NodeKind::NODE_FUNCTION && reach_root(
                        p,
                        a,
                        m as ModuleId,
                        mid,
                        testing,
                        all || lib && vis_exported(a.ext(mid).function.vis),
                    ) {
                        fns.push(DefId { module: m as ModuleId, node: mid });
                    }
                }
            }
        }
    }
    let fixed: [(str, str); 3] = [("Global", "alloc"), ("Global", "dealloc"), ("str", "from_cstr")];
    for (ty, name) in fixed {
        let h = p.prelude_lookup(ty, true);
        if h.node != NODE_NONE {
            let md = g.method_named(DefId { module: h.mid, node: h.node }, name);
            if md.node != NODE_NONE {
                fns.push(md);
            }
        }
    }
}

fn cemit_tuc_replay(p: &mut loader::Package, cem: &mut cbe::CEmit, m: usize, t: &tuc::Tuc, acc: &mut SeedAcc) i32 {
    let mut rd = t.open(m);
    let mut tab = Vector::<tuc::TtEnt>::new();
    let mut dn = Vector::<NodeId>::new();
    if !rd.read_table(p, t, &mut tab, &mut dn) {
        return 1;
    }
    let mut idc = Map::<u64, u64>::new();
    let nev = rd.r32() as usize;
    let mut ev = mbe::RecEv::blank(0);
    for _i in 0..nev {
        if !rd.read_ev(&mut ev) || !tuc::ev_patch(p, &tab, &dn, &mut idc, &mut ev) {
            return 2;
        }
        if ev.kind == mbe::RK_CHUNK {
            acc.chunk(m as u64, m as ModuleId, &ev.s1, false, &mut cem.mg.rec);
        } else if ev.kind == mbe::RK_ENV {
            acc.env_names.push(ev.h);
            acc.env_bodies.push(ev.s1.clone());
            acc.env_own.push(m as ModuleId);
        } else if ev.kind == mbe::RK_AUX {
            cem.aux_replay(ev.h, ev.a as ModuleId, &ev.s1);
        } else if ev.kind == mbe::RK_EFWD {
            cem.env_fwd.push_str(&ev.s1);
        } else if ev.kind == mbe::RK_EDGE {
            for k in 0..ev.xs.len() {
                cem.mg.mark_used(ev.xs[k] as ModuleId);
            }
        } else if ev.kind == mbe::RK_TNEED {
            let mut k: usize = 0;
            while k + 1 < ev.xs.len() {
                let key = ev.xs[k] as u64 | ev.xs[k + 1] as u64 << 32;
                cem.mg.need_name(key, (key & 1) != 0);
                k += 2;
            }
        } else if ev.kind == mbe::RK_HEDGE {
            cem.hdr_k.push(ev.a as ModuleId);
            cem.hdr_h.push(ev.h);
        } else if ev.kind == mbe::RK_MAIN {
            acc.have_main = true;
            acc.main_mod = m as u64;
            acc.main_argv = ev.a != 0;
        } else if ev.kind == mbe::RK_FNREF {
            cem.mg.fn_ref(ev.a as ModuleId, ev.b);
        } else {
            cem.tuc_replay(&ev);
        }
    }
    if !rd.ok || rd.at != rd.end {
        return 2;
    }
    return 0;
}

pub(module) fn cemit_seed_module(
    p: &mut loader::Package,
    cem: &mut cbe::CEmit,
    g: &mut ig::InstGraph,
    dow: &mut DropCtx,
    cl_cache: &mut Map<u64, u64>,
    clws: &mut Vector<irl::Lowerer>,
    m: usize,
    testing: bool,
    verbose: bool,
    acc: &mut SeedAcc,
) {
    let a = p.module_ast_const(m as ModuleId);
    let its = a.at_const(a.root).as_data.program.items;
    let mut cands = Vector::<NodeId>::new();
    for i in 0..its.len {
        let nid = a.list(its)[i as usize];
        let n = a.at_const(nid);
        if n.kind == NodeKind::NODE_FUNCTION {
            cands.push(nid);
        } else if n.kind == NodeKind::NODE_EXTEND {
            let ms = a.ext(nid).extend_def.items;
            for j in 0..ms.len {
                let mid2 = a.list(ms)[j as usize];
                if a.at_const(mid2).kind == NodeKind::NODE_FUNCTION {
                    cands.push(mid2);
                }
            }
        }
    }
    for i in 0..cands.len() {
        let nid = cands[i];
        if cem.mg.fn_pred != null && !unsafe (*cem.mg.fn_pred).contains(&(m as u64 << 32 | nid as u64)) {
            continue;
        }
        cemit_seed_fn(p, cem, g, dow, cl_cache, clws, m, nid, testing, verbose, acc);
    }
}

pub(module) fn seed_emits(p: &loader::Package, cem: &mut cbe::CEmit, m: ModuleId, nid: NodeId, testing: bool) bool {
    let a = p.module_ast_const(m);
    let n = a.at_const(nid);
    if n.kind != NodeKind::NODE_FUNCTION || a.ext(nid).function.is_extern() || a.ext(nid).function.body == NODE_NONE || a.ext(
        nid,
    ).function.is_ghost() {
        return false;
    }
    if a.ext(nid).function.needs_features() && (a.attr_of(nid, AttrKind::ATTR_SIMD_IMPL) != null || !tgt::isa(p.arch).fn_features && !cf::contains(
        p.features,
        p.fn_features(m, nid),
    )) {
        return false;
    }
    return (testing || !is_test_item(a, nid)) && !cem.mg.in_generic_extend(m, nid);
}

// Lower (or reuse borrowck-kept Core IR), elaborate drops, and emit C for one non-generic seed
// function `nid` in module `m`, recording its prototype, body chunk, and nested closure bodies in `acc`.
pub(module) fn cemit_seed_fn(
    p: &mut loader::Package,
    cem: &mut cbe::CEmit,
    g: &mut ig::InstGraph,
    dow: &mut DropCtx,
    cl_cache: &mut Map<u64, u64>,
    clws: &mut Vector<irl::Lowerer>,
    m: usize,
    nid: NodeId,
    testing: bool,
    verbose: bool,
    acc: &mut SeedAcc,
) {
    let a = p.module_ast_const(m as ModuleId);
    if !seed_emits(p, cem, m as ModuleId, nid, testing) {
        return;
    }
    let mut lw = irl::Lowerer::new(p, m as ModuleId, nid);
    if !cemit_take_body(g, p, m as ModuleId, nid, false, &mut lw, &mut dow.pr) {
        return;
    }
    let own = cem.mg.fn_pred == null || unsafe (*cem.mg.fn_pred).contains(&(m as u64 << 32 | nid as u64));
    if lw.body.is_generic {
        return;
    }
    dow.apply_drops(&mut lw);
    if !dow.inl.off && inl::holds_vector(&lw.body, p) {
        let mut sites = Vector::<BoundSite>::new();
        bind_calls(cem, dow, &mut lw, &mut sites, false);
    }
    let mut sym = String::new();
    let sm9 = cem.pr.start();
    let tgt = cem.mg.method_target(m as ModuleId, nid);
    let sym_ok9 = cem.mg.fn_sym(m as ModuleId, nid, tgt, &mut sym);
    cem.pr.stop(prb::P_SYM, sm9);
    if !sym_ok9 {
        return;
    }
    if sym.as_str() == "assert" || sym.as_str() == "assert_eq" || sym.as_str() == "assert_ne" || sym.as_str() == "assert_no_alloc" || sym.as_str() == "assert_allocs" {
        return;
    }
    cem.out.clear();
    let is_main = sym.as_str() == "main";
    if is_main {
        sym.truncate(0);
        sym.push_str("__sc_user_main");
    }
    let mut gfs = Vector::<String>::new();
    let mut gts = Vector::<TypeId>::new();
    let mut gns = Vector::<NodeId>::new();
    let is_glue = cemit_free_glue_fields(p, cem, m as ModuleId, nid, tgt, &mut gfs, &mut gts, &mut gns);
    if is_glue {
        sym.push_str("__fb");
    }
    cem.noret = a.attr_of(nid, AttrKind::ATTR_NORETURN) != null;
    cem.fn_attrs.truncate(0);
    cem.fs = p.fn_set(m as ModuleId, nid);
    if cem.spells(m as ModuleId) {
        cemit_fn_attrs(p, m as ModuleId, nid, &lw.body, cem.fs, &mut cem.fn_attrs);
    }
    if cem.emit_fn(&lw.body, &sym) {
        acc.seeds += 1;
        if is_main {
            acc.have_main = true;
            acc.main_mod = m as u64;
            acc.main_argv = a.ext(nid).function.params.len != 0;
            if cem.mg.rec_on {
                let mut ev9 = mbe::RecEv::blank(mbe::RK_MAIN);
                ev9.a = acc.main_argv as u32;
                cem.mg.rec.push(ev9);
            }
        }
        acc.chunk(m as u64, m as ModuleId, &cem.out, cem.mg.rec_on, &mut cem.mg.rec);
        cem.lir_claim(m as u32, "a function", own);
        if is_glue {
            let mut wok = true;
            if cem.spells(m as ModuleId) {
                let mut wr = String::new();
                let bs9 = cem.out.as_str();
                let mut le = 0 as usize;
                while le < bs9.len() && bs9.byte_at(le) != 10 {
                    le += 1;
                }
                let sig = bs9.slice(0, le);
                let mut cut = 0 as usize;
                while cut + 4 < sig.len() && sig.slice(cut, cut + 5) != "__fb(" {
                    cut += 1;
                }
                wr.push_str(sig.slice(0, cut));
                wr.push_str(sig.slice(cut + 4, sig.len()));
                let mut selfp = String::new();
                cem.lspell(lw.body.returns, &mut selfp);
                wr.push_str("\n  ");
                wr.push_str(&sym);
                wr.push_str("(");
                wr.push_string(&selfp);
                wr.push_str(");\n");
                for gi in 0..gfs.len() {
                    if !wok {
                        break;
                    }
                    let mut fe9 = String::new();
                    let mut frm9 = m as ModuleId;
                    let mut frt9 = gts[gi];
                    let _ = cem.mg.resolve(m as ModuleId, gts[gi], &mut frm9, &mut frt9);
                    wok = cem.free_expr(frm9, frt9, &mut fe9);
                    if wok {
                        wr.push_str("  ");
                        wr.push_string(&fe9);
                        if cem.mg.is_zst(frm9, frt9) {
                            wr.push_str("(");
                            let mut zr9 = String::new();
                            let _ = cem.zst_sentinel_ref(frm9, frt9, &mut zr9);
                            wr.push_string(&zr9);
                            wr.push_str(");\n");
                        } else {
                            wr.push_str("(&");
                            wr.push_string(&selfp);
                            wr.push_str("->");
                            wr.push_string(&gfs[gi]);
                            wr.push_str(");\n");
                        }
                    }
                }
                wr.push_str("}\n");
                if wok {
                    acc.chunk(m as u64, m as ModuleId, &wr, cem.mg.rec_on, &mut cem.mg.rec);
                }
            }
            if wok {
                let a9 = unsafe &mut *p.module_ast_ptr(m as ModuleId);
                let st9 = a9.intern_type(
                    Ty { kind: TYPE_STRUCT, module: m as ModuleId, as_data: TyAs { decl: tgt.node } },
                );
                let wsym = sym.as_str().slice(0, sym.len() - 4);
                cem.lir_free_wrapper(m as ModuleId, st9, wsym, &sym, gns[0..gns.len()]);
                cem.lir_claim(m as u32, "a `free` wrapper", own);
            }
        }
        cemit_closure_queue(
            p,
            cem,
            g,
            dow,
            cl_cache,
            clws,
            m as ModuleId,
            m as u64,
            &lw.closures,
            cem.mg.rec_on,
            own,
            acc,
        );
    } else {
        acc.seed_skip += 1;
        if verbose {
            eprint("seed-emit-fail: `{}` {}\n", sym.as_str(), cem.err);
        }
    }
}

fn cemit_closure_queue(
    p: &mut loader::Package,
    cem: &mut cbe::CEmit,
    g: &mut ig::InstGraph,
    dow: &mut DropCtx,
    cl_cache: &mut Map<u64, u64>,
    clws: &mut Vector<irl::Lowerer>,
    m: ModuleId,
    key: u64,
    roots: &Vector<NodeId>,
    rec: bool,
    own: bool,
    acc: &mut SeedAcc,
) {
    let mut clsq = roots.clone();
    let mut cqi: usize = 0;
    while cqi < clsq.len() {
        let cn = clsq[cqi];
        cqi += 1;
        let ckey = skey_mix(0, m as u64 << 32 | cn as u64);
        let ci = switch cl_cache.get(&ckey) {
            Some(v) => *v,
            None => {
                let mut cl = irl::Lowerer::new(p, m, cn);
                let mut slot = 0xFFFFFFFFFFFFFFFFu64;
                if cemit_take_body(g, p, m, cn, true, &mut cl, &mut dow.pr) {
                    dow.apply_drops(&mut cl);
                    slot = clws.len() as u64;
                    clws.push(cl);
                }
                cl_cache.insert(ckey, slot);
                slot
            },
        };
        let clp: *const irl::Lowerer = if ci != 0xFFFFFFFFFFFFFFFFu64 {
            clws.at(ci as usize)
        } else {
            null
        };
        let mut csym = String::new();
        let mut envs = String::new();
        if !cemit_queued_closure(cem, m, cn, clp, &mut clsq, &mut csym, &mut envs) {
            acc.clos_skip += 1;
            continue;
        }
        acc.clos_ok += 1;
        if envs.len() != 0 {
            let eh9 = fnv_cont(fnv(&csym), "_env");
            if rec {
                let mut ev9 = mbe::RecEv::blank(mbe::RK_ENV);
                ev9.h = eh9;
                ev9.s1 = envs.clone();
                cem.mg.rec.push(ev9);
            }
            acc.env_names.push(eh9);
            acc.env_bodies.push(envs);
            acc.env_own.push(m);
        }
        acc.chunk(key, m, &cem.out, rec, &mut cem.mg.rec);
        cem.lir_claim(m, "a closure", own);
    }
}

fn cemit_queued_closure(
    cem: &mut cbe::CEmit,
    m: ModuleId,
    cn: NodeId,
    clp: *const irl::Lowerer,
    clsq: &mut Vector<NodeId>,
    csym: &mut String,
    envs: &mut String,
) bool {
    cem.mg.closure_sym(m, cn, csym);
    cem.out.clear();
    if clp == null {
        return false;
    }
    let cl = unsafe &*clp;
    for x in 0..cl.closures.len() {
        clsq.push(cl.closures[x]);
    }
    return cem.emit_closure(&cl.body, m, cn, csym.as_str(), envs);
}

// Per-worker C-emission shard owning an isolated `CEmit` and `SeedAcc` plus capture marks (`dmarks`)
// that slice emitted outputs per unit so parallel results merge in exact canonical module order.
pub(module) struct SeedShard {
    pub(package) cem: cbe::CEmit,
    pub(package) acc: SeedAcc,
    pub(package) used: bool,
    pub(package) dmarks: Vector<CapMark>,
    pub(package) douts: Vector<u8>,
    pub(package) derrs: Vector<str<'static>>,
    pub(package) dvix: Vector<u64>,
    pub(package) dvkeys: Vector<u64>,
    pub(package) dvars: Vector<irl::Lowerer>,
    pub(package) dclo_keys: Vector<u64>,
    pub(package) dclo: Vector<irl::Lowerer>,
    pub(package) deps: Vector<u64>,
}

// High-water cursor snapshot across every append-only buffer in a `SeedShard` used to replay one
// seed or demand unit's exact slice into the master `CEmit` during deterministic merge.
pub(module) struct CapMark {
    pub(package) env: u32,
    pub(package) stat: u32,
    pub(package) glue: u32,
    pub(package) ext: u32,
    pub(package) dyd: u32,
    pub(package) dyt: u32,
    pub(package) blk: u32,
    pub(package) sent: u32,
    pub(package) ti: u32,
    pub(package) ca: u32,
    pub(package) aux: u32,
    pub(package) dem: u32,
    pub(package) agg: u32,
    pub(package) dynr: u32,
    pub(package) wrap: u32,
    pub(package) pack: u32,
    pub(package) chunks: u32,
    pub(package) bodies: u64,
    pub(package) protos: u64,
    pub(package) envn: u32,
    pub(package) dclo: u32,
    pub(package) hedge: u32,
    pub(package) fndem: u32,
}

pub(module) const fn cap_zero() CapMark {
    return CapMark {};
}

extend SeedShard {
    pub(module) fn new(
        proto: &cbe::CEmit,
        ch: TuBufs,
        used: bool,
        env_defined: &Vector<u64>,
        ext_keys: &Vector<u64>,
        ctx: i64,
        pred: *const Set<u64>,
    ) SeedShard {
        let cem = if used {
            cbe::CEmit::new_like(proto)
        } else {
            cbe::CEmit::new_empty(proto)
        };
        let mut sh = SeedShard { cem: cem, acc: SeedAcc::new(ch), used: used };
        sh.cem.mg.fn_pred = pred;
        if used {
            sh.cem.collect_demand = true;
            sh.cem.mg.agg_on = true;
            if !sh.cem.shares() {
                sh.cem.env_skip.reserve(env_defined.len());
                for ei in 0..env_defined.len() {
                    sh.cem.env_skip.insert(env_defined[ei], 1);
                }
                for k in 0..ext_keys.len() {
                    sh.cem.ext_backed.insert(ext_keys[k]);
                }
            }
            sh.cem.sh_on = true;
            sh.cem.mg.sh_on = true;
            sh.cem.mg.mark_ctx = ctx;
        }
        return sh;
    }

    const fn cap_of(self: &Self) CapMark {
        let sc = &self.cem;
        return CapMark {
            env: sc.sh_env_k.len() as u32,
            stat: sc.sh_stat_k.len() as u32,
            glue: sc.sh_glue_k.len() as u32,
            ext: sc.sh_ext_k.len() as u32,
            dyd: sc.sh_dyd_k.len() as u32,
            dyt: sc.sh_dyt_k.len() as u32,
            blk: sc.sh_blk_k.len() as u32,
            sent: sc.sh_sent_k.len() as u32,
            ti: sc.sh_ti_k.len() as u32,
            ca: sc.sh_ca_k.len() as u32,
            aux: sc.sh_aux_k.len() as u32,
            dem: sc.demand.len() as u32,
            agg: sc.mg.sh_agg_k.len() as u32,
            dynr: sc.mg.dyn_reqs.len() as u32,
            wrap: sc.mg.wrap_reqs.len() as u32,
            pack: sc.mg.pack_reqs.len() as u32,
            chunks: self.acc.ch.chunk_mod.len() as u32,
            bodies: self.acc.ch.bufs.at(0).len() as u64,
            protos: self.acc.protos.len() as u64,
            envn: self.acc.env_names.len() as u32,
            dclo: self.dclo_keys.len() as u32,
            hedge: sc.hdr_k.len() as u32,
            fndem: sc.mg.fn_dem.len() as u32,
        };
    }
}

// Worker context for parallel seed-module C emission; each module owns a disjoint `SeedShard` slot.
pub(module) struct SeedPoolCtx {
    pub(package) p: *mut loader::Package,
    pub(package) g: *mut ig::InstGraph,
    pub(package) shards: *mut SeedShard,
    pub(package) mods: *const usize,
    pub(package) dslots: *mut Vector<Option<DropCtx>>,
    pub(package) testing: bool,
    pub(package) verbose: bool,
}

pub(module) fn cemit_seed_job_w(raw: *mut void, j: u32, wid: usize) {
    let c = unsafe &*(raw as *const SeedPoolCtx);
    prt::preempt_mask_enter();
    let dow = unsafe &mut *dctx_worker(c.dslots, c.p, wid);
    let p = unsafe &mut *c.p;
    let m = unsafe c.mods[j as usize];
    let o = unsafe &mut *(c.shards + m);
    let mut cl_cache = replace(&mut dow.cl_cache, Map::<u64, u64>::new());
    let mut clws = replace(&mut dow.clws, Vector::<irl::Lowerer>::new());
    cl_cache.clear();
    clws.clear();
    o.cem.swap_caches(&mut dow.lc);
    o.cem.mg.swap_escapes(&mut dow.esc);
    o.cem.mg.swap_layout(&mut dow.lay);
    dow.deps_on(o.cem.mg.rec_on);
    cemit_seed_module(
        p,
        &mut o.cem,
        unsafe &mut *c.g,
        dow,
        &mut cl_cache,
        &mut clws,
        m,
        c.testing,
        c.verbose,
        &mut o.acc,
    );
    o.deps = dow.deps_off();
    o.cem.swap_caches(&mut dow.lc);
    o.cem.mg.swap_escapes(&mut dow.esc);
    o.cem.mg.swap_layout(&mut dow.lay);
    cl_cache.clear();
    clws.clear();
    dow.cl_cache = cl_cache;
    dow.clws = clws;
    prt::preempt_mask_exit();
}

pub(module) fn relower(
    lw: &mut irl::Lowerer,
    node: NodeId,
    subs: &Vector<mbe::MSub>,
    dow: &mut DropCtx,
    ph: usize,
    ct: usize,
) bool {
    for i in 0..subs.len() {
        let sb = *subs.at(i);
        lw.env.push(irl::LSub { pm: sb.pm, pnode: sb.pnode, am: sb.am, at: sb.at });
    }
    let t0 = dow.pr.start();
    let ok = lw.lower_fn(node);
    dow.pr.stop(ph, t0);
    dow.pr.count(ct, 1);
    if ok {
        dow.apply_drops(lw);
    }
    return ok;
}

fn bound_variant(cem: &mut cbe::CEmit, dow: &mut DropCtx, base: &irl::Lowerer, subs: &Vector<mbe::MSub>) Option<
    irl::Lowerer
> {
    if dow.inl.off {
        return None;
    }
    cem.mg.clear_subs();
    for i in 0..subs.len() {
        cem.mg.push_msub(*subs.at(i));
    }
    let r = bound_variant_in(cem, dow, base, subs);
    cem.mg.clear_subs();
    return r;
}

fn bound_variant_in(cem: &mut cbe::CEmit, dow: &mut DropCtx, base: &irl::Lowerer, subs: &Vector<mbe::MSub>) Option<
    irl::Lowerer
> {
    let mut sites = Vector::<BoundSite>::new();
    dow.inl.only_fixed = !inl::holds_vector(&base.body, base.p());
    bound_calls(cem, dow, base.p(), &base.body, &mut sites);
    dow.inl.only_fixed = false;
    if sites.len() == 0 {
        return None;
    }
    let m = base.body.module;
    let mut binds = Vector::<inl::GBind>::new();
    let mut i = subs.len();
    while i > 0 {
        i -= 1;
        let sb = *subs.at(i);
        let mut g = TYPE_NONE;
        if cem.mg.ground(sb.am, sb.at, m, &mut g) {
            binds.push(inl::GBind { pm: sb.pm, pnode: sb.pnode, at: g });
        }
    }
    let mut out = irl::Lowerer::new(base.pkg, m, base.body.owner.node);
    out.body = irc::CoreBody::compact_from(&base.body);
    out.closures = base.closures.clone();
    if !inl::ground_body(&mut out, &binds) {
        return None;
    }
    let fixed = !inl::holds_vector(&out.body, out.p());
    bind_calls(cem, dow, &mut out, &mut sites, fixed);
    return Some(out);
}

fn bind_calls(
    cem: &mut cbe::CEmit,
    dow: &mut DropCtx,
    lw: &mut irl::Lowerer,
    sites: &mut Vector<BoundSite>,
    fixed: bool,
) {
    dow.inl.only_fixed = fixed;
    bind_rounds(cem, dow, lw, sites);
    dow.inl.only_fixed = false;
}

fn bind_rounds(cem: &mut cbe::CEmit, dow: &mut DropCtx, lw: &mut irl::Lowerer, sites: &mut Vector<BoundSite>) {
    for r in 0..inl::MAX_DEPTH {
        bound_calls(cem, dow, lw.p(), &lw.body, sites);
        if r == 0 && sites.len() == 0 {
            return;
        }
        for k in 0..sites.len() {
            let st = *sites.at(k);
            let mut tm = lw.body.block(st.blk).term;
            tm.callee = st.md;
            tm.iface = TYPE_NONE;
            tm.recv = st.recv;
            tm.targs_start += tm.targs_len - st.own;
            tm.targs_len = st.own;
            lw.body.set_term(st.blk, tm);
        }
        if dow.apply_drops(lw) == 0 {
            return;
        }
    }
}

pub(module) fn demand_key(cem: &cbe::CEmit, dsk: &mut Vector<u64>, di: usize) u64 {
    if dsk.len() <= di {
        dsk.resize_default(cem.demand.len());
    }
    if dsk[di] == 0 {
        dsk[di] = fnv(&cem.demand.at(di).sym);
    }
    return dsk[di];
}

// Deferred generic-bound method call site recorded during demand draining for downstream emission.
struct BoundSite {
    pub(package) blk: u32,
    pub(package) md: DefId,
    pub(package) recv: TypeId,
    pub(package) own: u32,
}

fn bound_calls(
    cem: &mut cbe::CEmit,
    dow: &DropCtx,
    pkg: &loader::Package,
    b: &irc::CoreBody,
    sites: &mut Vector<BoundSite>,
) {
    sites.clear();
    for i in 0..b.blocks_len() {
        let t = b.block(i as u32).term;
        let mut rv = TYPE_NONE;
        let md = cem.bound_target(b, &t, &mut rv);
        if md.node == NODE_NONE || !dow.inl.kept(md) || dow.inl.only_fixed && !dow.inl.fixed_result(pkg, md) && !inl::always_native(
            pkg,
            md,
        ) {
            continue;
        }
        let own = pkg.module_ast_const(md.module).ext(md.node).function.generics.len;
        if t.targs_len >= own {
            sites.push(BoundSite { blk: i as u32, md: md, recv: rv, own: own });
        }
    }
}

fn zst_key(mg: &mut mbe::Mangler, d: DefId, subs: &Vector<mbe::MSub>) u64 {
    return skey_mix(skey_mix(0, d.module as u64 << 32 | d.node as u64), mg.chain_zst_bits(subs));
}

// Emit one demanded monomorphized function `cem.dem[di]` serially: lower or fetch its cached Core IR
// body, run drop elaboration and inline/BCE transforms, and emit C plus any newly demanded closures.
pub(module) fn cemit_drain_demand(
    p: &mut loader::Package,
    cem: &mut cbe::CEmit,
    g: &mut ig::InstGraph,
    dow: &mut DropCtx,
    lw_cache: &mut Map<u64, u64>,
    lws: &mut Vector<irl::Lowerer>,
    cl_cache: &mut Map<u64, u64>,
    clws: &mut Vector<irl::Lowerer>,
    cfs: &mut Vector<cfl::CFlow>,
    cf_ok: &mut Vector<bool>,
    done: &mut Map<u64, u64>,
    dsk: &mut Vector<u64>,
    sa_seen: &mut Map<u64, u64>,
    di: usize,
    verbose: bool,
    acc: &mut SeedAcc,
    reasons: &mut Vector<str<'static>>,
    rcounts: &mut Vector<u64>,
) {
    let d_def = cem.demand.at(di).def;
    let dk = demand_key(cem, dsk, di);
    let seen = done.contains_key(&dk);
    if seen {
        return;
    }
    let d_sym = cem.demand.at(di).sym.clone();
    let d_subs = mbe::subs_copy(&cem.demand.at(di).subs);
    let key = skey_mix(0, d_def.module as u64 << 32 | d_def.node as u64);
    let li = switch lw_cache.get(&key) {
        Some(v) => *v,
        None => {
            let mut lw = irl::Lowerer::new(p, d_def.module, d_def.node);
            let okl = cemit_take_body(&mut *g, p, d_def.module, d_def.node, false, &mut lw, &mut dow.pr);
            let mut slot = 0xFFFFFFFFFFFFFFFFu64;
            if okl {
                count_template(&lw.body, &mut dow.pr);
                if !relowered(&lw.body) {
                    dow.apply_drops(&mut lw);
                }
                slot = lws.len() as u64;
                lws.push(lw);
            } else {
                eprint("inst-lower-fail: `{}` {}\n", d_sym.as_str(), lw.err);
            }
            lw_cache.insert(key, slot);
            slot
        },
    };
    if li == 0xFFFFFFFFFFFFFFFFu64 {
        acc.inst_skip += 1;
        return;
    }
    let d_sfx = cem.demand.at(di).sfx.clone();
    cemit_inst_asserts(p, &mut cem.mg, d_def, &d_subs, dk, sa_seen);
    let mut li2 = li;
    let mut own_slot = false;
    let mut own_at: u64 = 0;
    if lws.at(li as usize).body.has_reflect || lws.at(li as usize).body.has_lists {
        let mut lw2 = irl::Lowerer::new(p, d_def.module, d_def.node);
        let okr9 = relower(&mut lw2, d_def.node, &d_subs, dow, prb::P_RELOWER_REFLECT, prb::C_RELOWER_REFLECT);
        if okr9 {
            cemit_inst_error(p, d_def, &d_subs, &lw2);
            lws.push(lw2);
            li2 = lws.len() as u64 - 1;
            own_slot = true;
            own_at = li2;
        } else {
            if verbose {
                eprint("inst-lower-fail: `{}` {}\n", d_sym.as_str(), lw2.err);
            }
            acc.inst_skip += 1;
            return;
        }
    } else if lws.at(li as usize).body.has_zst_cond {
        let zkey = zst_key(&mut cem.mg, d_def, &d_subs);
        let zi = switch lw_cache.get(&zkey) {
            Some(v) => *v,
            None => {
                let mut lw2 = irl::Lowerer::new(p, d_def.module, d_def.node);
                let mut slot2 = 0xFFFFFFFFFFFFFFFFu64;
                let okr9 = relower(&mut lw2, d_def.node, &d_subs, dow, prb::P_RELOWER_ZST, prb::C_RELOWER_ZST);
                if okr9 {
                    slot2 = lws.len() as u64;
                    lws.push(lw2);
                } else {
                    if verbose {
                        eprint("inst-lower-fail: `{}` {}\n", d_sym.as_str(), lw2.err);
                    }
                }
                lw_cache.insert(zkey, slot2);
                slot2
            },
        };
        if zi == 0xFFFFFFFFFFFFFFFFu64 {
            acc.inst_skip += 1;
            return;
        }
        li2 = zi;
    }
    switch bound_variant(cem, dow, lws.at(li2 as usize), &d_subs) {
        Some(bv) => {
            if !own_slot {
                own_slot = true;
                own_at = lws.len() as u64;
            }
            lws.push(bv);
            li2 = lws.len() as u64 - 1;
        },
        None => {},
    }
    cem.mg.clear_subs();
    for i2 in 0..d_subs.len() {
        cem.mg.push_msub(*d_subs.at(i2));
    }
    cem.mg.clos_sfx.truncate(0);
    cem.mg.clos_sfx.push_string(&d_sfx);
    cem.mg.clos_ids.truncate(0);
    for c2 in 0..lws.at(li2 as usize).closures.len() {
        cem.mg.clos_ids.push(lws.at(li2 as usize).closures[c2]);
    }
    {
        while cfs.len() <= li2 as usize {
            cfs.push(cfl::CFlow::new_empty());
            cf_ok.push(false);
        }
        if !cf_ok[li2 as usize] && !p.native {
            let cfp = &mut cfs[li2 as usize];
            cfp.build_into(&lws.at(li2 as usize).body);
            cf_ok.set(li2 as usize, true);
        }
        cem.cf_ext = cfs.at(li2 as usize);
    }
    cem.out.clear();
    cem.fn_attrs.truncate(0);
    cem.fs = demand_set(p, cem.demand.at(di));
    if cem.spells(d_def.module) {
        cemit_fn_attrs(p, d_def.module, d_def.node, &lws.at(li2 as usize).body, cem.fs, &mut cem.fn_attrs);
    }
    cem.mg.mark_ctx = mbe::CTX_INST | d_def.module as i64;
    let em_ok9 = cem.emit_fn(&lws.at(li2 as usize).body, &d_sym);
    cem.cf_ext = null;
    if em_ok9 {
        done.insert(dk, 1);
        acc.inst_ok += 1;
        cem.pr.count(prb::C_INSTANCES, 1);
        acc.chunk(65534, d_def.module, &cem.out, false, &mut cem.mg.rec);
        cem.lir_claim(d_def.module, "an instance", false);
        cemit_closure_queue(
            p,
            cem,
            g,
            dow,
            cl_cache,
            clws,
            d_def.module,
            65534,
            &lws.at(li2 as usize).closures,
            false,
            false,
            acc,
        );
    } else {
        if verbose {
            eprint("inst-emit-fail: `{}` {}\n", d_sym.as_str(), cem.err);
        }
        let mut found = false;
        for r2 in 0..reasons.len() {
            if reasons[r2] == cem.err {
                rcounts.set(r2, rcounts[r2] + 1);
                found = true;
                break;
            }
        }
        if !found {
            reasons.push(cem.err);
            rcounts.push(1);
        }
    }
    cem.mg.clear_subs();
    cem.mg.clos_sfx.truncate(0);
    cem.mg.clos_ids.truncate(0);
    if own_slot {
        lws.truncate(own_at as usize);
        cfs.truncate(own_at as usize);
        cf_ok.truncate(own_at as usize);
    }
}

// Parallel worker context for draining a wave of demanded monomorphizations into per-worker `SeedShard`s.
struct DrainPoolCtx {
    pub(package) p: *mut loader::Package,
    pub(package) g: *mut ig::InstGraph,
    pub(package) dsh: *mut SeedShard,
    pub(package) sbounds: *const u64,
    pub(package) dslots: *mut Vector<Option<DropCtx>>,
    pub(package) dem: *const Vector<cbe::Demand>,
    pub(package) lws: *const Vector<irl::Lowerer>,
    pub(package) cfs: *const Vector<cfl::CFlow>,
    pub(package) lwc: *const Map<u64, u64>,
    pub(package) clc: *const Map<u64, u64>,
    pub(package) clw: *const Vector<irl::Lowerer>,
    pub(package) widx: *const u64,
    pub(package) wli: *const u64,
    pub(package) verbose: bool,
}

fn cemit_drain_job_w(raw: *mut void, j: u32, wid: usize) {
    let t = unsafe &*(raw as *const DrainPoolCtx);
    let lo = if j == 0 {
        0u64
    } else {
        unsafe t.sbounds[(j - 1) as usize]
    };
    let hi = unsafe t.sbounds[j as usize];
    if lo == hi {
        return;
    }
    prt::preempt_mask_enter();
    let dow = unsafe &mut *dctx_worker(t.dslots, t.p, wid);
    let p = unsafe &mut *t.p;
    let o = unsafe &mut *(t.dsh + j as usize);
    let dem = unsafe &*t.dem;
    let lws = unsafe &*t.lws;
    let cfs = unsafe &*t.cfs;
    let lwc = unsafe &*t.lwc;
    let clc = unsafe &*t.clc;
    let clws0 = unsafe &*t.clw;
    o.cem.swap_caches(&mut dow.lc);
    o.cem.mg.swap_escapes(&mut dow.esc);
    o.cem.mg.swap_layout(&mut dow.lay);
    for w in lo..hi {
        let di = (unsafe t.widx[w as usize]) as usize;
        let li = unsafe t.wli[w as usize];
        cemit_drain_slice_one(p, t.g, o, dem, lws, cfs, lwc, clc, clws0, di, li, t.verbose, dow);
        o.dmarks.push(o.cap_of());
    }
    o.cem.swap_caches(&mut dow.lc);
    o.cem.mg.swap_escapes(&mut dow.esc);
    o.cem.mg.swap_layout(&mut dow.lay);
    prt::preempt_mask_exit();
}

// Worker body for one parallel demand item `dem[di]`: emit its C instantiation and nested closures
// into shard `o`, bracketed by `CapMark` snapshots for deterministic wave merge.
fn cemit_drain_slice_one(
    p: &mut loader::Package,
    gv: *mut ig::InstGraph,
    o: &mut SeedShard,
    dem: &Vector<cbe::Demand>,
    lws: &Vector<irl::Lowerer>,
    cfs: &Vector<cfl::CFlow>,
    lwc: &Map<u64, u64>,
    clc: &Map<u64, u64>,
    clws0: &Vector<irl::Lowerer>,
    di: usize,
    li: u64,
    verbose: bool,
    dow2: &mut DropCtx,
) {
    let d_def = dem.at(di).def;
    let d_sym = dem.at(di).sym.as_str();
    let d_subs = &dem.at(di).subs;
    let d_sfx = dem.at(di).sfx.as_str();
    let mut var_on = false;
    let mut user_err = false;
    let mut var_zkey: u64 = 0;
    let mut var_lw = irl::Lowerer::new(p, 0, NODE_NONE);
    let mut li2 = li;
    let mut cfp: *const cfl::CFlow = null;
    let mut cf_own = cfl::CFlow::new_empty();
    if lws.at(li as usize).body.has_reflect || lws.at(li as usize).body.has_lists {
        let mut lw2 = irl::Lowerer::new(p, d_def.module, d_def.node);
        let okr9 = relower(&mut lw2, d_def.node, d_subs, dow2, prb::P_RELOWER_REFLECT, prb::C_RELOWER_REFLECT);
        if okr9 {
            user_err = lw2.user_err != NODE_NONE;
            var_on = true;
            var_lw = lw2;
        } else {
            if verbose {
                eprint("inst-lower-fail: `{}` {}\n", d_sym, lw2.err);
            }
            o.douts.push(1);
            o.derrs.push("");
            o.dvix.push(0xFFFFFFFFFFFFFFFFu64);
            return;
        }
    } else if lws.at(li as usize).body.has_zst_cond {
        let sh0 = &mut o.cem;
        let zkey = zst_key(&mut sh0.mg, d_def, d_subs);
        let zi = switch lwc.get(&zkey) {
            Some(v) => *v,
            None => 0xFFFFFFFFFFFFFFFEu64,
        };
        if zi == 0xFFFFFFFFFFFFFFFFu64 {
            o.douts.push(1);
            o.derrs.push("");
            o.dvix.push(0xFFFFFFFFFFFFFFFFu64);
            return;
        }
        if zi != 0xFFFFFFFFFFFFFFFEu64 {
            li2 = zi;
        } else {
            let mut own9 = 0xFFFFFFFFFFFFFFFFu64;
            for k2 in 0..o.dvkeys.len() {
                if o.dvkeys[k2] == zkey {
                    own9 = k2 as u64;
                    break;
                }
            }
            if own9 != 0xFFFFFFFFFFFFFFFFu64 {
                var_on = true;
                var_zkey = zkey;
                li2 = 0xFFFFFFFFFFFFFFFFu64;
                o.dvix.push(own9);
            } else {
                let mut lw2 = irl::Lowerer::new(p, d_def.module, d_def.node);
                let okr9 = relower(&mut lw2, d_def.node, d_subs, dow2, prb::P_RELOWER_ZST, prb::C_RELOWER_ZST);
                if okr9 {
                    var_on = true;
                    var_zkey = zkey;
                    var_lw = lw2;
                } else {
                    if verbose {
                        eprint("inst-lower-fail: `{}` {}\n", d_sym, lw2.err);
                    }
                    o.douts.push(1);
                    o.derrs.push("");
                    o.dvix.push(0xFFFFFFFFFFFFFFFFu64);
                    return;
                }
            }
        }
    }
    let mut vix = 0xFFFFFFFFFFFFFFFFu64;
    if var_on {
        if li2 == 0xFFFFFFFFFFFFFFFFu64 {
            for k2 in 0..o.dvkeys.len() {
                if o.dvkeys[k2] == var_zkey {
                    vix = k2 as u64;
                    break;
                }
            }
        } else {
            vix = o.dvars.len() as u64;
            o.dvkeys.push(var_zkey);
            o.dvars.push(var_lw);
        }
    }
    let base = if var_on {
        o.dvars.at(vix as usize)
    } else {
        lws.at(li2 as usize)
    };
    let bv = bound_variant(&mut o.cem, dow2, base, d_subs);
    let bv_on = bv.is_some();
    let sh = &mut o.cem;
    sh.mg.mark_ctx = mbe::CTX_INST | d_def.module as i64;
    sh.mg.clear_subs();
    for i2 in 0..d_subs.len() {
        sh.mg.push_msub(*d_subs.at(i2));
    }
    sh.mg.clos_sfx.truncate(0);
    sh.mg.clos_sfx.push_str(d_sfx);
    sh.mg.clos_ids.truncate(0);
    let blw = if let Some(x) = &bv {
        x
    } else if var_on {
        o.dvars.at(vix as usize)
    } else {
        lws.at(li2 as usize)
    };
    for c2 in 0..blw.closures.len() {
        sh.mg.clos_ids.push(blw.closures[c2]);
    }
    if bv_on || var_on {
        if !p.native {
            cf_own.build_into(&blw.body);
        }
        cfp = &cf_own;
    } else {
        cfp = cfs.at(li2 as usize);
    }
    sh.cf_ext = cfp;
    sh.out.clear();
    sh.fn_attrs.truncate(0);
    sh.fs = demand_set(p, dem.at(di));
    if sh.spells(d_def.module) {
        cemit_fn_attrs(p, d_def.module, d_def.node, &blw.body, sh.fs, &mut sh.fn_attrs);
    }
    let em_ok9 = sh.emit_fn(&blw.body, d_sym);
    sh.cf_ext = null;
    if !em_ok9 {
        o.douts.push(2);
        o.derrs.push(sh.err);
        if li2 != 0xFFFFFFFFFFFFFFFFu64 || !var_on {
            o.dvix.push(vix);
        }
        return;
    }
    o.douts.push(pick(user_err, 3u8, 0u8));
    o.derrs.push("");
    if li2 != 0xFFFFFFFFFFFFFFFFu64 || !var_on {
        o.dvix.push(vix);
    }
    cbe::proto_of(&sh.out, &mut o.acc.protos);
    o.acc.ch.add(65534, d_def.module, &sh.out);
    sh.lir_claim(d_def.module, "an instance", false);
    let mut clsq = Vector::<NodeId>::new();
    for c2 in 0..blw.closures.len() {
        clsq.push(blw.closures[c2]);
    }
    let mut cqi: usize = 0;
    while cqi < clsq.len() {
        let cn = clsq[cqi];
        cqi += 1;
        let ckey = skey_mix(0, d_def.module as u64 << 32 | cn as u64);
        let mut shared_ci = switch clc.get(&ckey) {
            Some(v) => *v,
            None => 0xFFFFFFFFFFFFFFFEu64,
        };
        let mut own_ci = 0xFFFFFFFFFFFFFFFFu64;
        if shared_ci == 0xFFFFFFFFFFFFFFFEu64 {
            let mut known = false;
            for k2 in 0..o.dclo_keys.len() {
                if o.dclo_keys[k2] == ckey {
                    known = true;
                    if o.dclo.at(k2).body.blocks_len() != 0 {
                        own_ci = k2 as u64;
                    }
                    break;
                }
            }
            if !known {
                let mut cl = irl::Lowerer::new(p, d_def.module, cn);
                if cemit_take_body(unsafe &mut *gv, p, d_def.module, cn, true, &mut cl, &mut dow2.pr) {
                    dow2.apply_drops(&mut cl);
                    own_ci = o.dclo.len() as u64;
                    o.dclo_keys.push(ckey);
                    o.dclo.push(cl);
                } else {
                    o.dclo_keys.push(ckey);
                    o.dclo.push(irl::Lowerer::new(p, d_def.module, cn));
                }
            }
            shared_ci = 0xFFFFFFFFFFFFFFFFu64;
        }
        let clp: *const irl::Lowerer = if shared_ci < 0xFFFFFFFFFFFFFFFEu64 {
            clws0.at(shared_ci as usize)
        } else if own_ci != 0xFFFFFFFFFFFFFFFFu64 {
            o.dclo.at(own_ci as usize)
        } else {
            null
        };
        let mut csym = String::new();
        let mut envs = String::new();
        if cemit_queued_closure(sh, d_def.module, cn, clp, &mut clsq, &mut csym, &mut envs) {
            o.acc.clos_ok += 1;
            if envs.len() != 0 {
                o.acc.env_names.push(fnv_cont(fnv(&csym), "_env"));
                o.acc.env_bodies.push(envs);
                o.acc.env_own.push(d_def.module);
            }
            cbe::proto_of(&sh.out, &mut o.acc.protos);
            o.acc.ch.add(65534, d_def.module, &sh.out);
            sh.lir_claim(d_def.module, "a closure", false);
        } else {
            o.acc.clos_skip += 1;
        }
    }
    sh.mg.clear_subs();
    sh.mg.clos_sfx.truncate(0);
    sh.mg.clos_ids.truncate(0);
}

// Worker context for pre-lowering generic function templates in parallel before demand draining.
struct LowPoolCtx {
    pub(package) p: *mut loader::Package,
    pub(package) g: *mut ig::InstGraph,
    pub(package) defs: *const u64,
    pub(package) res: *mut irl::Lowerer,
    pub(package) cfr: *mut cfl::CFlow,
    pub(package) oks: *mut bool,
    pub(package) dslots: *mut Vector<Option<DropCtx>>,
}

fn cemit_low_job_w(raw: *mut void, j: u32, wid: usize) {
    let t = unsafe &*(raw as *const LowPoolCtx);
    prt::preempt_mask_enter();
    let dow2 = unsafe &mut *dctx_worker(t.dslots, t.p, wid);
    let p = unsafe &mut *t.p;
    let i = j as usize;
    let dv = unsafe t.defs[i];
    let m = (dv >> 32) as ModuleId;
    let n = (dv & 0xFFFFFFFFu64) as NodeId;
    let mut lw = irl::Lowerer::new(p, m, n);
    let ok = cemit_take_body(unsafe &mut *t.g, p, m, n, false, &mut lw, &mut dow2.pr);
    if ok {
        if !relowered(&lw.body) {
            dow2.apply_drops(&mut lw);
        }
        let mut cf = cfl::CFlow::new_empty();
        if !p.native {
            cf.build_into(&lw.body);
        }
        let rp = unsafe &mut *(t.res + i);
        *rp = lw;
        let cp = unsafe &mut *(t.cfr + i);
        *cp = cf;
    }
    unsafe t.oks[i] = ok;
    prt::preempt_mask_exit();
}

pub(module) fn cemit_low_launch(
    p: &mut loader::Package,
    g: &mut ig::InstGraph,
    dslots: *mut Vector<Option<DropCtx>>,
    defs: &Vector<u64>,
    res: &mut Vector<irl::Lowerer>,
    cfr: &mut Vector<cfl::CFlow>,
    oks: &mut Vector<bool>,
    jobs: u32,
) {
    let nd = defs.len();
    if nd == 0 {
        return;
    }
    let mut ctx = LowPoolCtx {
        p: p,
        g: g,
        defs: defs.as_ptr(),
        res: res.index_mut(0),
        cfr: cfr.index_mut(0),
        oks: oks.index_mut(0),
        dslots: dslots,
    };
    let mut gl = sch::Jobs::independent(nd);
    sch::run_jobs_workers(&mut gl, jobs, cemit_low_job_w, &mut ctx, null);
}

pub(module) fn cemit_drain_launch(
    p: &mut loader::Package,
    g: &mut ig::InstGraph,
    dslots: *mut Vector<Option<DropCtx>>,
    cem: &mut cbe::CEmit,
    lws: &Vector<irl::Lowerer>,
    cfs: &Vector<cfl::CFlow>,
    lw_cache: &Map<u64, u64>,
    cl_cache: &Map<u64, u64>,
    clws: &Vector<irl::Lowerer>,
    dsh: &mut Vector<SeedShard>,
    sbounds: &Vector<u64>,
    widx: &Vector<u64>,
    wli: &Vector<u64>,
    verbose: bool,
) {
    let nsl = dsh.len();
    if nsl == 0 {
        return;
    }
    let mut ctx = DrainPoolCtx {
        p: p,
        g: g,
        dsh: dsh.index_mut(0),
        sbounds: sbounds.as_ptr(),
        dslots: dslots,
        dem: &cem.demand,
        lws: lws,
        cfs: cfs,
        lwc: lw_cache,
        clc: cl_cache,
        clw: clws,
        widx: widx.as_ptr(),
        wli: wli.as_ptr(),
        verbose: verbose,
    };
    let mut gd = sch::Jobs::independent(nsl);
    sch::run_jobs_workers(&mut gd, p.jobs, cemit_drain_job_w, &mut ctx, null);
}

pub(module) fn cemit_seed_merge_um(cem: &mut cbe::CEmit, o: &mut SeedShard) {
    cem.mg.sh_merge_inst(&o.cem.mg);
    cemit_take_refused(cem, o);
}

fn cemit_take_refused(cem: &mut cbe::CEmit, o: &mut SeedShard) {
    cem.lir_absorb(&mut o.cem);
    for i in 0..o.cem.refused.len() {
        cem.refused.push(o.cem.refused[i]);
    }
    o.cem.refused.clear();
}

pub(module) fn cemit_seed_merge(cem: &mut cbe::CEmit, o: &mut SeedShard, m: u64) {
    cemit_take_refused(cem, o);
    let a = cap_zero();
    let b = o.cap_of();
    cemit_seed_merge_range(cem, o, &a, &b);
    cem.mg.sh_merge_um(&mut o.cem.mg, m);
    cem.mg.sh_merge_inst(&o.cem.mg);
}

pub(module) fn cemit_seed_master(
    p: &mut loader::Package,
    cem: &mut cbe::CEmit,
    g: &mut ig::InstGraph,
    dow: &mut DropCtx,
    cl_cache: &mut Map<u64, u64>,
    clws: &mut Vector<irl::Lowerer>,
    m: usize,
    testing: bool,
    verbose: bool,
    tuc: &mut tuc::Tuc,
    acc: &mut SeedAcc,
) {
    cem.mg.mark_ctx = m as i64;
    let mut rec = tuc.on;
    if tuc.on && tuc.hit[m] {
        let rr = cemit_tuc_replay(p, cem, m, &*tuc, acc);
        if rr == 0 {
            tuc.sec_keep(m);
            return;
        }
        if rr == 2 {
            eprint("tu-cache: dirty replay reject for `{}`; emitting live\n", p.modules[m].path.as_str());
            tuc.sec_void(m);
        }
        rec = rr == 1;
    }
    let mk = RecMark {
        seg: cem.mg.rec.len(),
        aux: cem.sh_aux_k.len(),
        efwd: cem.env_fwd.len(),
        eh: cem.env_hashes.len(),
        hedge: cem.hdr_k.len(),
        tn: cem.mg.tn_key.len(),
        mn: cem.mg.mlog.len(),
    };
    cem.mg.rec_on = rec;
    let ts0 = if p.icost_on {
        std::parallel::platform::now_ns()
    } else {
        0u64
    };
    dow.deps_on(rec);
    cemit_seed_module(p, cem, g, dow, cl_cache, clws, m, testing, verbose, acc);
    let mut deps = dow.deps_off();
    if p.icost_on {
        gitems::mod_cost(p, m, 0, std::parallel::platform::now_ns() - ts0);
    }
    if rec {
        cem.mg.rec_on = false;
        rec_close(p, cem, &mk, m, acc.ch.bufs.at(m).as_str(), &mut deps, tuc);
        cem.mg.rec.truncate(mk.seg);
        cem.mg.mlog.truncate(mk.mn);
    }
}

// Cursor snapshot over `CEmit`'s shared declaration/header vectors used to record one `.tu_cache` unit.
pub(module) struct RecMark {
    pub(package) seg: usize,
    pub(package) aux: usize,
    pub(package) efwd: usize,
    pub(package) eh: usize,
    pub(package) hedge: usize,
    pub(package) tn: usize,
    pub(package) mn: usize,
}

pub(module) fn rec_close(
    p: &loader::Package,
    cem: &mut cbe::CEmit,
    mk: &RecMark,
    m: usize,
    text: str,
    deps: &mut Vector<u64>,
    tuc: &mut tuc::Tuc,
) {
    rec_aux(cem, mk.aux, mk.hedge);
    if cem.env_fwd.len() > mk.efwd {
        let mut ev9 = mbe::RecEv::blank(mbe::RK_EFWD);
        ev9.s1.push_str(cem.env_fwd.as_str().slice(mk.efwd, cem.env_fwd.len()));
        cem.mg.rec.push(ev9);
    }
    for k9 in mk.eh..cem.env_hashes.len() {
        let mut ev9 = mbe::RecEv::blank(mbe::RK_EDEF);
        ev9.h = *cem.env_hashes.at(k9);
        cem.mg.rec.push(ev9);
    }
    rec_edges(cem, m, p.modules.len(), mk.tn);
    deps.sort();
    deps.dedup();
    tuc.sec_rec(p, m, &cem.mg.rec, mk.seg, text, deps, &cem.mg.mlog, mk.mn);
}

fn rec_aux(cem: &mut cbe::CEmit, a0: usize, h0: usize) {
    let mut pe = cap_pe(&cem.sh_aux_e, a0 as u32);
    for i in a0..cem.sh_aux_k.len() {
        let e = cem.sh_aux_e[i];
        let mut ev9 = mbe::RecEv::blank(mbe::RK_AUX);
        ev9.a = cem.aux_own[i];
        ev9.h = cem.sh_aux_k[i];
        ev9.s1.push_str(cem.aux.as_str().slice(pe as usize, e as usize));
        cem.mg.rec.push(ev9);
        pe = e;
    }
    for i in h0..cem.hdr_k.len() {
        let mut ev9 = mbe::RecEv::blank(mbe::RK_HEDGE);
        ev9.a = cem.hdr_k[i];
        ev9.h = cem.hdr_h[i];
        cem.mg.rec.push(ev9);
    }
}

fn rec_edges(cem: &mut cbe::CEmit, m: usize, nmods: usize, tn0: usize) {
    let mut ev9 = mbe::RecEv::blank(mbe::RK_EDGE);
    for k in 0..cem.mg.um_w() {
        let ty = cem.mg.um_word(m as u64, k, true);
        let sy = cem.mg.um_word(m as u64, k, false);
        let mut b = ty | sy;
        while b != 0 {
            let d = b.trailing_zeros();
            b &= b - 1;
            if k * 64 + d >= nmods {
                break;
            }
            let dst = (k * 64 + d) as u32;
            if (ty >> d as u64 & 1) != 0 {
                ev9.xs.push(dst | 0x8000);
            }
            if (sy >> d as u64 & 1) != 0 {
                ev9.xs.push(dst);
            }
        }
    }
    cem.mg.rec.push(ev9);
    let mut ks = Vector::<u64>::new();
    for i in tn0..cem.mg.tn_key.len() {
        if cem.mg.tn_row[i] as usize == m {
            ks.push(cem.mg.tn_key[i]);
        }
    }
    if ks.len() != 0 {
        ks.sort();
        let mut ev8 = mbe::RecEv::blank(mbe::RK_TNEED);
        for k in 0..ks.len() {
            if k == 0 || ks[k] != ks[k - 1] {
                ev8.xs.push((ks[k] & 0xFFFFFFFF) as u32);
                ev8.xs.push((ks[k] >> 32) as u32);
            }
        }
        cem.mg.rec.push(ev8);
    }
}

pub(module) fn cemit_drain_glue(cem: &mut cbe::CEmit, gi: &mut usize, acc: &mut SeedAcc, verbose: bool) {
    while *gi < cem.glue.len() {
        let go = glue_owner(cem, *gi);
        cem.mg.mark_ctx = mbe::CTX_INST | go as i64;
        cem.out.clear();
        if cem.emit_glue(*gi) {
            acc.glue_ok += 1;
            acc.chunk(65534, go, &cem.out, false, &mut cem.mg.rec);
            cem.lir_claim(go, "a destructor", false);
        } else {
            if verbose {
                eprint("glue-emit-fail: `{}` {}\n", cem.glue.at(*gi).sym.as_str(), cem.err);
            }
            acc.glue_skip += 1;
        }
        *gi += 1;
    }
}

fn glue_owner(cem: &mut cbe::CEmit, gi: usize) ModuleId {
    let em = cem.glue.at(gi).em;
    let od = cem.mg.owner_dep(em, cem.glue.at(gi).ty);
    if od >= 0 {
        return od as ModuleId;
    }
    return em;
}

const fn empty_stat_ref() cbe::StatRef {
    return cbe::StatRef { def: DefId { module: 0, node: NODE_NONE }, ty: TYPE_NONE };
}

const fn empty_ca_req() cbe::CustomAttrReq {
    return cbe::CustomAttrReq { def: DefId { module: 0, node: NODE_NONE }, attr_ty: TYPE_NONE, res_ty: TYPE_NONE };
}

fn merge_str_seg(
    seen: &mut Set<u64>,
    dst: &mut String,
    src: &String,
    ks: &Vector<u64>,
    es: &Vector<u32>,
    a: u32,
    b: u32,
) {
    let mut pe = cap_pe(es, a);
    for i in a as usize..b as usize {
        let k = ks[i];
        let e = es[i];
        if !seen.contains(&k) {
            seen.insert(k);
            dst.push_str(src.as_str().slice(pe as usize, e as usize));
        }
        pe = e;
    }
}

// Replay shard `o`'s emitted declarations, demands, type requests, and static references in the
// half-open cursor interval `[a, b)` into the master `cem`, deduplicating by hash keys.
pub(module) fn cemit_seed_merge_range(cem: &mut cbe::CEmit, o: &mut SeedShard, a: &CapMark, b: &CapMark) {
    let sc = &mut o.cem;
    for i in a.fndem as usize..b.fndem as usize {
        cem.mg.fn_take(*sc.mg.fn_dem.at(i));
    }
    let mut pe = cap_pe(&sc.sh_env_e, a.env);
    for i in a.env as usize..b.env as usize {
        let k = sc.sh_env_k[i];
        let e = sc.sh_env_e[i];
        if !cem.env_skip.contains_key(&k) {
            cem.env_skip.insert(k, 1);
            cem.env_hashes.push(k);
            cem.env_fwd.push_str(sc.env_fwd.as_str().slice(pe as usize, e as usize));
        }
        pe = e;
    }
    let mut pv = cap_pe(&sc.sh_stat_v, a.stat);
    for i in a.stat as usize..b.stat as usize {
        let k = sc.sh_stat_k[i];
        let v = sc.sh_stat_v[i];
        if !cem.stat_seen.contains(&k) {
            cem.stat_seen.insert(k);
            for j in pv..v {
                let sr = replace(sc.stat_items.index_mut(j as usize), empty_stat_ref());
                cem.stat_items.push(sr);
                cem.stat_decls.push_str(
                    sc.stat_decls.as_str().slice(cap_pe(&sc.stat_end, j) as usize, sc.stat_end[j as usize] as usize),
                );
                cem.stat_end.push(cem.stat_decls.len() as u32);
            }
        }
        pv = v;
    }
    pv = cap_pe(&sc.sh_glue_v, a.glue);
    for i in a.glue as usize..b.glue as usize {
        let k = sc.sh_glue_k[i];
        let v = sc.sh_glue_v[i];
        if !cem.glue_seen.contains(&k) {
            cem.glue_seen.insert(k);
            for j in pv..v {
                let sr = replace(sc.glue.index_mut(j as usize), empty_stat_ref());
                cem.glue.push(sr);
                let ge = replace(sc.glue_envs.index_mut(j as usize), cbe::GlueEnv { subs: Vector::<mbe::MSub>::new() });
                cem.glue_envs.push(ge);
            }
        }
        pv = v;
    }
    merge_str_seg(
        &mut cem.extern_seen,
        &mut cem.extern_protos,
        &sc.extern_protos,
        &sc.sh_ext_k,
        &sc.sh_ext_e,
        a.ext,
        b.ext,
    );
    pe = cap_pe(&sc.sh_dyd_e, a.dyd);
    let mut pe2 = cap_pe(&sc.sh_dyd_e2, a.dyd);
    for i in a.dyd as usize..b.dyd as usize {
        let k = sc.sh_dyd_k[i];
        let e = sc.sh_dyd_e[i];
        let e2 = sc.sh_dyd_e2[i];
        if !cem.dyn_def_seen.contains(&k) {
            cem.dyn_def_seen.insert(k);
            cem.dyn_defs.push_str(sc.dyn_defs.as_str().slice(pe as usize, e as usize));
            cem.dyn_pairs.push_str(sc.dyn_pairs.as_str().slice(pe2 as usize, e2 as usize));
            cem.sh_dyd_k.push(k);
            cem.sh_dyd_e.push(cem.dyn_defs.len() as u32);
            cem.sh_dyd_e2.push(cem.dyn_pairs.len() as u32);
        }
        pe = e;
        pe2 = e2;
    }
    pe = cap_pe(&sc.sh_dyt_e, a.dyt);
    pe2 = cap_pe(&sc.sh_dyt_e2, a.dyt);
    for i in a.dyt as usize..b.dyt as usize {
        let k = sc.sh_dyt_k[i];
        let e = sc.sh_dyt_e[i];
        let e2 = sc.sh_dyt_e2[i];
        if !cem.dyn_tab_seen.contains(&k) {
            cem.dyn_tab_seen.insert(k);
            cem.dyn_tabs.push_str(sc.dyn_tabs.as_str().slice(pe as usize, e as usize));
            cem.dyn_decls.push_str(sc.dyn_decls.as_str().slice(pe2 as usize, e2 as usize));
            cem.sh_dyt_k.push(k);
            cem.sh_dyt_e.push(cem.dyn_tabs.len() as u32);
            cem.sh_dyt_e2.push(cem.dyn_decls.len() as u32);
            cem.dyt_own.push(sc.dyt_own[i]);
            cem.dyt_sym.push(sc.dyt_sym.at(i).clone());
        }
        pe = e;
        pe2 = e2;
    }
    pe = cap_pe(&sc.sh_blk_e, a.blk);
    pe2 = cap_pe(&sc.sh_blk_e2, a.blk);
    for i in a.blk as usize..b.blk as usize {
        let k = sc.sh_blk_k[i];
        let e = sc.sh_blk_e[i];
        let e2 = sc.sh_blk_e2[i];
        if !cem.blk_seen.contains(&k) {
            cem.blk_seen.insert(k);
            cem.blk_defs.push_str(sc.blk_defs.as_str().slice(pe as usize, e as usize));
            cem.blk_protos.push_str(sc.blk_protos.as_str().slice(pe2 as usize, e2 as usize));
            cem.sh_blk_k.push(k);
            cem.sh_blk_e.push(cem.blk_defs.len() as u32);
            cem.sh_blk_e2.push(cem.blk_protos.len() as u32);
        }
        pe = e;
        pe2 = e2;
    }
    pe = cap_pe(&sc.sh_sent_e, a.sent);
    pe2 = cap_pe(&sc.sh_sent_e2, a.sent);
    for i in a.sent as usize..b.sent as usize {
        let k = sc.sh_sent_k[i];
        let e = sc.sh_sent_e[i];
        let e2 = sc.sh_sent_e2[i];
        if !cem.sent_seen.contains(&k) {
            cem.sent_seen.insert(k);
            cem.sent_decls.push_str(sc.sent_decls.as_str().slice(pe as usize, e as usize));
            cem.sent_defs.push_str(sc.sent_defs.as_str().slice(pe2 as usize, e2 as usize));
        }
        pe = e;
        pe2 = e2;
    }
    pv = cap_pe(&sc.sh_ti_v, a.ti);
    for i in a.ti as usize..b.ti as usize {
        let k = sc.sh_ti_k[i];
        let v = sc.sh_ti_v[i];
        if !cem.ti_seen.contains(&k) {
            cem.ti_seen.insert(k);
            for j in pv..v {
                let sr = replace(sc.ti_reqs.index_mut(j as usize), empty_stat_ref());
                cem.ti_reqs.push(sr);
            }
        }
        pv = v;
    }
    pv = cap_pe(&sc.sh_ca_v, a.ca);
    for i in a.ca as usize..b.ca as usize {
        let k = sc.sh_ca_k[i];
        let v = sc.sh_ca_v[i];
        if !cem.ca_seen.contains(&k) {
            cem.ca_seen.insert(k);
            for j in pv..v {
                let cr = replace(sc.ca_reqs.index_mut(j as usize), empty_ca_req());
                cem.ca_reqs.push(cr);
            }
        }
        pv = v;
    }
    pe = cap_pe(&sc.sh_aux_e, a.aux);
    for i in a.aux as usize..b.aux as usize {
        let e = sc.sh_aux_e[i];
        cem.aux_replay(sc.sh_aux_k[i], sc.aux_own[i], sc.aux.as_str().slice(pe as usize, e as usize));
        pe = e;
    }
    for i in a.hedge as usize..b.hedge as usize {
        cem.hdr_k.push(sc.hdr_k[i]);
        cem.hdr_h.push(sc.hdr_h[i]);
    }
    for i in a.dem as usize..b.dem as usize {
        let dk = sc.demand.at(i).dk;
        if dk != 0 {
            if cem.demand_seen.contains(&dk) {
                continue;
            }
            cem.demand_seen.insert(dk);
        }
        let d = replace(sc.demand.index_mut(i), cbe::Demand { def: DefId { module: 0, node: NODE_NONE } });
        cem.demand.push(d);
    }
    cem.mg.sh_merge_range(&mut sc.mg, a.agg as usize, b.agg as usize, a.dynr as usize, b.dynr as usize);
    for i in a.wrap as usize..b.wrap as usize {
        let rq = replace(sc.mg.wrap_reqs.index_mut(i), mbe::WrapReq { h: 0, elem: String::new(), body: String::new() });
        cem.mg.wrap_take(rq);
    }
    for i in a.pack as usize..b.pack as usize {
        let rq = replace(sc.mg.pack_reqs.index_mut(i), mbe::WrapReq { h: 0, elem: String::new(), body: String::new() });
        cem.mg.pack_take(rq);
    }
}

fn dctx_worker(slots: *mut Vector<Option<DropCtx>>, p: *const loader::Package, wid: usize) *mut DropCtx {
    let slot = unsafe (*slots).index_mut(wid);
    if slot.is_none() {
        *slot = Some(DropCtx::new(p));
    }
    return switch slot {
        Some(d) => d,
        None => null,
    };
}

// Reusable per-worker workspace for Core IR lowering, move/drop elaboration, inlining, BCE, heap-to-stack
// promotion, and layout queries; reset between functions to amortize heap allocations.
pub(module) struct DropCtx {
    pub(package) ow: bfx::Owner,
    pub(package) forest: bmp::MoveForest,
    pub(package) facts: bfx::BodyFacts,
    pub(package) cfg: bdf::Cfg,
    pub(package) mv: bdf::MoveFlow,
    pub(package) el: ird::ElabCtx,
    pub(package) inl: inl::InlineCtx,
    pub(package) lir_inlines: bool,
    pub(package) bce: bce::Bce,
    pub(package) h2s: ir_h2s::H2s,
    pub(package) core_ir: bool,
    pub(package) bce_stats: bool,
    pub(package) validate: bool,
    pub(package) proved: bool,
    pub(package) pr: prb::Probe,
    pub(package) lc: lw::LCaches,
    pub(package) esc: Vector<u64>,
    pub(package) lay: lay::Svc,
    pub(package) cl_cache: Map<u64, u64>,
    pub(package) clws: Vector<irl::Lowerer>,
    pub(package) deps: Vector<u64>,
}

extend DropCtx {
    pub(module) fn new(p: *const loader::Package) DropCtx {
        let pk = unsafe &*p;
        let mut bce = bce::Bce::new();
        bce.rep = pk.opt_rep;
        return DropCtx {
            ow: bfx::Owner::new(p),
            forest: bmp::MoveForest::empty(),
            facts: bfx::BodyFacts::empty(),
            cfg: bdf::Cfg::empty(),
            mv: bdf::MoveFlow::empty(),
            el: ird::ElabCtx::empty(),
            inl: inl::InlineCtx::new(pk.inl_store as *const inl::InlineStore),
            lir_inlines: pk.native && pk.lir_opt,
            bce: bce,
            h2s: ir_h2s::H2s::new(p),
            core_ir: stdlib::getenv("SC_CORE_IR") != null,
            bce_stats: stdlib::getenv("SC_BCE_STATS") != null,
            validate: stdlib::getenv("SC_BC_VALIDATE") != null,
            proved: (pk.cg & bman::CG_NO_PROVE) == 0,
            pr: prb::Probe::new(stdlib::getenv("SC_CEMIT_STATS") != null, stdlib::getenv("SC_BUILD_MEM") != null),
            lay: lay::Svc::new(p),
            lc: lw::LCaches::new(),
            esc: Vector::<u64>::new(),
            deps: Vector::<u64>::new(),
        };
    }

    fn deps_on(self: &mut Self, on: bool) {
        self.deps.truncate(0);
        self.inl.deps.truncate(0);
        self.inl.deps_on = on;
    }

    fn deps_off(self: &mut Self) Vector<u64> {
        self.inl.deps_on = false;
        self.deps.extend_copy(&self.inl.deps);
        self.inl.deps.truncate(0);
        return replace(&mut self.deps, Vector::<u64>::new());
    }

    pub(module) fn apply_drops(self: &mut Self, lw: &mut irl::Lowerer) u32 {
        return self.apply_drops_of(lw, true);
    }

    pub(module) fn apply_drops_of(self: &mut Self, lw: &mut irl::Lowerer, allow_inline: bool) u32 {
        let dm = self.pr.start();
        let i0 = self.pr.ns[prb::P_INLINE];
        let ia0 = self.pr.an[prb::P_INLINE];
        let ib0 = self.pr.ab[prb::P_INLINE];
        let n = self.apply_drops_i(lw, allow_inline);
        self.pr.stop_less(prb::P_DROPS, dm, prb::P_INLINE, i0, ia0, ib0);
        return n;
    }

    fn apply_drops_i(self: &mut Self, lw: &mut irl::Lowerer, allow_inline: bool) u32 {
        // Elaborate drops before inlining so spliced callees never require re-analysis; BCE runs
        // afterward on the final elaborated body.
        if !lw.body.elaborated {
            lw.body.elaborated = true;
            if ird::may_schedule(&mut self.ow, &lw.body) {
                self.forest.build_into(&lw.body);
                self.ow.generate_into(&lw.body, &self.forest, &mut self.facts, false);
                self.cfg.build_into(&lw.body);
                self.mv.build_into(&lw.body, &self.forest, &self.facts, &self.cfg);
                ird::elaborate_into(&mut self.ow, &lw.body, &self.forest, &self.facts, &self.mv, &mut self.el);
                ird::insert_drops(&mut lw.body, &mut self.el, &self.forest);
            }
            let mut misses = Vector::<irt::TailMiss>::new();
            let _ = irt::convert(&mut lw.body, &mut self.ow, &mut misses);
            if self.validate {
                bfi::bc_validate_elaborated(&mut self.ow, &lw.body);
            }
        }
        if lw.body.contracts.len() != 0 {
            let pk = lw.p();
            let checks = pk.contract_checks_run(lw.body.module);
            if checks && self.proved {
                let mut conv = irc::CoreBody::compact_from(&lw.body);
                for i in 0..conv.contracts.len() {
                    if conv.contracts[i].kind == CT_ENSURES {
                        ir_ct::skip_site(&mut conv, i);
                    }
                }
                let mut cm = Vector::<irt::TailMiss>::new();
                if irt::convert(&mut conv, &mut self.ow, &mut cm) != 0 {
                    ir_ct::skip_tail_ensures(&mut lw.body, &conv);
                }
            }
            let ra = req_ast(pk, &lw.body);
            if ra != null && lw.body.contracts.len() != 0 {
                note_kept_owns_disjoint(pk, &mut lw.body);
                note_kept_wide_ranges(pk, &mut lw.body);
            }
            ir_ct::skip_contracts(&mut lw.body, checks, pk.pat_checks_run(), ra, lay::target_for(pk.arch).ptr == 4);
            let mut misses = Vector::<irt::TailMiss>::new();
            let _ = irt::convert(&mut lw.body, &mut self.ow, &mut misses);
        }
        let mut ist = inl::InlineStats::new();
        if allow_inline && !self.inl.off && !self.lir_inlines {
            let im = self.pr.start();
            inl::run(lw, &mut self.inl, &mut ist);
            if self.inl.stats_on && ist.considered != 0 {
                let mut iline = String::new();
                inl::stats_line(&ist, &mut iline);
                eprint("{} owner {}:{}\n", iline.as_str(), lw.body.module, lw.body.owner.node);
            }
            if ist.inlined != 0 && self.core_ir {
                let tp9 = lw.p().module_ast_const(lw.body.module).type_bound();
                let iv9 = irv::verify(&lw.body, tp9, lw.pkg);
                if iv9.len() != 0 {
                    eprintln("SC_CORE_IR: inline verify: {}", iv9);
                }
            }
            self.pr.stop(prb::P_INLINE, im);
        } else if allow_inline && !self.inl.off && self.lir_inlines {
            let mut has_np = false;
            for bi in 0..lw.body.blocks_len() {
                if lw.body.block(bi as u32).term.proved == irc::CP_NO_PANIC {
                    has_np = true;
                    break;
                }
            }
            if has_np {
                let im = self.pr.start();
                self.inl.only_nopanic = true;
                inl::run(lw, &mut self.inl, &mut ist);
                self.inl.only_nopanic = false;
                self.pr.stop(prb::P_INLINE, im);
            }
        }
        let mut bst = bce::BceStats::new();
        let mut doms_ready = false;
        let _ = bce::run_track(&mut lw.body, lw.p(), &mut self.bce, &mut bst, false, &mut doms_ready);
        if self.core_ir {
            let be = bce::run_track(&mut lw.body, lw.p(), &mut self.bce, &mut bst, true, &mut doms_ready);
            if be.len() != 0 {
                eprintln("SC_CORE_IR: {}", be);
            }
            let _ = unsafe atomic::add_u64(&mut CORE_IR_BODIES, 1, 0);
        }
        if self.bce_stats && (bst.total != 0 || bst.ranges_total != 0 || bst.folded != 0) {
            let mut line = String::new();
            bce::stats_line(&bst, &mut line);
            eprint("{} owner {}:{}\n", line.as_str(), lw.body.module, lw.body.owner.node);
            line.free();
        }
        if allow_inline && !self.inl.off {
            let h2s_n = ir_h2s::run_with_fx(lw, &mut self.ow, &mut self.h2s, &mut self.bce.fx, doms_ready);
            if h2s_n != 0 && self.core_ir {
                let tp10 = lw.p().module_ast_const(lw.body.module).type_bound();
                let iv10 = irv::verify(&lw.body, tp10, lw.pkg);
                if iv10.len() != 0 {
                    eprintln("SC_CORE_IR: h2s verify: {}", iv10);
                }
            }
        }
        if self.inl.deps_on {
            self.deps.extend_copy(&self.inl.deps);
            self.inl.deps.truncate(0);
            for i in 0..lw.body.blocks_len() {
                let t = &lw.body.block(i as u32).term;
                if t.kind == irc::TM_CALL && t.callee.node != NODE_NONE {
                    self.deps.push(t.callee.module as u64 << 32 | t.callee.node as u64);
                }
            }
        }
        return ist.inlined;
    }
}

fn cemit_free_glue_fields(
    p: &loader::Package,
    cem: &mut cbe::CEmit,
    m: ModuleId,
    fnid: NodeId,
    tgt: DefId,
    out_f: &mut Vector<String>,
    out_t: &mut Vector<TypeId>,
    out_n: &mut Vector<NodeId>,
) bool {
    if tgt.node == NODE_NONE || tgt.module != m {
        return false;
    }
    let a = p.module_ast_const(m);
    let f = a.ext(fnid).function;
    if f.body == NODE_NONE || f.params.len == 0 {
        return false;
    }
    let src = p.modules[m as usize].source.as_str();
    let nsp = a.at_const(f.name).as_data.name.text;
    if src.slice(nsp.start as usize, nsp.end as usize) != "free" {
        return false;
    }
    let tn = a.at_const(tgt.node);
    if tn.kind != NodeKind::NODE_STRUCT || a.ext_agg(tgt.node).is_union || a.ext(tgt.node).aggregate.generics.len != 0 {
        return false;
    }
    let is_tuple = a.ext_agg(tgt.node).is_tuple;
    let ms = a.ext(tgt.node).aggregate.members;
    for i in 0..ms.len {
        let fid = a.list(ms)[i as usize];
        let fnode = a.at_const(fid);
        if !is_tuple && fnode.kind != NodeKind::NODE_FIELD {
            continue;
        }
        let ftn = if is_tuple {
            fid
        } else {
            fnode.as_data.field.ty
        };
        let ft = a.type_of(ftn);
        if ft == TYPE_NONE {
            continue;
        }
        let fk = a.type_at(ft).kind;
        if fk == TypeKind::TYPE_POINTER || fk == TypeKind::TYPE_REFERENCE {
            continue;
        }
        if !cem.is_destructible(m, ft) {
            continue;
        }
        if !a.free_touches(fnid, fid) {
            let mut fname = String::new();
            if is_tuple {
                fname.push_str("_");
                fname.push_u64(i);
            } else {
                cem.mg.ident(m, a.at_const(fnode.as_data.field.name).as_data.name.text, &mut fname);
            }
            out_f.push(fname);
            out_t.push(ft);
            out_n.push(fid);
        }
    }
    return out_f.len() != 0;
}
