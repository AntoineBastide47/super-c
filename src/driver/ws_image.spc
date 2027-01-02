// Checked workspace snapshot (`.ws_image`, `.ws_objs`, `.ws_dirty`) for surgical incremental builds.
// Captures declaration-only checked `Package` state (after body AST release) alongside vetted
// `InlineStore`, `CaptureStore`, and emission reachability metadata so body-only edits to a small
// number of user modules re-check and re-emit only the affected modules while preserving
// byte-identical native output relative to a cold build.
import ast::ast as *;
import ast::parser as par;
import driver::prelude_image as pimg;
import driver::util as *;
import ir::capture as cap;
import ir::core as irc;
import ir::inline as inl;
import ir::interp as iri;
import ir::lower as irl;
import lexer::lexer as lex;
import lexer::token as tok;
import lexer::token_type as tt;
import lir::chash as ch;
import lir::ir as lir_ir;
import module::loader as loader;
import std::compress::lz4::block as lz4;
import std::platform::clock;
import std::platform::fs;
import stdlib;
import string as cstring;
import utils::par as par_rt;
import utils::persist as *;

fn ws_miss(tag: str) {
    if stdlib::getenv("SC_WS_TRACE") != null {
        eprint("ws_image miss: {}\n", tag);
    }
}

const WS_MAGIC: u64 = 0x53435753494D4731u64;
const WS_VER: u64 = 6u64;
const WS_LZ4: u64 = 1u64;
const WS_CHUNKED: u64 = 2u64;
const WS_OBJS_MAGIC: u64 = 0x534357534F424A31u64;
const SAME_SECOND: i64 = 2000000000;
const MAX_FAST_CHANGED: usize = 8;

pub(package) const WS_IMAGE_FILE: str<'static> = ".ws_image";
pub(package) const WS_OBJS_FILE: str<'static> = ".ws_objs";
pub(package) const WS_DIRTY_FILE: str<'static> = ".ws_dirty";

pub(package) const EXT_DEMAND: u64 = 0x1111111111111111u64;
pub(package) const EXT_FNDEM: u64 = 0x2222222222222222u64;
pub(package) const EXT_STAT: u64 = 0x3333333333333333u64;
pub(package) const EXT_GLUE: u64 = 0x4444444444444444u64;
pub(package) const EXT_DYN: u64 = 0x5555555555555555u64;
pub(package) const EXT_TI: u64 = 0x6666666666666666u64;
pub(package) const EXT_CA: u64 = 0x7777777777777777u64;
pub(package) const EXT_ZST: u64 = 0x8888888888888888u64;

pub(package) const fn ext_key(tag: u64, val: u64) u64 {
    return skey_mix(tag, val);
}

const fn mix_str(h: u64, s: str) u64 {
    return skey_mix(fnv_cont(h, s), s.len() as u64);
}

/// Fingerprint every compiler, target, profile, and manifest setting affecting `.ws_image` validity.
pub(package) fn ws_key(p: &loader::Package, std_dir: str, root_file: str, target: i32, lint: bool) u64 {
    let mut h = skey_mix(FNV_BASIS, WS_VER);
    h = skey_mix(h, compiler_id());
    h = skey_mix(h, prelude_id());
    h = skey_mix(h, prover_id());
    h = skey_mix(h, codegen_id());
    h = mix_str(h, std_dir);
    h = mix_str(h, &p.std_root);
    h = mix_str(h, &p.root_dir);
    h = mix_str(h, &p.alt_root);
    h = mix_str(h, root_file);
    h = skey_mix(h, target as u64);
    h = skey_mix(h, p.arch as u64);
    h = skey_mix(h, p.features.w[0]);
    h = skey_mix(h, p.features.w[1]);
    h = skey_mix(h, p.simd_width);
    h = mix_str(h, &p.simd_dispatch);
    h = skey_mix(h, p.build_cfg);
    h = skey_mix(h, p.opt as u64);
    h = skey_mix(h, p.debug_info as u64);
    h = skey_mix(h, p.cg);
    h = skey_mix(h, p.pic as u64);
    h = skey_mix(h, p.test_build as u64);
    h = skey_mix(h, p.bootstrap as u64);
    h = skey_mix(h, lint as u64);
    h = skey_mix(h, p.std_internals as u64);
    h = skey_mix(h, p.prove_steps);
    h = skey_mix(h, p.lib_build as u64);
    h = skey_mix(h, p.lib_exports_c as u64);
    h = skey_mix(h, p.ce_steps);
    h = skey_mix(h, p.ce_mem);
    h = mix_str(h, p.profile_name());
    h = skey_mix(h, p.profiles.len() as u64);
    for i in 0..p.profiles.len() {
        h = mix_str(h, p.profiles.at(i).as_str());
    }
    h = skey_mix(h, p.no_trusted_code.len() as u64);
    for i in 0..p.no_trusted_code.len() {
        h = mix_str(h, p.no_trusted_code.at(i).as_str());
    }
    h = skey_mix(h, p.forbid_capabilities.len() as u64);
    for i in 0..p.forbid_capabilities.len() {
        h = mix_str(h, p.forbid_capabilities.at(i).as_str());
    }
    h = skey_mix(h, p.shard_rules.len() as u64);
    for i in 0..p.shard_rules.len() {
        let sr = p.shard_rules.at(i);
        h = mix_str(h, &sr.module);
        h = skey_mix(h, sr.tus as u64 | sr.insts as u64 << 32);
    }
    return skey_mix(h, (unsafe TS_COLLIDE) as u64);
}

@derive(Persist)
pub(package) struct WsModHeader {
    pub(package) path: String,
    pub(package) file: String,
    pub(package) mtime: i64,
    pub(package) size: u64,
    pub(package) src_id: u64,
    pub(package) tok_id: u64,
    pub(package) loc_tok_id: u64,
    pub(package) prelude: bool,
    pub(package) is_std: bool,
    pub(package) implicit_index: bool,
    pub(package) backend: bool,
    pub(package) outside_tok_id: u64,
    pub(package) import_hash: u64,
    pub(package) shape_hash: u64,
    pub(package) shape_nodes: u32,
    pub(package) shape_children: u32,
    pub(package) gen_line_hash: u64,
    pub(package) has_insts: bool,
    pub(package) co_scan_hash: u64,
    pub(package) co_mark_idx: Vector<u32>,
    pub(package) cancel_mark_idx: Vector<u32>,
    pub(package) co_fnv_idx: Vector<u32>,
    pub(package) fn_nodes: Vector<NodeId>,
    pub(package) fn_body_toks: Vector<u64>,
    pub(package) pub_inl_nodes: Vector<NodeId>,
    pub(package) pub_inl_lines: Vector<u32>,
    pub(package) unique_ext: Vector<u64>,
    pub(package) unique_lint_refs: Vector<u64>,
}

@derive(Persist)
pub(package) struct WsHeader {
    pub(package) taken: i64,
    pub(package) nonce: u64,
    pub(package) hdr_files: Vector<String>,
    pub(package) hdr_ids: Vector<u64>,
    pub(package) hdr_mts: Vector<i64>,
    pub(package) dirs: Vector<String>,
    pub(package) dir_ids: Vector<u64>,
    pub(package) mods: Vector<WsModHeader>,
}

@derive(Persist)
pub(package) struct WsObjRec {
    pub(package) rel: String,
    pub(package) mod_id: u32,
    pub(package) own: bool,
    pub(package) piece: u32,
    pub(package) mtime: i64,
    pub(package) size: u64,
    pub(package) chash: u64,
}

extend WsObjRec as Clone {
    pub fn clone(self: &Self) WsObjRec {
        return WsObjRec {
            rel: self.rel.clone(),
            mod_id: self.mod_id,
            own: self.own,
            piece: self.piece,
            mtime: self.mtime,
            size: self.size,
            chash: self.chash,
        };
    }
}

/// Hash raw object bytes using the same 64-bit digest as `nat_bytes_hash`.
pub(package) fn file_nat_hash(path: str) u64 {
    let b = switch loader::read_file(path) {
        Some(s) => s,
        None => {
            return 0;
        },
    };
    let mut h = ch::Hash128 { a: 0x2545F4914F6CDD1Du64, b: b.len() as u64 };
    h.bytes(b.as_str().ptr(), b.len());
    let k = h.key();
    return (k >> 64) as u64 ^ k as u64;
}

/// Build a `WsObjRec` recording on-disk `(mtime, size, chash)` so external tampering is caught.
pub(package) fn make_obj_rec(root: str, rel: String, mod_id: u32, own: bool, piece: u32, known_chash: u64) WsObjRec {
    let op = loader::join2(root, &rel);
    let (mt, sz, ok) = file_stat_info(&op);
    let ch = if known_chash != 0 {
        known_chash
    } else if ok {
        file_nat_hash(&op)
    } else {
        0
    };
    return WsObjRec { rel: rel, mod_id: mod_id, own: own, piece: piece, mtime: mt, size: sz, chash: ch };
}

@derive(Persist)
pub(package) struct WsObjs {
    pub(package) key: u64,
    pub(package) nonce: u64,
    pub(package) taken: i64,
    pub(package) unit_files: u64,
    pub(package) objs: Vector<WsObjRec>,
}

@derive(Persist)
pub(package) struct WsExtra {
    pub(package) inls: inl::InlineStore,
    pub(package) caps: cap::CaptureStore,
    pub(package) pred: Set<u64>,
    pub(package) late_seeds: Set<u64>,
    pub(package) live: Vector<bool>,
    pub(package) ext_backed: Set<u64>,
    pub(package) env_defined: Vector<u64>,
    pub(package) ext_emitted: Set<u64>,
    pub(package) main_shut: u32,
    pub(package) have_main: bool,
    pub(package) main_mod: u64,
    pub(package) main_argv: bool,
    pub(package) prove_blob: String,
    pub(package) prove_xmod: Set<u64>,
    pub(package) prove_base_k: Vector<u64>,
    pub(package) prove_std_ch: Map<u64, u64>,
    pub(package) prove_read_h: Map<u64, u64>,
    pub(package) lir_defs: String,
}

extend WsExtra {
    pub(package) fn new() WsExtra {
        return WsExtra {
            inls: inl::InlineStore {},
            caps: cap::CaptureStore::new(),
            pred: Set::<u64>::new(),
            late_seeds: Set::<u64>::new(),
            live: Vector::<bool>::new(),
            ext_backed: Set::<u64>::new(),
            env_defined: Vector::<u64>::new(),
            ext_emitted: Set::<u64>::new(),
            main_shut: 0,
            have_main: false,
            main_mod: 0,
            main_argv: false,
            prove_blob: String::new(),
            prove_xmod: Set::<u64>::new(),
            prove_base_k: Vector::<u64>::new(),
            prove_std_ch: Map::<u64, u64>::new(),
            prove_read_h: Map::<u64, u64>::new(),
            lir_defs: String::new(),
        };
    }
}

/// Serialize LIR symbol-definition facts (including `SK_DATA` alignment and `pkg_internal` flags)
/// for every symbol defined in `pk` or in replayed TU records `held_imgs`, so fast-path emission
/// observes identical `Package::defines`, `Package::data_align`, `tick_syms`, and `cold_abi`.
pub(package) fn pack_lir_defs(
    pk: &lir_ir::Package,
    asm_has: &Vector<bool>,
    whole_exec: bool,
    held_imgs: &Vector<(u32, str)>,
) String {
    let mut w = Writer::new();
    let mut recs: u64 = 0;
    for s in 0..pk.syms.len() {
        if pk.syms[s].def != lir_ir::NONE {
            recs += 1;
        }
    }
    w.u64(recs);
    for s in 0..pk.syms.len() {
        let y = pk.syms[s];
        if y.def == lir_ir::NONE {
            continue;
        }
        let nm = pk.spell(y.name);
        let mut pi = y.pkg_internal;
        if whole_exec && !pi && !y.used && y.sect == lir_ir::NONE && !y.ext {
            let sealed = y.unit < asm_has.len() as u32 && asm_has[y.unit as usize];
            if !sealed {
                if y.kind == lir_ir::SK_DATA {
                    if y.synth && !y.own {
                        pi = true;
                    }
                } else if y.kind == lir_ir::SK_FUNC && nm != "main" && nm != "_start" && !nm.starts_with("__sc_test_") {
                    pi = true;
                }
            }
        }
        let fl: u8 = y.used as u8 | y.ext as u8 << 1 | (y.sect != lir_ir::NONE) as u8 << 2 | pi as u8 << 3 | y.cold as u8 << 4 | y.no_retain as u8 << 5;
        let al: u8 = if y.kind == lir_ir::SK_DATA && y.def as usize < pk.data.len() {
            pk.data[y.def as usize].align_log2
        } else {
            0
        };
        let meta: u64 = y.kind as u64 | y.linkage as u64 << 8 | fl as u64 << 16 | al as u64 << 24 | y.unit as u64 << 32;
        w.u64(meta);
        w.u64(nm.len() as u64);
        w.bytes(nm.ptr(), nm.len());
        if y.sect != lir_ir::NONE {
            let ss = pk.spell(y.sect);
            w.u64(ss.len() as u64);
            w.bytes(ss.ptr(), ss.len());
        }
    }
    w.u64(held_imgs.len() as u64);
    for i in 0..held_imgs.len() {
        let (u, img) = *held_imgs.at(i);
        w.u64(u);
        w.u64(img.len() as u64);
        w.bytes(img.ptr(), img.len());
    }
    return replace(&mut w.buf, String::new());
}

const fn r32_le(s: str, at: &mut usize) u32 {
    if *at + 4 > s.len() {
        return lir_ir::NONE;
    }
    let p = *at;
    *at += 4;
    return s.byte_at(p) as u32 | s.byte_at(p + 1) as u32 << 8 | s.byte_at(p + 2) as u32 << 16 | s.byte_at(p + 3) as u32 << 24;
}

fn apply_one_lir_def(pk: &mut lir_ir::Package, kind: u8, linkage: u8, fl: u8, al: u8, unit: u32, name: str, sect: str) {
    let mut s = pk.find_symbol(name);
    if s == lir_ir::NONE {
        if name == "__sc_preempt_check" || name == "__sc_cancel_tick" {
            s = pk.add_symbol(name, kind, linkage);
        } else {
            return;
        }
    }
    if s == lir_ir::NONE || pk.syms[s as usize].def != lir_ir::NONE || pk.syms[s as usize].kind != kind {
        return;
    }
    if (fl & 4) != 0 && sect.len() != 0 {
        pk.set_section(s, sect);
    }
    let y = pk.syms.index_mut(s as usize);
    y.unit = if unit == lir_ir::NONE {
        0xFFFFFFFEu32
    } else {
        unit
    };
    y.linkage = linkage;
    y.used = y.used || (fl & 1) != 0;
    y.ext = y.ext || (fl & 2) != 0;
    y.pkg_internal = (fl & 8) != 0;
    y.cold = y.cold || (fl & 16) != 0;
    y.no_retain = (fl & 32) != 0;
    if kind == lir_ir::SK_DATA {
        pk.held.dalign.insert(s, al);
    }
}

/// Apply saved cross-TU LIR symbol facts to undefined references in `pk`.
pub(package) fn apply_lir_defs(pk: &mut lir_ir::Package, blob: str) {
    if blob.len() == 0 {
        return;
    }
    let mut r = Reader::new(blob.ptr(), blob.len());
    let n = r.u64() as usize;
    if !r.ok {
        return;
    }
    let mut nm = String::new();
    let mut sect = String::new();
    for _ in 0..n {
        let meta = r.u64();
        let kind = (meta & 0xFF) as u8;
        let linkage = (meta >> 8 & 0xFF) as u8;
        let fl = (meta >> 16 & 0xFF) as u8;
        let al = (meta >> 24 & 0xFF) as u8;
        let unit = (meta >> 32) as u32;
        nm.load(&mut r);
        sect.clear();
        if (fl & 4) != 0 {
            sect.load(&mut r);
        }
        if !r.ok {
            return;
        }
        apply_one_lir_def(pk, kind, linkage, fl, al, unit, &nm, &sect);
    }
    let nh = r.u64() as usize;
    if !r.ok {
        return;
    }
    let mut img = String::new();
    for _ in 0..nh {
        let unit = r.u64() as u32;
        img.load(&mut r);
        if !r.ok {
            return;
        }
        let s = img.as_str();
        let mut at: usize = 0;
        let cnt = r32_le(s, &mut at);
        if cnt == lir_ir::NONE {
            continue;
        }
        for _ in 0..cnt {
            if at + 4 > s.len() {
                break;
            }
            let kind = s.byte_at(at);
            let linkage = s.byte_at(at + 1);
            let fl = s.byte_at(at + 2) & 59;
            let al = s.byte_at(at + 3);
            at += 4;
            let nl = r32_le(s, &mut at);
            if nl == lir_ir::NONE || at + nl as usize > s.len() {
                break;
            }
            let name = s.slice(at, at + nl as usize);
            at += nl as usize;
            let sl = r32_le(s, &mut at);
            let mut has_s = false;
            let mut ssec = "";
            if sl != lir_ir::NONE {
                if at + sl as usize > s.len() {
                    break;
                }
                ssec = s.slice(at, at + sl as usize);
                at += sl as usize;
                has_s = true;
            }
            let fl2 = fl | has_s as u8 << 2;
            apply_one_lir_def(pk, kind, linkage, fl2, al, unit, name, ssec);
        }
    }
}

/// True when `d` is a contract, ghost, exhaustive-proof, refines, or invariant root that the
/// prover inspects directly (or whose callees `may_panic` / unfolding inspect transitively).
pub(package) fn is_prove_root(p: &loader::Package, d: DefId) bool {
    if d.node == NODE_NONE || Ast::in_body(d.node) || d.module as usize >= p.modules.len() || !p.modules.at(
        d.module as usize,
    ).has_ast {
        return false;
    }
    if p.ghost_fn(d) {
        return true;
    }
    let a = p.module_ast_const(d.module);
    if !a.valid(d.node) {
        return false;
    }
    let (cs, ce) = a.contracts_of(d.node);
    for ci in cs..ce {
        let ck = a.contracts.at(ci as usize).kind;
        if ck == ast::CT_REQUIRES || ck == ast::CT_ENSURES || ck == ast::CT_PANICS || ck == ast::CT_DECREASES {
            return true;
        }
    }
    if a.attr_of(d.node, AttrKind::ATTR_PROVE_EXHAUSTIVE) != null || a.attr_of(d.node, AttrKind::ATTR_REFINES) != null {
        return true;
    }
    let sp = a.at_const(d.node).span;
    let src = p.source_of(d.module as usize);
    return sp.end >= sp.start + 9 && sp.start as usize + 9 <= src.len() && src.slice(
        sp.start as usize,
        sp.start as usize + 9,
    ) == "invariant";
}

/// Pack contract, ghost, invariant, impure-const, and transitively-called `CoreBody`s plus `omi`
/// keys before `skip_kept_contracts` mutates them, so surgical fast-path proving sees exact callee
/// contracts and `may_panic` bodies.
pub(package) fn pack_prove_blob(p: &loader::Package, keep: &irl::Keep, omi: &Map<u64, bool>, impure: &Map<u64, bool>) String {
    let nk = keep.kept.len();
    let mut seen = Vector::<bool>::with_capacity(nk);
    seen.resize_default(nk);
    let mut idxs = Vector::<usize>::new();
    for k in 0..nk {
        let d = keep.kept.at(k).owner;
        if d.node == NODE_NONE || Ast::in_body(d.node) || d.module as usize >= p.modules.len() || !p.modules.at(
            d.module as usize,
        ).has_ast {
            continue;
        }
        let key = d.module as u64 << 32 | d.node as u64;
        if is_prove_root(p, d) || omi.contains_key(&key) || impure.contains_key(&key) {
            seen.set(k, true);
            idxs.push(k);
        }
    }
    // BFS over direct `TM_CALL` edges so `may_panic_body` / unfolding finds every transitive callee.
    let mut qi: usize = 0;
    let mut raw_buf = Vector::<u8>::new();
    let mut scratch_b = irc::CoreBody::new(DefId { module: 0, node: NODE_NONE }, 0);
    while qi < idxs.len() {
        let b = keep.body_or_unpack(idxs[qi], &mut raw_buf, &mut scratch_b);
        qi += 1;
        let nb = b.blocks_len();
        for bi in 0..nb {
            let tm = b.block(bi as u32).term;
            if tm.kind != irc::TM_CALL || tm.callee.node == NODE_NONE {
                continue;
            }
            let cd = tm.callee;
            let ck = skey_mix(0, cd.module as u64 << 32 | cd.node as u64);
            if let Some(ix) = keep.ix.get(&ck) {
                let ci = (*ix) as usize;
                if ci < nk && !seen[ci] {
                    seen.set(ci, true);
                    idxs.push(ci);
                }
            }
        }
    }
    let mut omi_keys = Vector::<u64>::with_capacity(omi.len());
    for (k, _) in omi.iter() {
        omi_keys.push(*k);
    }
    omi_keys.sort();
    let mut w = Writer::new();
    omi_keys.save(&mut w);
    w.u64(idxs.len() as u64);
    for i in 0..idxs.len() {
        keep.body_or_unpack(idxs[i], &mut raw_buf, &mut scratch_b).save(&mut w);
    }
    return replace(&mut w.buf, String::new());
}

/// Ensure every transitive non-extern direct callee of every `is_prove_root` function in
/// `keep.kept[0..emit_kept_len]` is present in `keep`, pulling missing non-contracted bodies from
/// `inls` when available. Returns `false` if any callee body is still missing (caller must bail
/// BEFORE invoking the prover so no spurious `may_panic` diagnostic is printed).
pub(package) fn fill_prove_callees(
    p: &loader::Package,
    is_emit: &Vector<bool>,
    emit_kept_len: usize,
    inls: &inl::InlineStore,
    keep: &mut irl::Keep,
) bool {
    let mut q = Vector::<usize>::new();
    let mut visited = Set::<usize>::new();
    for k in 0..emit_kept_len {
        if is_prove_root(p, keep.kept.at(k).owner) {
            visited.insert(k);
            q.push(k);
        }
    }
    let mut qi: usize = 0;
    let mut raw_buf = Vector::<u8>::new();
    let mut scratch_b = irc::CoreBody::new(DefId { module: 0, node: NODE_NONE }, 0);
    while qi < q.len() {
        let cur = q[qi];
        qi += 1;
        let cur_b = keep.body_or_unpack(cur, &mut raw_buf, &mut scratch_b);
        let nb = cur_b.blocks_len();
        let mut callees = Vector::<DefId>::new();
        for bi in 0..nb {
            let tm = cur_b.block(bi as u32).term;
            if tm.kind == irc::TM_CALL && tm.callee.node != NODE_NONE {
                callees.push(tm.callee);
            }
        }
        for j in 0..callees.len() {
            let cd = callees[j];
            let ckey = skey_mix(0, cd.module as u64 << 32 | cd.node as u64);
            if let Some(ix) = keep.ix.get(&ckey) {
                let ci = (*ix) as usize;
                if !visited.contains(&ci) {
                    visited.insert(ci);
                    q.push(ci);
                }
                continue;
            }
            let cm = cd.module as usize;
            if cm >= p.modules.len() || is_emit[cm] || !p.modules.at(cm).has_ast {
                continue;
            }
            let a = p.module_ast_const(cd.module);
            if !a.valid(cd.node) || a.at_const(cd.node).kind != NodeKind::NODE_FUNCTION || a.ext(cd.node).function.body == NODE_NONE {
                continue;
            }
            let fk = cd.module as u64 << 32 | cd.node as u64;
            let src_b: *const irc::CoreBody = if let Some(ix) = inls.keep_ix.get(&fk) {
                &inls.kept.at((*ix) as usize).body
            } else if let Some(vb) = inls.vec_body_ref(cd) {
                vb
            } else {
                null
            };
            if src_b == null {
                return false;
            }
            let mut w = Writer::new();
            unsafe (*src_b).save(&mut w);
            let mut r = Reader::new(w.buf.as_str().ptr(), w.buf.len());
            let mut cloned = irc::CoreBody::new(DefId { module: 0, node: NODE_NONE }, 0);
            cloned.load(&mut r);
            if !r.ok {
                return false;
            }
            let new_ix = keep.kept.len();
            keep.ix.insert(ckey, new_ix as u64);
            keep.kept.push(irl::KeptBody::from_body(cloned));
            visited.insert(new_ix);
            q.push(new_ix);
        }
    }
    return true;
}

/// Unpack saved contract/ghost bodies (skipping `emit_mods`) into `keep` and populate `omi`.
pub(package) fn unpack_prove_blob(blob: &String, is_emit: &Vector<bool>, keep: &mut irl::Keep, omi: &mut Map<u64, bool>) bool {
    if blob.len() == 0 {
        return true;
    }
    let mut r = Reader::new(blob.as_str().ptr(), blob.len());
    let mut omi_keys = Vector::<u64>::new();
    omi_keys.load(&mut r);
    for i in 0..omi_keys.len() {
        omi.insert(omi_keys[i], true);
    }
    let nb = r.u64() as usize;
    if !r.ok {
        return false;
    }
    keep.kept.reserve(nb);
    for _ in 0..nb {
        let mut b = irc::CoreBody::new(DefId { module: 0, node: NODE_NONE }, 0);
        b.load(&mut r);
        if !r.ok {
            return false;
        }
        let m = b.module as usize;
        if m < is_emit.len() && is_emit[m] {
            continue;
        }
        let key = skey_mix(0, b.owner.module as u64 << 32 | b.owner.node as u64);
        if keep.ix.contains_key(&key) {
            continue;
        }
        let ix = keep.kept.len() as u64;
        keep.ix.insert(key, ix);
        keep.kept.push(irl::KeptBody::from_body(b));
    }
    return r.ok && r.left() == 0;
}

pub(package) struct ModTokInfo {
    pub(package) outside_tok_id: u64,
    pub(package) gen_line_hash: u64,
    pub(package) tok_id: u64,
    pub(package) loc_tok_id: u64,
    pub(package) fn_nodes: Vector<NodeId>,
    pub(package) fn_body_toks: Vector<u64>,
}

pub(package) struct ParsedChange {
    pub(package) m: usize,
    pub(package) ast: Ast,
    pub(package) source: String,
    pub(package) src_id: u64,
    pub(package) tok_id: u64,
    pub(package) loc_tok_id: u64,
    pub(package) mtime: i64,
    pub(package) changed_fns: Vector<NodeId>,
}

pub(package) struct FastPlan {
    pub(package) hdr: WsHeader,
    pub(package) objs: WsObjs,
    pub(package) raw_buf: String,
    pub(package) pay_at: usize,
    pub(package) pay_raw_len: usize,
    pub(package) pay_flags: u64,
    pub(package) pay_hash: u64,
    pub(package) changed: Vector<usize>,
    pub(package) disk_changed: Vector<bool>,
    pub(package) parsed: Vector<ParsedChange>,
}

/// Hash the declaration-arena node kinds of `a` (`0..decl_end`, excluding pinned bodies and
/// synthesized nodes appended during typecheck).
pub(package) fn shape_of(a: &Ast) (u64, u32, u32) {
    let nn = if a.decl_end != 0 {
        a.decl_end as usize
    } else {
        a.nodes.len()
    };
    let mut h: u64 = FNV_BASIS;
    for i in 0..nn {
        h = (h ^ a.nodes.at(i).kind as u64).wrapping_mul(0x100000001B3u64);
    }
    return (h, nn as u32, 0u32);
}

/// Hash the import surface of module `a`.
pub(package) fn import_hash_of(a: &Ast, src: str) u64 {
    let mut h: u64 = FNV_BASIS;
    if a.root == NODE_NONE || a.at_const(a.root).kind != NodeKind::NODE_PROGRAM {
        return h;
    }
    let items = a.at_const(a.root).as_data.program.items;
    for i in 0..items.len {
        let id = a.list(items)[i as usize];
        let n = a.at_const(id);
        if n.kind != NodeKind::NODE_IMPORT {
            continue;
        }
        let im = n.as_import();
        h = skey_mix(h, im.path.len);
        for k in 0..im.path.len {
            let sp = a.at_const(a.list(im.path)[k as usize]).as_data.name.text;
            h = mix_str(h, src.slice(sp.start as usize, sp.end as usize));
        }
        if im.alias != NODE_NONE {
            let sp = a.at_const(im.alias).as_data.name.text;
            h = mix_str(skey_mix(h, 1), src.slice(sp.start as usize, sp.end as usize));
        } else {
            h = skey_mix(h, 0);
        }
        h = skey_mix(h, im.glob as u64);
    }
    return h;
}

const fn norm_co_node(s: &loader::ReachScan, key: u64) u64 {
    let nid = (key & 0xFFFFFFFFu64) as NodeId;
    if Ast::in_body(nid) {
        for di in 0..s.d_node.len() {
            if s.d_node[di] == nid {
                return key & 0xFFFFFFFF00000000u64 | 0x80000000u64 | di as u64;
            }
        }
    }
    return key;
}

/// Hash cross-module coroutine and cancellation summary outputs of one `ReachScan`
/// in an order-independent manner (robust against parallel typecheck edge-insertion order).
pub(package) fn co_scan_hash(s: &loader::ReachScan) u64 {
    let mut h: u64 = FNV_BASIS;
    h = skey_mix(h, s.c_used as u64);
    h = skey_mix(h, s.d_span.len() as u64);
    h = skey_mix(h, s.d_clo.len() as u64);
    for i in 0..s.d_clo.len() {
        h = skey_mix(h, s.d_clo[i]);
    }
    h = skey_mix(h, s.d_need.len() as u64);
    for i in 0..s.d_need.len() {
        h = skey_mix(h, s.d_need[i]);
    }
    let nr = s.r_decl.len();
    let mut edges = Vector::<u64>::with_capacity(nr);
    for i in 0..nr {
        let mut eh = skey_mix(FNV_BASIS, s.r_decl[i] as u64 | s.r_chk[i] as u64 << 32);
        eh = skey_mix(eh, norm_co_node(s, s.r_tgt[i]));
        let site = s.r_site[i];
        if site != 0xFFFFFFFFu32 && site as usize < s.s_bad.len() {
            let si = site as usize;
            eh = skey_mix(eh, s.s_bad[si]);
            eh = skey_mix(eh, s.s_par[si]);
            if si + 1 < s.s_prop.len() {
                let p0 = s.s_prop[si] as usize;
                let p1 = s.s_prop[si + 1] as usize;
                eh = skey_mix(eh, (p1 - p0) as u64);
                for pj in p0..p1 {
                    eh = skey_mix(eh, s.prop[pj]);
                }
            }
        }
        edges.push(eh);
    }
    edges.sort();
    edges.dedup();
    h = skey_mix(h, edges.len() as u64);
    for i in 0..edges.len() {
        h = skey_mix(h, edges[i]);
    }
    let mut seeds = Vector::<u64>::with_capacity(s.seeds.len());
    for i in 0..s.seeds.len() {
        seeds.push(norm_co_node(s, s.seeds[i]));
    }
    seeds.sort();
    seeds.dedup();
    h = skey_mix(h, seeds.len() as u64);
    for i in 0..seeds.len() {
        h = skey_mix(h, seeds[i]);
    }
    let mut escs = Vector::<u64>::with_capacity(s.esc.len());
    for i in 0..s.esc.len() {
        escs.push(norm_co_node(s, s.esc[i]));
    }
    escs.sort();
    escs.dedup();
    h = skey_mix(h, escs.len() as u64);
    for i in 0..escs.len() {
        h = skey_mix(h, escs[i]);
    }
    h = skey_mix(h, s.c_row.len() as u64);
    let mut cedges = Vector::<u64>::with_capacity(s.c_tgt.len());
    for i in 0..s.c_tgt.len() {
        let cs = (s.c_span[i] >> 32) as u32;
        let ce = (s.c_span[i] & 0xFFFFFFFFu64) as u32;
        let mut enc: u64 = 0xFFFFFFFFu64;
        for di in 0..s.c_row.len() {
            let e = s.c_row[di];
            if (e >> 32) as u32 <= cs && ce <= (e & 0xFFFFFFFFu64) as u32 {
                enc = di as u64;
                break;
            }
        }
        cedges.push(skey_mix(enc, s.c_tgt[i]));
    }
    cedges.sort();
    cedges.dedup();
    h = skey_mix(h, cedges.len() as u64);
    for i in 0..cedges.len() {
        h = skey_mix(h, cedges[i]);
    }
    return h | 1;
}

@derive(Copy)
struct BodyRange {
    node: NodeId,
    st: u32,
    en: u32,
}

const fn range_cmp(a: &BodyRange, b: &BodyRange) i32 {
    if a.st != b.st {
        return if a.st < b.st {
            -1
        } else {
            1
        };
    }
    if a.node < b.node {
        return -1;
    }
    if a.node > b.node {
        return 1;
    }
    return 0;
}

fn fn_body_span(a: &Ast, nid: NodeId) (u32, u32) {
    let b = a.ext(nid).function.body;
    if b == NODE_NONE {
        return (0, 0);
    }
    if a.valid(b) {
        let sp = a.at_const(b).span;
        return (sp.start, sp.end);
    }
    if let Some(sp) = a.body_spans.get(&b) {
        return ((*sp >> 32) as u32, (*sp & 0xFFFFFFFF) as u32);
    }
    return (0, 0);
}

fn fn_body_eligible(a: &Ast, nid: NodeId, in_gen_ext: bool) bool {
    let f = a.ext(nid).function;
    if in_gen_ext || f.generics.len != 0 || f.is_extern() || f.is_ghost() || f.is_const() || f.body == NODE_NONE {
        return false;
    }
    if a.attr_of(nid, AttrKind::ATTR_INLINE) != null || a.attr_of(nid, AttrKind::ATTR_ALWAYS_INLINE) != null || a.attr_of(
        nid,
        AttrKind::ATTR_EMIT_MACRO,
    ) != null || a.attr_of(nid, AttrKind::ATTR_SIMD_IMPL) != null || a.attr_of(nid, AttrKind::ATTR_TARGET_FEATURE) != null || a.attr_of(
        nid,
        AttrKind::ATTR_CONSTANT_TIME,
    ) != null || a.attr_of(nid, AttrKind::ATTR_TEST) != null {
        return false;
    }
    return true;
}

const fn line_of_offset(src: str, off: usize) u32 {
    let lim = if off < src.len() {
        off
    } else {
        src.len()
    };
    let mut line: u32 = 1;
    for i in 0..lim {
        if src[i] == b'\n' {
            line += 1;
        }
    }
    return line;
}

/// Partition `src`'s token stream into `outside_tok_id` (all declarations, contracts, attributes,
/// generic/const/inline bodies) and per-function `fn_body_toks` for eligible non-generic bodies.
pub(package) fn scan_mod_tokens(a: &Ast, src: str, file: str, toks: &Vector<tok::Token>) ModTokInfo {
    let mut ranges = Vector::<BodyRange>::new();
    let mut gen_lh: u64 = FNV_BASIS;
    let nb: u32 = if a.decl_end != 0 {
        a.decl_end
    } else {
        a.nodes.len() as u32
    };
    if a.root != NODE_NONE && a.at_const(a.root).kind == NodeKind::NODE_PROGRAM {
        let items = a.at_const(a.root).as_data.program.items;
        for i in 0..items.len {
            let id = a.list(items)[i as usize];
            if id >= nb {
                continue;
            }
            let k = a.at_const(id).kind;
            if k == NodeKind::NODE_FUNCTION {
                if fn_body_eligible(a, id, false) {
                    let (st, en) = fn_body_span(a, id);
                    if st < en && en as usize <= src.len() {
                        ranges.push(BodyRange { node: id, st: st, en: en });
                    }
                } else if a.ext(id).function.generics.len != 0 {
                    let ln = line_of_offset(src, a.at_const(id).span.start as usize);
                    gen_lh = skey_mix(gen_lh, id as u64 | ln as u64 << 32);
                }
            } else if k == NodeKind::NODE_EXTEND {
                let gen_ext = a.ext(id).extend_def.generics.len != 0;
                let ms = a.ext(id).extend_def.items;
                for j in 0..ms.len {
                    let mid = a.list(ms)[j as usize];
                    if mid >= nb || a.at_const(mid).kind != NodeKind::NODE_FUNCTION {
                        continue;
                    }
                    if fn_body_eligible(a, mid, gen_ext) {
                        let (st, en) = fn_body_span(a, mid);
                        if st < en && en as usize <= src.len() {
                            ranges.push(BodyRange { node: mid, st: st, en: en });
                        }
                    } else if gen_ext || a.ext(mid).function.generics.len != 0 {
                        let ln = line_of_offset(src, a.at_const(mid).span.start as usize);
                        gen_lh = skey_mix(gen_lh, mid as u64 | ln as u64 << 32);
                    }
                }
            }
        }
    }
    ranges.sort_by(range_cmp);
    let nr = ranges.len();
    let mut fn_nodes = Vector::<NodeId>::with_capacity(nr);
    let mut fn_toks = Vector::<u64>::with_capacity(nr);
    for i in 0..nr {
        fn_nodes.push(ranges[i].node);
        fn_toks.push(FNV_BASIS);
    }
    let mut out_h: u64 = FNV_BASIS;
    let mut ht: u64 = FNV_BASIS;
    let mut hl: u64 = FNV_BASIS;
    let mut pos: usize = 0;
    let mut line: u32 = 1;
    let mut line_start: usize = 0;
    let mut ri: usize = 0;
    let n = src.len();
    let _ = file;
    for i in 0..toks.len() {
        let t = toks[i];
        if t.kind() == tt::TokenType::Eof {
            continue;
        }
        let st = t.start() as usize;
        let en = t.end() as usize;
        while pos < st && pos < n {
            if src[pos] == b'\n' {
                line += 1;
                line_start = pos + 1;
            }
            pos += 1;
        }
        let col = (st - line_start) as u32 + 1;
        let sp = if st <= en && en <= n {
            src.slice(st, en)
        } else {
            ""
        };
        let tk = t.kind() as u64;
        ht = fnv_cont(skey_mix(ht, tk), sp);
        hl = fnv_cont(skey_mix(skey_mix(hl, tk), line as u64 | col as u64 << 32), sp);
        while ri < nr && ranges[ri].en as usize <= st {
            ri += 1;
        }
        if ri < nr && st >= ranges[ri].st as usize && en <= ranges[ri].en as usize {
            fn_toks.set(ri, fnv_cont(skey_mix(fn_toks[ri], tk), sp));
        } else {
            out_h = fnv_cont(skey_mix(out_h, tk), sp);
        }
    }
    return ModTokInfo {
        outside_tok_id: out_h | 1,
        gen_line_hash: gen_lh | 1,
        tok_id: ht | 1,
        loc_tok_id: hl | 1,
        fn_nodes: fn_nodes,
        fn_body_toks: fn_toks,
    };
}

fn scan_mod_lex(a: &Ast, src: str, file: str) ModTokInfo {
    let mut s = String::from_str(src);
    let mut lx = lex::Lexer::new(&mut s, file);
    lx.scan_tokens();
    let toks = lx.take_tokens();
    return scan_mod_tokens(a, &s, file, &toks);
}

fn file_stat_info(path: str) (i64, u64, bool) {
    if let Ok(md) = fs::stat(path) {
        return (md.modified_ns, md.size, true);
    }
    return (0, 0, false);
}

const fn is_disk_source(m: &loader::Module) bool {
    let mp = m.path.as_str();
    return m.file.len() != 0 && m.mtime != 0 && !m.implicit_index && !m.file.as_str().ends_with("/") && mp != "__std::tuple" && mp != "__std::target";
}

fn save_module(m: &loader::Module, w: &mut Writer) {
    m.path.save(w);
    m.file.save(w);
    m.orig_src_len.save(w);
    if is_disk_source(m) {
        let base_len = if m.orig_src_len != 0xFFFFFFFF && m.orig_src_len as usize <= m.source.len() {
            m.orig_src_len as usize
        } else {
            m.source.len()
        };
        let suf = m.source.as_str().slice(base_len, m.source.len());
        w.u64(1);
        w.u64(base_len as u64);
        w.u64(suf.len() as u64);
        w.bytes(suf.ptr(), suf.len());
    } else {
        w.u64(0);
        m.source.save(w);
    }
    m.src_id.save(w);
    m.tok_id.save(w);
    m.loc_tok_id.save(w);
    m.mtime.save(w);
    m.ast.save(w);
    m.has_ast.save(w);
    m.prelude.save(w);
    m.backend.save(w);
    m.pkg.save(w);
    m.scope.save(w);
    m.implicit_index.save(w);
}

pub(package) struct WsSaveData<'a> {
    pub(package) inls: &'a inl::InlineStore,
    pub(package) caps: &'a cap::CaptureStore,
    pub(package) pred: &'a Set<u64>,
    pub(package) late_seeds: &'a Set<u64>,
    pub(package) live: &'a Vector<bool>,
    pub(package) ext_backed: &'a Set<u64>,
    pub(package) env_defined: &'a Vector<u64>,
    pub(package) ext_emitted: &'a Set<u64>,
    pub(package) main_shut: u32,
    pub(package) have_main: bool,
    pub(package) main_mod: u64,
    pub(package) main_argv: bool,
    pub(package) prove_blob: &'a String,
    pub(package) prove_xmod: &'a Set<u64>,
    pub(package) prove_base_k: &'a Vector<u64>,
    pub(package) prove_std_ch: &'a Map<u64, u64>,
    pub(package) prove_read_h: &'a Map<u64, u64>,
    pub(package) lir_defs: &'a String,
}

struct ModSaveCtx {
    mods: *mut loader::Module,
    stamp_mod: i32,
    out: *mut String,
}

fn save_mod_job(ctx: *mut void, i: usize) {
    let c = unsafe &*(ctx as *const ModSaveCtx);
    let m = unsafe &mut *(c.mods + i);
    if m.has_ast && i as i32 != c.stamp_mod {
        m.ast.get_mut().compact_closed();
    }
    let mut w = Writer::new();
    save_module(m, &mut w);
    unsafe *(c.out + i) = replace(&mut w.buf, String::new());
}

struct InlSaveCtx {
    kept: *const inl::CalleeInfo,
    lo: *const usize,
    hi: *const usize,
    out: *mut String,
}

fn save_inl_job(ctx: *mut void, b: usize) {
    let c = unsafe &*(ctx as *const InlSaveCtx);
    let lo = unsafe c.lo[b];
    let hi = unsafe c.hi[b];
    let mut w = Writer::new();
    w.u64((hi - lo) as u64);
    for i in lo..hi {
        unsafe (*(c.kept + i)).save(&mut w);
    }
    unsafe *(c.out + b) = replace(&mut w.buf, String::new());
}

struct ModLoadCtx {
    ptrs: *const *const u8,
    lens: *const usize,
    is_chg: *const bool,
    out: *mut loader::Module,
    ok: *mut bool,
}

fn load_mod_job(ctx: *mut void, i: usize) {
    let c = unsafe &*(ctx as *const ModLoadCtx);
    let mut r = Reader::new(unsafe c.ptrs[i], unsafe c.lens[i]);
    let skip_disk = unsafe c.is_chg[i];
    let mut m = unsafe zeroed::<loader::Module>();
    m.path.load(&mut r);
    m.file.load(&mut r);
    m.orig_src_len.load(&mut r);
    let disk = r.u64();
    let mut base_len: usize = 0;
    let mut tail = String::new();
    if disk == 1 {
        base_len = r.u64() as usize;
        tail.load(&mut r);
    } else if disk == 0 {
        m.source.load(&mut r);
        if r.ok {
            m.source.pad_nul(lex::SOURCE_PAD);
        }
    } else {
        r.ok = false;
    }
    m.src_id.load(&mut r);
    m.tok_id.load(&mut r);
    m.loc_tok_id.load(&mut r);
    m.mtime.load(&mut r);
    m.ast.load(&mut r);
    m.has_ast.load(&mut r);
    m.prelude.load(&mut r);
    m.backend.load(&mut r);
    m.pkg.load(&mut r);
    m.scope.load(&mut r);
    m.implicit_index.load(&mut r);
    let mut ok = r.ok && r.left() == 0;
    if ok && disk == 1 && !skip_disk {
        switch loader::read_file(&m.file) {
            Some(mut base) => {
                if base.len() != base_len {
                    ok = false;
                } else {
                    if tail.len() != 0 {
                        base.push_str(&tail);
                        base.pad_nul(lex::SOURCE_PAD);
                    }
                    m.source = base;
                }
            },
            None => {
                ok = false;
            },
        }
    }
    unsafe *(c.out + i) = m;
    unsafe c.ok[i] = ok;
}

struct InlLoadCtx {
    ptrs: *const *const u8,
    lens: *const usize,
    out: *mut Vector<inl::CalleeInfo>,
    ok: *mut bool,
}

fn load_inl_job(ctx: *mut void, b: usize) {
    let c = unsafe &*(ctx as *const InlLoadCtx);
    let mut r = Reader::new(unsafe c.ptrs[b], unsafe c.lens[b]);
    let cnt = r.u64() as usize;
    let mut v = Vector::<inl::CalleeInfo>::with_capacity(cnt);
    for _ in 0..cnt {
        let mut ci = unsafe zeroed::<inl::CalleeInfo>();
        ci.load(&mut r);
        if !r.ok {
            break;
        }
        v.push(ci);
    }
    unsafe *(c.out + b) = v;
    unsafe c.ok[b] = r.ok && r.left() == 0;
}

fn save_payload_into(
    q: &mut loader::Package,
    e: &iri::Interp,
    extra: &WsSaveData,
    w: &mut Writer,
    mods_bytes_out: &mut usize,
    inls_bytes_out: &mut usize,
) {
    let nm = q.modules.len();
    let mut mod_bufs = Vector::<String>::with_capacity(nm);
    for _ in 0..nm {
        mod_bufs.push(String::new());
    }
    if nm != 0 {
        let mut mctx = ModSaveCtx { mods: q.modules.as_mut_ptr(), stamp_mod: q.stamp_mod, out: mod_bufs.as_mut_ptr() };
        par_rt::chunks(nm, q.jobs, save_mod_job, (&mut mctx) as *mut ModSaveCtx);
    }
    let mut tot_mods: usize = 0;
    for i in 0..nm {
        tot_mods += mod_bufs.at(i).len();
    }
    *mods_bytes_out = tot_mods;

    let nk = extra.inls.kept.len();
    let nb = if nk == 0 {
        0usize
    } else {
        (q.jobs.max(1) as usize * 2).min(nk)
    };
    let mut inl_lo = Vector::<usize>::with_capacity(nb);
    let mut inl_hi = Vector::<usize>::with_capacity(nb);
    let mut inl_bufs = Vector::<String>::with_capacity(nb);
    for b in 0..nb {
        inl_lo.push(b * nk / nb);
        inl_hi.push((b + 1) * nk / nb);
        inl_bufs.push(String::new());
    }
    if nb != 0 {
        let mut ictx = InlSaveCtx {
            kept: extra.inls.kept.as_ptr(),
            lo: inl_lo.as_ptr(),
            hi: inl_hi.as_ptr(),
            out: inl_bufs.as_mut_ptr(),
        };
        par_rt::chunks(nb, q.jobs, save_inl_job, (&mut ictx) as *mut InlSaveCtx);
    }
    let mut tot_inls: usize = 0;
    for b in 0..nb {
        tot_inls += inl_bufs.at(b).len();
    }
    *inls_bytes_out = tot_inls;

    w.buf.reserve(tot_mods + tot_inls + extra.prove_blob.len() + extra.lir_defs.len() + 8 * 1024 * 1024);
    w.u64(nm as u64);
    for i in 0..nm {
        w.u64(mod_bufs.at(i).len() as u64);
    }
    for i in 0..nm {
        let mb = mod_bufs.at(i);
        w.bytes(mb.as_str().ptr(), mb.len());
    }
    q.simd_levels.save(w);
    q.simd_hwcap.save(w);
    q.fn_union.save(w);
    q.simd_table.save(w);
    q.build_module.save(w);
    q.build_target.save(w);
    q.rt_module.save(w);
    q.rt_test.save(w);
    q.rt_counts.save(w);
    q.rt_branch_hints.save(w);
    q.rt_sampler.save(w);
    q.rt_libc.save(w);
    q.rt_builtins.save(w);
    q.rt_libm.save(w);
    q.rt_lanes.save(w);
    q.lazy_std.save(w);
    q.full_std_mask.save(w);
    q.root.save(w);
    q.root_module.save(w);
    q.stamp_mod.save(w);
    q.stamp_hash.save(w);
    q.vendors.save(w);
    q.vendor_std.save(w);
    q.core_module.save(w);
    q.core_seeded.save(w);
    w.bytes(((&q.builtin_decls[0]) as *const NodeId) as *const u8, sizeof([NodeId; loader::BT_COUNT_N]));
    q.method_used.save(w);
    q.co_state.save(w);
    q.co_spans.save(w);
    q.co_inst.save(w);
    q.co_fnv.save(w);
    q.cancel_state.save(w);
    q.cancel_marks.save(w);
    q.cancel_fnv.save(w);
    q.cancel_fnv_mask.save(w);
    q.cancel_used.save(w);
    q.always_methods.save(w);
    q.dyn_gslots.save(w);
    q.dyn_gdigest.save(w);
    q.prove_fd.save(w);
    q.xscoped.save(w);
    q.extern_ints.save(w);
    q.extern_objs.save(w);
    q.c_fns.save(w);
    q.opaque_cls.save(w);
    q.c_shaped.save(w);
    q.c_reads.save(w);
    q.opaque_lay.save(w);
    q.header_files.save(w);
    q.sched.save(w);
    q.tt.deref().get_ref().save(w);
    q.pub_map.save(w);
    q.publications.save(w);
    q.tt_class.save(w);
    q.mod_refs.save(w);
    q.mod_refs_w.save(w);
    q.mod_refs_ready.save(w);
    q.idx().save(w);
    q.dir_cache.save(w);
    q.carry.save(w);
    q.has_gen_syntax.save(w);
    q.gen_ty_map.save(w);
    q.gen_fn_map.save(w);
    q.gen_fn_idx.save(w);
    q.gen_tmpl_exts.save(w);
    q.gen_synth_items.save(w);
    q.ce_reads.get_ref().save(w);
    q.ce_vals.get_ref().save(w);
    q.ce_breads.get_ref().save(w);
    e.pending.save(w);
    e.pending_consts.save(w);
    e.pending_strict.save(w);
    e.inst_asserts.save(w);
    extra.inls.keep_ix.save(w);
    extra.inls.vec_ix.save(w);
    extra.inls.vec_bodies.save(w);
    extra.inls.lir_small.save(w);
    w.u64(nk as u64);
    w.u64(nb as u64);
    for b in 0..nb {
        w.u64(inl_bufs.at(b).len() as u64);
    }
    for b in 0..nb {
        let ib = inl_bufs.at(b);
        w.bytes(ib.as_str().ptr(), ib.len());
    }
    extra.caps.save(w);
    extra.pred.save(w);
    extra.late_seeds.save(w);
    extra.live.save(w);
    extra.ext_backed.save(w);
    extra.env_defined.save(w);
    extra.ext_emitted.save(w);
    extra.main_shut.save(w);
    extra.have_main.save(w);
    extra.main_mod.save(w);
    extra.main_argv.save(w);
    extra.prove_blob.save(w);
    extra.prove_xmod.save(w);
    extra.prove_base_k.save(w);
    extra.prove_std_ch.save(w);
    extra.prove_read_h.save(w);
    extra.lir_defs.save(w);
}

struct ModScanCtx {
    p: *const loader::Package,
    user_mods: *const usize,
    out: *mut ModTokInfo,
}

fn mod_scan_job(ctx: *mut void, j: usize) {
    let c = unsafe &*(ctx as *const ModScanCtx);
    let p = unsafe &*c.p;
    let m = unsafe c.user_mods[j];
    let md = p.modules.at(m);
    let info = scan_mod_lex(md.ast.get_ref(), &md.source, &md.file);
    unsafe c.out[j] = info;
}

const fn is_user_mod(m: &loader::Module) bool {
    return m.has_ast && !m.prelude && !m.backend && !m.implicit_index && m.file.len() != 0 && m.pkg != loader::PKG_STD && m.pkg != loader::PKG_FFI && !m.path.as_str().starts_with(
        "std::",
    ) && !m.path.as_str().starts_with("__std::");
}

fn join_dir_name(dir: str, name: str) String {
    let mut p = String::new();
    if dir.len() == 0 || dir == "." {
        p.push_str(name);
    } else if dir.ends_with("/") {
        p.format_into("{}{}", dir, name);
    } else {
        p.format_into("{}/{}", dir, name);
    }
    return p;
}

fn entry_relevant(dir: str, name: str, kind: Option<fs::FileKind>) bool {
    if name.ends_with(".spc") || name.ends_with(".h") {
        return true;
    }
    if name.len() == 0 || name.starts_with(".") {
        return false;
    }
    if let Some(k) = kind {
        if k == fs::FileKind::Dir || k == fs::FileKind::DirSymlink {
            return true;
        }
        if k == fs::FileKind::File || k == fs::FileKind::Other {
            return false;
        }
    }
    let full = join_dir_name(dir, name);
    return is_dir(&full);
}

fn ws_listing_id(dir: str, st: u8, names: &Vector<String>) u64 {
    let mut h = skey_mix(FNV_BASIS, st);
    for i in 0..names.len() {
        let nm = names.at(i).as_str();
        if entry_relevant(dir, nm, None) {
            h = mix_str(h, nm);
        }
    }
    return h;
}

fn ws_dir_id(dir: str) u64 {
    let opened = fs::read_dir(dir);
    if opened.is_err() {
        let st = if opened.unwrap_err().kind == IoErrorKind::NotFound {
            loader::DIR_ABSENT
        } else {
            loader::DIR_UNREAD
        };
        return skey_mix(FNV_BASIS, st);
    }
    let mut names = Vector::<String>::new();
    let mut d = opened.unwrap();
    while let Some(Ok(e)) = d.next() {
        if entry_relevant(dir, e.name, e.kind) {
            names.push(String::from_str(e.name));
        }
    }
    names.sort();
    let mut h = skey_mix(FNV_BASIS, loader::DIR_LISTED);
    for i in 0..names.len() {
        h = mix_str(h, names.at(i).as_str());
    }
    return h;
}

pub(package) struct WsCoInfo {
    pub(package) hash: u64,
    pub(package) co_idx: Vector<u32>,
    pub(package) cancel_idx: Vector<u32>,
    pub(package) fnv_idx: Vector<u32>,
}

/// Capture span-independent coroutine/cancellation summary and mark indices for module `m`.
pub(package) fn capture_co_info(p: &loader::Package, m: usize, s: &loader::ReachScan) WsCoInfo {
    let mut out = WsCoInfo {
        hash: co_scan_hash(s),
        co_idx: Vector::<u32>::new(),
        cancel_idx: Vector::<u32>::new(),
        fnv_idx: Vector::<u32>::new(),
    };
    if m < p.co_spans.len() {
        let cs = p.co_spans.at(m);
        if cs.len() != 0 {
            for di in 0..s.d_span.len() {
                let sp = s.d_span[di];
                let mut found = false;
                for j in 0..cs.len() {
                    if cs[j] == sp {
                        found = true;
                        break;
                    }
                }
                if found {
                    out.co_idx.push(di as u32);
                }
            }
            if out.co_idx.len() != cs.len() {
                out.hash = 0;
            }
        }
    }
    if m < p.cancel_marks.len() {
        let cm = p.cancel_marks.at(m);
        if cm.len() != 0 {
            for di in 0..s.c_row.len() {
                if cm.contains(&s.c_row[di]) {
                    out.cancel_idx.push(di as u32);
                }
            }
            if out.cancel_idx.len() != cm.len() {
                out.hash = 0;
            }
        }
    }
    let mut fnv_cnt: usize = 0;
    for j in 0..p.co_fnv.len() {
        let fk = p.co_fnv[j];
        if (fk >> 32) as usize != m {
            continue;
        }
        fnv_cnt += 1;
        let nid = (fk & 0xFFFFFFFFu64) as NodeId;
        let mut found = false;
        for di in 0..s.d_node.len() {
            if s.d_node[di] == nid {
                out.fnv_idx.push(di as u32);
                found = true;
                break;
            }
        }
        if !found {
            out.hash = 0;
        }
    }
    if out.fnv_idx.len() != fnv_cnt {
        out.hash = 0;
    }
    return out;
}

struct CompChunkCtx {
    raw_ptr: *const u8,
    lo: *const usize,
    hi: *const usize,
    out: *mut Vector<u8>,
    cflag: *mut u64,
    hashes: *mut u64,
}

fn comp_chunk_job(ctx: *mut void, c: usize) {
    let x = unsafe &*(ctx as *const CompChunkCtx);
    let lo = unsafe x.lo[c];
    let hi = unsafe x.hi[c];
    let n = hi - lo;
    let p = unsafe (x.raw_ptr + lo);
    let s = unsafe str::from_raw(p, n);
    unsafe x.hashes[c] = fnv(s);
    if n >= 64 {
        let mut comp = Vector::<u8>::with_capacity(n / 2 + 16);
        lz4::compress_block_into(str_bytes(s), &mut comp);
        if comp.len() < n {
            unsafe *(x.out + c) = comp;
            unsafe x.cflag[c] = 1;
            return;
        }
    }
    unsafe x.cflag[c] = 0;
}

struct DecompChunkCtx {
    src_ptrs: *const *const u8,
    src_lens: *const usize,
    raw_offs: *const usize,
    raw_lens: *const usize,
    cflags: *const u64,
    hashes: *const u64,
    dst: *mut u8,
    ok: *mut bool,
}

fn decomp_chunk_job(ctx: *mut void, c: usize) {
    let x = unsafe &*(ctx as *const DecompChunkCtx);
    let sp = unsafe x.src_ptrs[c];
    let sl = unsafe x.src_lens[c];
    let ro = unsafe x.raw_offs[c];
    let rl = unsafe x.raw_lens[c];
    let cf = unsafe x.cflags[c];
    let want = unsafe x.hashes[c];
    let dp = unsafe (x.dst + ro);
    if cf == 1 {
        let mut tmp = Vector::<u8>::new();
        let src_s = unsafe Slice::<u8> { ptr: sp, len: sl };
        if lz4::decompress_block_into(src_s, rl, &mut tmp).is_err() || tmp.len() != rl {
            unsafe x.ok[c] = false;
            return;
        }
        let got = fnv(unsafe str::from_raw(tmp.as_ptr(), rl));
        if got != want {
            unsafe x.ok[c] = false;
            return;
        }
        unsafe cstring::memcpy(dp, tmp.as_ptr(), rl);
        unsafe x.ok[c] = true;
    } else if cf == 0 {
        if sl != rl {
            unsafe x.ok[c] = false;
            return;
        }
        let got = fnv(unsafe str::from_raw(sp, rl));
        if got != want {
            unsafe x.ok[c] = false;
            return;
        }
        unsafe cstring::memcpy(dp, sp, rl);
        unsafe x.ok[c] = true;
    } else {
        unsafe x.ok[c] = false;
    }
}

/// Write `.ws_image.tmp` inside `gen_root` from declaration-only checked package state.
pub(package) fn write_tmp(
    gen_root: str,
    key: u64,
    nonce: u64,
    taken: i64,
    p: &mut loader::Package,
    e: &iri::Interp,
    std_dir: str,
    std_id: u64,
    build_toml_mt: i64,
    build_toml_id: u64,
    extra: &WsSaveData,
    mod_co: &Vector<WsCoInfo>,
    mod_has_insts: &Vector<bool>,
    mod_unique_ext: &Vector<Vector<u64>>,
    mod_unique_lint: &Vector<Vector<u64>>,
) bool {
    let n = p.modules.len();
    let mut user_mods = Vector::<usize>::new();
    for m in 0..n {
        if is_user_mod(p.modules.at(m)) {
            user_mods.push(m);
        }
    }
    let nu = user_mods.len();
    let mut scans = Vector::<ModTokInfo>::with_capacity(nu);
    for _ in 0..nu {
        scans.push(
            ModTokInfo {
                outside_tok_id: 0,
                gen_line_hash: 0,
                tok_id: 0,
                loc_tok_id: 0,
                fn_nodes: Vector::<NodeId>::new(),
                fn_body_toks: Vector::<u64>::new(),
            },
        );
    }
    if nu != 0 {
        let mut sctx = ModScanCtx { p: p, user_mods: user_mods.as_ptr(), out: scans.as_mut_ptr() };
        par_rt::chunks(nu, p.jobs, mod_scan_job, (&mut sctx) as *mut ModScanCtx);
    }
    let mut scan_ix = Vector::<usize>::with_capacity(n);
    for _ in 0..n {
        scan_ix.push(usize::MAX);
    }
    for j in 0..nu {
        scan_ix.set(user_mods[j], j);
    }
    let mut hdr = WsHeader { taken: taken, nonce: nonce };
    if build_toml_id != 0 {
        hdr.hdr_files.push(String::from_str("build.toml"));
        hdr.hdr_ids.push(build_toml_id);
        hdr.hdr_mts.push(build_toml_mt);
    }
    for i in 0..p.header_files.len() {
        let hp = p.header_files.at(i).as_str();
        let h = file_id(hp);
        if h == 0 {
            return false;
        }
        let (mt, _, ok) = file_stat_info(hp);
        if !ok {
            return false;
        }
        hdr.hdr_files.push(String::from_str(hp));
        hdr.hdr_ids.push(h);
        hdr.hdr_mts.push(mt);
    }
    let _ = std_id;
    if std_dir.len() != 0 {
        hdr.dirs.push(String::from_str(std_dir));
        hdr.dir_ids.push(ws_dir_id(std_dir));
    }
    let dc = &p.dir_cache;
    for i in 0..dc.dirs.len() {
        let dp = dc.dirs.at(i).as_str();
        hdr.dirs.push(dc.dirs.at(i).clone());
        hdr.dir_ids.push(ws_listing_id(dp, dc.state[i], dc.entries.at(i)));
    }
    hdr.mods.reserve(n);
    for m in 0..n {
        let md = p.modules.at(m);
        let (mt, sz, _) = if md.file.len() != 0 && !md.implicit_index {
            file_stat_info(&md.file)
        } else {
            (0i64, 0u64, false)
        };
        let (sh, sn, sc) = if md.has_ast {
            shape_of(md.ast.get_ref())
        } else {
            (0u64, 0u32, 0u32)
        };
        let ih = if md.has_ast {
            import_hash_of(md.ast.get_ref(), &md.source)
        } else {
            0u64
        };
        let is_st = md.prelude || md.pkg == loader::PKG_STD || md.pkg == loader::PKG_FFI || md.path.as_str().starts_with(
            "std::",
        ) || md.path.as_str().starts_with("__std::");
        let sj = scan_ix[m];
        let mut outside: u64 = 0;
        let mut gen_lh: u64 = 0;
        let mut fns = Vector::<NodeId>::new();
        let mut ftoks = Vector::<u64>::new();
        if sj != usize::MAX {
            let sc_r = scans.index_mut(sj);
            outside = sc_r.outside_tok_id;
            gen_lh = sc_r.gen_line_hash;
            fns = replace(&mut sc_r.fn_nodes, Vector::<NodeId>::new());
            ftoks = replace(&mut sc_r.fn_body_toks, Vector::<u64>::new());
        }
        let uext = if m < mod_unique_ext.len() {
            mod_unique_ext.at(m).clone()
        } else {
            Vector::<u64>::new()
        };
        let ulint = if m < mod_unique_lint.len() {
            mod_unique_lint.at(m).clone()
        } else {
            Vector::<u64>::new()
        };
        let mut pin_nodes = Vector::<NodeId>::new();
        let mut pin_lines = Vector::<u32>::new();
        if md.has_ast && sj != usize::MAX {
            let a = md.ast.get_ref();
            let nb9: u32 = if a.decl_end != 0 {
                a.decl_end
            } else {
                a.nodes.len() as u32
            };
            for id in 0..nb9 {
                let nd = a.at_const(id);
                if nd.kind != NodeKind::NODE_FUNCTION {
                    continue;
                }
                let fk = m as u64 << 32 | id as u64;
                let in_late = extra.late_seeds.contains(&fk);
                let in_inl = extra.inls.keeps(DefId { module: m as ModuleId, node: id }) || extra.inls.vec_ix.contains_key(
                    &fk,
                );
                if !in_late && !(in_inl && a.ext(id).function.vis != VIS_PRIVATE) {
                    continue;
                }
                pin_nodes.push(id);
                pin_lines.push(line_of_offset(&md.source, nd.span.start as usize));
            }
        }
        hdr.mods.push(
            WsModHeader {
                path: md.path.clone(),
                file: md.file.clone(),
                mtime: mt,
                size: sz,
                src_id: md.src_id,
                tok_id: md.tok_id,
                loc_tok_id: md.loc_tok_id,
                prelude: md.prelude,
                is_std: is_st,
                implicit_index: md.implicit_index,
                backend: md.backend,
                outside_tok_id: outside,
                import_hash: ih,
                shape_hash: sh,
                shape_nodes: sn,
                shape_children: sc,
                gen_line_hash: gen_lh,
                has_insts: m < mod_has_insts.len() && mod_has_insts[m],
                co_scan_hash: if m < mod_co.len() {
                    mod_co.at(m).hash
                } else {
                    0
                },
                co_mark_idx: if m < mod_co.len() {
                    mod_co.at(m).co_idx.clone()
                } else {
                    Vector::<u32>::new()
                },
                cancel_mark_idx: if m < mod_co.len() {
                    mod_co.at(m).cancel_idx.clone()
                } else {
                    Vector::<u32>::new()
                },
                co_fnv_idx: if m < mod_co.len() {
                    mod_co.at(m).fnv_idx.clone()
                } else {
                    Vector::<u32>::new()
                },
                fn_nodes: fns,
                fn_body_toks: ftoks,
                pub_inl_nodes: pin_nodes,
                pub_inl_lines: pin_lines,
                unique_ext: uext,
                unique_lint_refs: ulint,
            },
        );
    }
    let mut pw = Writer::new();
    let mut mods_sz: usize = 0;
    let mut inls_sz: usize = 0;
    save_payload_into(p, e, extra, &mut pw, &mut mods_sz, &mut inls_sz);
    if stdlib::getenv("SC_WS_TRACE") != null {
        eprint(
            "ws_image sizes (KiB): total={} mods={} inls={} prove_blob={} lir_defs={}\n",
            pw.buf.len() / 1024,
            mods_sz / 1024,
            inls_sz / 1024,
            extra.prove_blob.len() / 1024,
            extra.lir_defs.len() / 1024,
        );
    }
    let raw_len = pw.buf.len();
    let nc: usize = if raw_len >= 65536 {
        (p.jobs.max(1) as usize * 2).min(32).min(raw_len / 4096)
    } else {
        1
    };
    let mut c_lo = Vector::<usize>::with_capacity(nc);
    let mut c_hi = Vector::<usize>::with_capacity(nc);
    let mut c_out = Vector::<Vector<u8>>::with_capacity(nc);
    let mut c_flag = Vector::<u64>::new();
    let mut c_hash = Vector::<u64>::new();
    c_flag.resize_default(nc);
    c_hash.resize_default(nc);
    for c in 0..nc {
        c_lo.push(c * raw_len / nc);
        c_hi.push((c + 1) * raw_len / nc);
        c_out.push(Vector::<u8>::new());
    }
    let mut cctx = CompChunkCtx {
        raw_ptr: pw.buf.as_str().ptr(),
        lo: c_lo.as_ptr(),
        hi: c_hi.as_ptr(),
        out: c_out.as_mut_ptr(),
        cflag: c_flag.as_mut_ptr(),
        hashes: c_hash.as_mut_ptr(),
    };
    par_rt::chunks(nc, p.jobs, comp_chunk_job, (&mut cctx) as *mut CompChunkCtx);
    let mut pay_hash: u64 = FNV_BASIS;
    let mut pay_body_len: usize = 8 + nc * 32;
    for c in 0..nc {
        pay_hash = skey_mix(pay_hash, c_hash[c]);
        pay_body_len += if c_flag[c] != 0 {
            c_out.at(c).len()
        } else {
            c_hi[c] - c_lo[c]
        };
    }
    let mut cw = Writer::new();
    cw.buf.reserve(pay_body_len);
    cw.u64(nc as u64);
    for c in 0..nc {
        let rl = c_hi[c] - c_lo[c];
        let sl = if c_flag[c] != 0 {
            c_out.at(c).len()
        } else {
            rl
        };
        cw.u64(rl as u64);
        cw.u64(sl as u64);
        cw.u64(c_flag[c]);
        cw.u64(c_hash[c]);
    }
    for c in 0..nc {
        if c_flag[c] != 0 {
            let v = c_out.at(c);
            cw.bytes(v.as_ptr(), v.len());
        } else {
            let rl = c_hi[c] - c_lo[c];
            cw.bytes(unsafe (pw.buf.as_str().ptr() + c_lo[c]), rl);
        }
    }
    let flags: u64 = WS_CHUNKED;
    let disk_len = cw.buf.len();
    let mut hw = Writer::new();
    hw.u64(WS_MAGIC);
    hw.u64(WS_VER);
    hw.u64(key);
    hw.u64(raw_len as u64);
    hw.u64(flags);
    hw.u64(disk_len as u64);
    hw.u64(pay_hash);
    hdr.save(&mut hw);
    hw.align();
    let tmp = loader::join2(gen_root, ".ws_image.tmp");
    return write_file_atomic_parts(&tmp, &hw.buf, &cw.buf);
}

/// Write `.ws_objs` atomically after native codegen succeeds.
pub(package) fn publish_objs(gen_root: str, key: u64, nonce: u64, unit_files: u64, objs: &Vector<WsObjRec>) bool {
    let mut w = Writer::new();
    w.u64(WS_OBJS_MAGIC);
    w.u64(WS_VER);
    let rec = WsObjs { key: key, nonce: nonce, taken: clock::wall_ns(), unit_files: unit_files, objs: objs.clone() };
    rec.save(&mut w);
    let path = loader::join2(gen_root, WS_OBJS_FILE);
    return write_file_atomic(&path, &w.buf);
}

pub(package) fn settle(gen_root: str, ok: bool) {
    let tmp = loader::join2(gen_root, ".ws_image.tmp");
    let dst = loader::join2(gen_root, WS_IMAGE_FILE);
    let dirty = loader::join2(gen_root, WS_DIRTY_FILE);
    let objs = loader::join2(gen_root, WS_OBJS_FILE);
    if ok {
        if fs::rename(&tmp, &dst).is_ok() {
            let _ = fs::unlink(&dirty);
        } else {
            let _ = fs::unlink(&tmp);
            let _ = fs::unlink(&dst);
            let _ = fs::unlink(&objs);
            let _ = fs::unlink(&dirty);
        }
    } else {
        let _ = fs::unlink(&tmp);
        let _ = fs::unlink(&dst);
        let _ = fs::unlink(&objs);
        let _ = fs::unlink(&dirty);
    }
}

pub(package) fn remove_all(gen_root: str) {
    let _ = fs::unlink(loader::join2(gen_root, ".ws_image.tmp").as_str());
    let _ = fs::unlink(loader::join2(gen_root, WS_IMAGE_FILE).as_str());
    let _ = fs::unlink(loader::join2(gen_root, WS_OBJS_FILE).as_str());
    let _ = fs::unlink(loader::join2(gen_root, WS_DIRTY_FILE).as_str());
}

pub(package) fn read_dirty(gen_root: str) Vector<usize> {
    let mut out = Vector::<usize>::new();
    let txt = loader::read_file(loader::join2(gen_root, WS_DIRTY_FILE).as_str()).unwrap_or(String::new());
    for line in txt.as_str().split("\n") {
        if line.len() == 0 {
            continue;
        }
        if let Some(v) = line.parse_u64() {
            out.push(v as usize);
        }
    }
    return out;
}

pub(package) fn write_dirty(gen_root: str, dirty: &Vector<usize>) {
    let path = loader::join2(gen_root, WS_DIRTY_FILE);
    if dirty.len() == 0 {
        let _ = fs::unlink(&path);
        return;
    }
    let mut out = String::new();
    for i in 0..dirty.len() {
        out.format_into("{}\n", dirty[i]);
    }
    let _ = write_file_atomic(&path, &out);
}

fn read_objs(gen_root: str, key: u64, nonce: u64) Option<WsObjs> {
    let b = loader::read_file(loader::join2(gen_root, WS_OBJS_FILE).as_str())?;
    let mut r = Reader::new(b.as_str().ptr(), b.len());
    if r.u64() != WS_OBJS_MAGIC || r.u64() != WS_VER || !r.ok {
        return None;
    }
    let mut o = WsObjs {};
    o.load(&mut r);
    if !r.ok || r.left() != 0 || o.key != key || o.nonce != nonce {
        return None;
    }
    return Some(o);
}

/// Validate `.ws_image` header and re-parse changed user files before decompressing the payload.
/// Returns `None` on any cache miss, std/header/dir change, parse error, or non-body edit.
pub(package) fn probe_header(gen_root: str, key: u64, p_cfg: &mut loader::Package, target: i32) Option<FastPlan> {
    let raw = loader::read_file(loader::join2(gen_root, WS_IMAGE_FILE).as_str())?;
    let mut r = Reader::new(raw.as_str().ptr(), raw.len());
    let magic = r.u64();
    let ver = r.u64();
    let fkey = r.u64();
    let pay_raw_len = r.u64() as usize;
    let pay_flags = r.u64();
    let pay_disk_len = r.u64() as usize;
    let pay_hash = r.u64();
    if !r.ok || magic != WS_MAGIC || ver != WS_VER || fkey != key {
        ws_miss("header/key");
        return None;
    }
    let mut hdr = WsHeader {};
    hdr.load(&mut r);
    r.align();
    if !r.ok || r.left() != pay_disk_len {
        ws_miss("header/len");
        return None;
    }
    let pay_at = raw.len() - pay_disk_len;
    let objs = switch read_objs(gen_root, key, hdr.nonce) {
        Some(o) => o,
        None => {
            ws_miss("objs");
            return None;
        },
    };
    // Verify build.toml, C headers, and directory listings are unchanged.
    for i in 0..hdr.hdr_files.len() {
        let fp = hdr.hdr_files.at(i).as_str();
        let mt = hdr.hdr_mts[i];
        let (cmt, _, ok) = file_stat_info(fp);
        if !ok {
            ws_miss("hdr_stat");
            return None;
        }
        if mt != 0 && mt <= hdr.taken - SAME_SECOND && cmt == mt {
            continue;
        }
        if file_id(fp) != hdr.hdr_ids[i] {
            ws_miss("hdr_id");
            return None;
        }
    }
    for i in 0..hdr.dirs.len() {
        if ws_dir_id(hdr.dirs.at(i).as_str()) != hdr.dir_ids[i] {
            ws_miss("dir_id");
            return None;
        }
    }
    let n = hdr.mods.len();
    let dirty_list = read_dirty(gen_root);
    let mut is_dirty = Vector::<bool>::new();
    is_dirty.resize_default(n);
    for i in 0..dirty_list.len() {
        if dirty_list[i] < n {
            is_dirty.set(dirty_list[i], true);
        } else {
            return None;
        }
    }
    let mut changed = Vector::<usize>::new();
    let mut disk_changed = Vector::<bool>::new();
    let mut disk_texts = Vector::<String>::new();
    let mut disk_mts = Vector::<i64>::new();
    for m in 0..n {
        let mh = hdr.mods.at(m);
        if mh.file.len() == 0 || mh.implicit_index || mh.backend {
            continue;
        }
        let (cmt, csz, ok) = file_stat_info(&mh.file);
        if !ok {
            return None;
        }
        let mut same = mh.mtime != 0 && mh.mtime <= hdr.taken - SAME_SECOND && cmt == mh.mtime && csz == mh.size;
        let mut txt = String::new();
        if !same {
            txt = loader::read_file(&mh.file)?;
            same = str_id(&txt) == mh.src_id;
        }
        if !same && mh.is_std {
            return None;
        }
        if !same || is_dirty[m] {
            if mh.is_std || mh.outside_tok_id == 0 {
                return None;
            }
            if txt.len() == 0 {
                txt = loader::read_file(&mh.file)?;
            }
            changed.push(m);
            disk_changed.push(!same);
            disk_texts.push(txt);
            disk_mts.push(cmt);
            if changed.len() > MAX_FAST_CHANGED {
                return None;
            }
        }
    }
    if changed.len() == 0 {
        return None;
    }
    // Verify all existing object files listed in `.ws_objs` still match `(mtime, size, chash)` on disk.
    for k in 0..objs.objs.len() {
        let rec = objs.objs.at(k);
        let op = loader::join2(gen_root, &rec.rel);
        let (cmt, csz, ok) = file_stat_info(&op);
        if !ok || csz != rec.size {
            ws_miss("obj_stat");
            return None;
        }
        if rec.mtime != 0 && rec.mtime <= objs.taken - SAME_SECOND && cmt == rec.mtime {
            continue;
        }
        if rec.chash == 0 || file_nat_hash(&op) != rec.chash {
            ws_miss("obj_hash");
            return None;
        }
    }
    let mut parsed = Vector::<ParsedChange>::with_capacity(changed.len());
    for c in 0..changed.len() {
        let m = changed[c];
        let mh = hdr.mods.at(m);
        let mut src = replace(disk_texts.index_mut(c), String::new());
        let src_id = str_id(&src);
        let mut lx = lex::Lexer::new(&mut src, &mh.file);
        lx.scan_tokens();
        if lx.has_errors() {
            return None;
        }
        let toks = lx.take_tokens();
        let mut ps = par::Parser::new(toks, &src, &mh.file);
        ps.build_ast();
        if ps.has_errors() {
            return None;
        }
        let na = ps.take_ast();
        // Run platform_filter_module on a temporary slot in `p_cfg`.
        p_cfg.modules.truncate(0);
        let mut tmp_mod = unsafe zeroed::<loader::Module>();
        tmp_mod.path = mh.path.clone();
        tmp_mod.file = mh.file.clone();
        tmp_mod.orig_src_len = 0xFFFFFFFF;
        tmp_mod.source = src;
        tmp_mod.ast = UnsafeCell::new(na);
        tmp_mod.has_ast = true;
        p_cfg.modules.push(tmp_mod);
        p_cfg.platform_filter_module(0, target);
        let mut out_mod = p_cfg.modules.pop().unwrap();
        let a_ref = out_mod.ast.get_ref();
        if a_ref.has_gen_syntax || a_ref.annotated_queries.len() != 0 || a_ref.custom_attrs.len() != 0 {
            ws_miss("gen_syntax");
            return None;
        }
        let (sh, sn, sc) = shape_of(a_ref);
        if sh != mh.shape_hash || sn != mh.shape_nodes || sc != mh.shape_children {
            ws_miss("shape");
            return None;
        }
        if import_hash_of(a_ref, &out_mod.source) != mh.import_hash {
            ws_miss("import_hash");
            return None;
        }
        let ti = scan_mod_lex(a_ref, &out_mod.source, &mh.file);
        if ti.outside_tok_id != mh.outside_tok_id {
            ws_miss("outside_tok_id");
            return None;
        }
        if p_cfg.debug_info && mh.has_insts && ti.gen_line_hash != mh.gen_line_hash {
            ws_miss("gen_line_hash");
            return None;
        }
        if p_cfg.debug_info && mh.pub_inl_nodes.len() != 0 {
            for k in 0..mh.pub_inl_nodes.len() {
                let pn = mh.pub_inl_nodes[k];
                if !a_ref.valid(pn) || line_of_offset(&out_mod.source, a_ref.at_const(pn).span.start as usize) != mh.pub_inl_lines[k] {
                    ws_miss("inl_line_shift");
                    return None;
                }
            }
        }
        if ti.fn_nodes.len() != mh.fn_nodes.len() {
            ws_miss("fn_nodes_len");
            return None;
        }
        let mut cfns = Vector::<NodeId>::new();
        for k in 0..ti.fn_nodes.len() {
            if ti.fn_nodes[k] != mh.fn_nodes[k] {
                ws_miss("fn_node_id");
                return None;
            }
            if ti.fn_body_toks[k] != mh.fn_body_toks[k] {
                cfns.push(ti.fn_nodes[k]);
            }
        }
        parsed.push(
            ParsedChange {
                m: m,
                ast: replace(out_mod.ast.get_mut(), Ast::new(0)),
                source: replace(&mut out_mod.source, String::new()),
                src_id: src_id,
                tok_id: ti.tok_id,
                loc_tok_id: ti.loc_tok_id,
                mtime: disk_mts[c],
                changed_fns: cfns,
            },
        );
    }
    return Some(
        FastPlan {
            hdr: hdr,
            objs: objs,
            raw_buf: raw,
            pay_at: pay_at,
            pay_raw_len: pay_raw_len,
            pay_flags: pay_flags,
            pay_hash: pay_hash,
            changed: changed,
            disk_changed: disk_changed,
            parsed: parsed,
        },
    );
}

/// Decompress and deserialize the validated payload into `p`, `e`, and `extra`, reading unchanged
/// disk-backed sources in parallel across `jobs` workers.
pub(package) fn load_payload(
    plan: &FastPlan,
    p: &mut loader::Package,
    e: &mut iri::Interp,
    extra: &mut WsExtra,
    jobs: u32,
) bool {
    let mut decoded = Vector::<u8>::new();
    let pay_slice = plan.raw_buf.as_str().slice(plan.pay_at, plan.raw_buf.len());
    let (ptr, len) = if (plan.pay_flags & WS_CHUNKED) != 0 {
        let mut cr = Reader::new(pay_slice.ptr(), pay_slice.len());
        let nc = cr.u64() as usize;
        if !cr.ok || nc == 0 || nc > 1024 {
            return false;
        }
        let mut raw_offs = Vector::<usize>::with_capacity(nc);
        let mut raw_lens = Vector::<usize>::with_capacity(nc);
        let mut src_lens = Vector::<usize>::with_capacity(nc);
        let mut cflags = Vector::<u64>::with_capacity(nc);
        let mut hashes = Vector::<u64>::with_capacity(nc);
        let mut roff: usize = 0;
        let mut hmix: u64 = FNV_BASIS;
        for _ in 0..nc {
            let rl = cr.u64() as usize;
            let sl = cr.u64() as usize;
            let cf = cr.u64();
            let ch = cr.u64();
            raw_offs.push(roff);
            raw_lens.push(rl);
            src_lens.push(sl);
            cflags.push(cf);
            hashes.push(ch);
            roff += rl;
            hmix = skey_mix(hmix, ch);
        }
        if !cr.ok || roff != plan.pay_raw_len || hmix != plan.pay_hash {
            return false;
        }
        let mut src_ptrs = Vector::<*const u8>::with_capacity(nc);
        for c in 0..nc {
            let sp = cr.view(src_lens[c]);
            if !cr.ok {
                return false;
            }
            src_ptrs.push(sp);
        }
        if cr.left() != 0 {
            return false;
        }
        decoded.resize_default(plan.pay_raw_len);
        let mut coks = Vector::<bool>::new();
        coks.resize_default(nc);
        let mut dctx = DecompChunkCtx {
            src_ptrs: src_ptrs.as_ptr(),
            src_lens: src_lens.as_ptr(),
            raw_offs: raw_offs.as_ptr(),
            raw_lens: raw_lens.as_ptr(),
            cflags: cflags.as_ptr(),
            hashes: hashes.as_ptr(),
            dst: decoded.as_mut_ptr(),
            ok: coks.as_mut_ptr(),
        };
        par_rt::chunks(nc, jobs, decomp_chunk_job, (&mut dctx) as *mut DecompChunkCtx);
        for c in 0..nc {
            if !coks[c] {
                return false;
            }
        }
        (decoded.as_ptr(), decoded.len())
    } else if (plan.pay_flags & WS_LZ4) != 0 {
        decoded.truncate(0);
        if lz4::decompress_block_into(str_bytes(pay_slice), plan.pay_raw_len, &mut decoded).is_err() {
            return false;
        }
        if decoded.len() != plan.pay_raw_len || fnv(unsafe str::from_raw(decoded.as_ptr(), decoded.len())) != plan.pay_hash {
            return false;
        }
        (decoded.as_ptr(), decoded.len())
    } else {
        if pay_slice.len() != plan.pay_raw_len || fnv(pay_slice) != plan.pay_hash {
            return false;
        }
        (pay_slice.ptr(), pay_slice.len())
    };
    let mut r = Reader::new(ptr, len);
    let nm = r.u64() as usize;
    if !r.ok || nm != plan.hdr.mods.len() {
        return false;
    }
    let mut mod_lens = Vector::<usize>::with_capacity(nm);
    let mut mod_tot: usize = 0;
    for _ in 0..nm {
        let ml = r.u64() as usize;
        mod_lens.push(ml);
        mod_tot += ml;
    }
    if !r.ok || r.left() < mod_tot {
        return false;
    }
    let mut mod_ptrs = Vector::<*const u8>::with_capacity(nm);
    for i in 0..nm {
        let vp = r.view(mod_lens[i]);
        if !r.ok {
            return false;
        }
        mod_ptrs.push(vp);
    }
    let mut is_chg = Vector::<bool>::new();
    is_chg.resize_default(nm);
    for c in 0..plan.changed.len() {
        is_chg.set(plan.changed[c], true);
    }
    p.modules = Vector::<loader::Module>::with_capacity(nm);
    for _ in 0..nm {
        p.modules.push(unsafe zeroed::<loader::Module>());
    }
    let mut mod_oks = Vector::<bool>::new();
    mod_oks.resize_default(nm);
    if nm != 0 {
        let mut mlctx = ModLoadCtx {
            ptrs: mod_ptrs.as_ptr(),
            lens: mod_lens.as_ptr(),
            is_chg: is_chg.as_ptr(),
            out: p.modules.as_mut_ptr(),
            ok: mod_oks.as_mut_ptr(),
        };
        par_rt::chunks(nm, jobs, load_mod_job, (&mut mlctx) as *mut ModLoadCtx);
    }
    for i in 0..nm {
        if !mod_oks[i] {
            return false;
        }
    }
    p.mod_index = Map::<u64, u32>::new();
    p.mod_chain = Vector::<u32>::with_capacity(nm);
    for id in 0..nm {
        let h = fnv(&p.modules[id].path);
        let prev = switch p.mod_index.get(&h) {
            Some(v) => *v,
            None => loader::SYM_NONE,
        };
        p.mod_chain.push(prev);
        p.mod_index.insert(h, id as u32);
    }
    p.simd_levels.load(&mut r);
    p.simd_hwcap.load(&mut r);
    p.fn_union.load(&mut r);
    p.simd_table.load(&mut r);
    p.build_module.load(&mut r);
    p.build_target.load(&mut r);
    p.rt_module.load(&mut r);
    p.rt_test.load(&mut r);
    p.rt_counts.load(&mut r);
    p.rt_branch_hints.load(&mut r);
    p.rt_sampler.load(&mut r);
    p.rt_libc.load(&mut r);
    p.rt_builtins.load(&mut r);
    p.rt_libm.load(&mut r);
    p.rt_lanes.load(&mut r);
    p.lazy_std.load(&mut r);
    p.full_std_mask.load(&mut r);
    p.root.load(&mut r);
    p.root_module.load(&mut r);
    p.stamp_mod.load(&mut r);
    p.stamp_hash.load(&mut r);
    p.vendors.load(&mut r);
    p.vendor_std.load(&mut r);
    p.core_module.load(&mut r);
    p.core_seeded.load(&mut r);
    r.bytes(((&mut p.builtin_decls[0]) as *mut NodeId) as *mut u8, sizeof([NodeId; loader::BT_COUNT_N]));
    p.method_used.load(&mut r);
    p.co_state.load(&mut r);
    p.co_spans.load(&mut r);
    p.co_inst.load(&mut r);
    p.co_fnv.load(&mut r);
    p.cancel_state.load(&mut r);
    p.cancel_marks.load(&mut r);
    p.cancel_fnv.load(&mut r);
    p.cancel_fnv_mask.load(&mut r);
    p.cancel_used.load(&mut r);
    p.always_methods.load(&mut r);
    p.dyn_gslots.load(&mut r);
    p.dyn_gdigest.load(&mut r);
    p.prove_fd.load(&mut r);
    p.xscoped.load(&mut r);
    p.extern_ints.load(&mut r);
    p.extern_objs.load(&mut r);
    p.c_fns.load(&mut r);
    p.opaque_cls.load(&mut r);
    p.c_shaped.load(&mut r);
    p.c_reads.load(&mut r);
    p.opaque_lay.load(&mut r);
    p.header_files.load(&mut r);
    p.sched.load(&mut r);
    p.tt.deref_mut().get_mut().load(&mut r);
    p.pub_map.load(&mut r);
    p.publications.load(&mut r);
    p.tt_class.load(&mut r);
    p.mod_refs.load(&mut r);
    p.mod_refs_w.load(&mut r);
    p.mod_refs_ready.load(&mut r);
    p.idx_mut().load(&mut r);
    p.dir_cache.load(&mut r);
    p.carry.load(&mut r);
    p.has_gen_syntax.load(&mut r);
    p.gen_ty_map.load(&mut r);
    p.gen_fn_map.load(&mut r);
    p.gen_fn_idx.load(&mut r);
    p.gen_tmpl_exts.load(&mut r);
    p.gen_synth_items.load(&mut r);
    p.ce_reads.get_mut().load(&mut r);
    p.ce_vals.get_mut().load(&mut r);
    p.ce_breads.get_mut().load(&mut r);
    e.pending.load(&mut r);
    e.pending_consts.load(&mut r);
    e.pending_strict.load(&mut r);
    e.inst_asserts.load(&mut r);
    extra.inls.keep_ix.load(&mut r);
    extra.inls.vec_ix.load(&mut r);
    extra.inls.vec_bodies.load(&mut r);
    extra.inls.lir_small.load(&mut r);
    let nk = r.u64() as usize;
    let nb = r.u64() as usize;
    if !r.ok {
        return false;
    }
    let mut inl_lens = Vector::<usize>::with_capacity(nb);
    let mut inl_tot: usize = 0;
    for _ in 0..nb {
        let il = r.u64() as usize;
        inl_lens.push(il);
        inl_tot += il;
    }
    if !r.ok || r.left() < inl_tot {
        return false;
    }
    let mut inl_ptrs = Vector::<*const u8>::with_capacity(nb);
    for b in 0..nb {
        let vp = r.view(inl_lens[b]);
        if !r.ok {
            return false;
        }
        inl_ptrs.push(vp);
    }
    let mut inl_chunks = Vector::<Vector<inl::CalleeInfo>>::with_capacity(nb);
    for _ in 0..nb {
        inl_chunks.push(Vector::<inl::CalleeInfo>::new());
    }
    let mut inl_oks = Vector::<bool>::new();
    inl_oks.resize_default(nb);
    if nb != 0 {
        let mut ilctx = InlLoadCtx {
            ptrs: inl_ptrs.as_ptr(),
            lens: inl_lens.as_ptr(),
            out: inl_chunks.as_mut_ptr(),
            ok: inl_oks.as_mut_ptr(),
        };
        par_rt::chunks(nb, jobs, load_inl_job, (&mut ilctx) as *mut InlLoadCtx);
    }
    for b in 0..nb {
        if !inl_oks[b] {
            return false;
        }
    }
    extra.inls.kept = Vector::<inl::CalleeInfo>::with_capacity(nk);
    for b in 0..nb {
        let ch = inl_chunks.index_mut(b);
        for k in 0..ch.len() {
            extra.inls.kept.push(replace(ch.index_mut(k), unsafe zeroed::<inl::CalleeInfo>()));
        }
    }
    extra.caps.load(&mut r);
    extra.pred.load(&mut r);
    extra.late_seeds.load(&mut r);
    extra.live.load(&mut r);
    extra.ext_backed.load(&mut r);
    extra.env_defined.load(&mut r);
    extra.ext_emitted.load(&mut r);
    extra.main_shut.load(&mut r);
    extra.have_main.load(&mut r);
    extra.main_mod.load(&mut r);
    extra.main_argv.load(&mut r);
    extra.prove_blob.load(&mut r);
    extra.prove_xmod.load(&mut r);
    extra.prove_base_k.load(&mut r);
    extra.prove_std_ch.load(&mut r);
    extra.prove_read_h.load(&mut r);
    extra.lir_defs.load(&mut r);
    if !r.ok || r.left() != 0 {
        return false;
    }
    p.bind_types();
    p.refresh_gen_syntax();
    return true;
}
