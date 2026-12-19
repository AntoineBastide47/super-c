// Per-TU emission cache (see cemit_package): for every module whose fingerprint is unchanged the
// seed loop skips lowering and replays the module's journaled side effects (chunk texts, demand/
// glue/agg/proto attempts, liveness edges) through the emitter's own dedup gates. Sections are
// POSITION-INDEPENDENT: every TypeId a journaled event carries is translated to a section-local
// structural type table at record time and re-interned at replay, so a section records and replays
// under any pool state, including the parallel seed frontier, whose intern order is scheduling-
// dependent.
// The fingerprint is deliberately package-aware where emission is: it hashes the module's own source,
// what its items reach of the other modules' items (`keys_compute`: each item's shape, closed over what its
// declaration reads; the prelude whole), the ordered module path list (short-prefix collisions and ModuleId
// order rename symbols in UNRELATED TUs), the prelude-live bit, and the compiler binary itself. A section
// lists the functions its bodies call with what it read of each (`dep_hash`) and the method names its
// emission looked up over every module's extends with what defines each (`method_surface`), which must
// still hold for it to replay; it names another module's nodes by name key and offset (`dref`), so an
// item added or removed elsewhere in that module moves none. A module's key also holds the functions
// the type check's evaluations ran for the modules of its closure and the values they computed for those
// modules' constants (`ce_sites`: a value may come from any of them), and the functions whose module is
// not known for every module. Shared headers, the instance TU, layout
// asserts and TU liveness are recomputed every build, so a replayed module's bytes land in a fully
// fresh assembly.
import ast::ast as *;
import build_system::manifest as bman;
import emit::mangle as mbe;
import ir::capture as cap;
import ir::inline as inl;
import module::loader as loader;
import std::platform::fs;
import driver::util as *;
import stdio;
import utils::persist as *;
import stdlib;
import build_system::ext as ext;
import lir::ct as lct;
import lexer::lexer as lex;
import lexer::token as tok;
import graph::instances as ig;
import graph::items as gitems;
import lir::ocache as oc;
import utils::par as par;

const TUC_MAGIC: u32 = 0x53435455; // "UTCS" little-endian spells SCTU on disk
const TUC_VER: u32 = 31;

const fn fnv_mix(h: u64, v: u64) u64 {
    let mut x = h;
    x = (x ^ v & 0xFF).wrapping_mul(1099511628211u64);
    x = (x ^ v >> 8 & 0xFF).wrapping_mul(1099511628211u64);
    x = (x ^ v >> 16 & 0xFF).wrapping_mul(1099511628211u64);
    x = (x ^ v >> 24 & 0xFF).wrapping_mul(1099511628211u64);
    x = (x ^ v >> 32 & 0xFF).wrapping_mul(1099511628211u64);
    x = (x ^ v >> 40 & 0xFF).wrapping_mul(1099511628211u64);
    x = (x ^ v >> 48 & 0xFF).wrapping_mul(1099511628211u64);
    x = (x ^ v >> 56 & 0xFF).wrapping_mul(1099511628211u64);
    return x;
}

fn w32(o: &mut String, v: u32) {
    o.push_byte((v & 0xFF) as u8);
    o.push_byte((v >> 8 & 0xFF) as u8);
    o.push_byte((v >> 16 & 0xFF) as u8);
    o.push_byte((v >> 24 & 0xFF) as u8);
}

fn w64(o: &mut String, v: u64) {
    w32(o, (v & 0xFFFFFFFF) as u32);
    w32(o, (v >> 32) as u32);
}

fn w128(o: &mut String, v: i128) {
    w64(o, v.limb(0));
    w64(o, v.limb(1));
}

// Overwrite the u32 at `at` (a slot `w32` reserved).
const fn p32(o: &mut String, at: usize, v: u32) {
    o.set_byte(at, (v & 0xFF) as u8);
    o.set_byte(at + 1, (v >> 8 & 0xFF) as u8);
    o.set_byte(at + 2, (v >> 16 & 0xFF) as u8);
    o.set_byte(at + 3, (v >> 24 & 0xFF) as u8);
}

fn wstr(o: &mut String, s: str) {
    w32(o, s.len() as u32);
    o.push_str(s);
}

/// Bounds-checked little-endian cursor over the loaded cache image. Any overrun latches `ok=false`
/// and every later read returns zero, so a truncated or corrupt file degrades to a cache miss.
pub(package) struct Rd<'a> {
    pub(package) sp: Slice<'a, u8>,
    pub(package) at: usize,
    pub(package) end: usize,
    pub(package) ok: bool,
}

/// The per-TU cache for one build: per-module keys, the previous image, and per-module hit flags.
pub(package) struct Tuc {
    pub(package) on: bool,
    pub(package) hdr: u64,
    pub(package) keys: Vector<u64>,
    pub(package) raw: String, // previous cache image ("" = none)
    pub(package) hit: Vector<bool>,
    pub(package) soff: Vector<u64>, // payload offset per module in `raw` (past key, len and dependencies)
    pub(package) slen: Vector<u64>,
    pub(package) doff: Vector<u64>, // offset per module of its section's dependencies in `raw`
    // What the keys and the dependencies read of each module (`shapes`).
    pub(package) sh: Shapes,
    // The previous image's held records (`lir::hold`, after its sections), which outlive `raw`; per module,
    // its record's offset in `hraw`, length (0: none) and the native key it was written under
    // (its emission key xor `driver::emit::nat_base`).
    pub(package) hraw: String,
    pub(package) hoff: Vector<u64>,
    pub(package) hlen: Vector<u64>,
    pub(package) hnat: Vector<u64>,
    // The next cache image's sections, assembled section by section in module order; the held records
    // follow them in its file (`image_begin`).
    pub(package) out: String,
    pub(package) path: String,
    // The directory of the optimizer's results (`lir::ocache`), beside the image.
    pub(package) opt: String,
    // Scratch of the live section `sec_rec` writes, reused across sections.
    pub(package) tt: TtRec,
    pub(package) xs: Vector<u32>,
    pub(package) sat: Vector<u32>,
    // Each item by its module and name key (`fnv_mix(skey, module)`), for the declaration tables.
    pub(package) items: Map<u64, u32>,
    // Per method name (its FNV), the hash of the extends with a method of that name, in module and
    // declaration order (`method_surface`): what a lookup by name over every module reads.
    pub(package) msurf: Map<u64, u64>,
}

fn header_hash(p: &loader::Package, target: i32) u64 {
    // The compiler's content hash: a different compiler at the same path, with any mtime, must not match.
    let cid = compiler_id();
    if cid == 0 {
        return 0;
    }
    let mut h = fnv_mix(FNV_BASIS, cid);
    h = fnv_mix(h, TUC_VER);
    // Emission-mode switches change the C a body renders to or its checks: a record written under one
    // mode must never replay under another.
    for i in 0..inl::EMIT_MODE_ENV_N {
        let e = stdlib::get_env(inl::emit_mode_env(i));
        if e.is_some() {
            h = fnv_cont(h, e.unwrap().as_str());
            h = fnv_mix(h, 101 + i as u64);
        }
    }
    h = fnv_mix(h, target as u64 ^ p.arch as u64 << 8);
    // The project's steps and the installed hooks (`build::ext_id`).
    h = fnv_mix(h, ext::id());
    // The CPU features and the backend table decide the vector entries a body
    // calls: every entry's key, features and name.
    h = fnv_mix(fnv_mix(fnv_mix(h, p.features.w[0]), p.features.w[1]), p.simd_width);
    // The build constants of the profile's configuration select code; a native build renders whole
    // slice parameters (no `__r` split, `cbe::native_on`).
    h = fnv_mix(fnv_mix(h, p.build_cfg), p.native as u64);
    for i in 0..p.simd_levels.len() {
        h = fnv_mix(fnv_mix(h, p.simd_levels[i].w[0]), p.simd_levels[i].w[1]);
    }
    for i in 0..p.simd_hwcap.len() {
        h = fnv_mix(h, p.simd_hwcap[i]);
    }
    // The features of the program's functions with their own (`fn_union`): with the levels they give the
    // widest vector register a body compiles for, which decides the form of a body its callers inline
    // (`lir::ir::Package.vec_max`).
    h = fnv_mix(fnv_mix(h, p.fn_union.w[0]), p.fn_union.w[1]);
    for i in 0..p.simd_table.len() {
        let e = *p.simd_table.at(i);
        let a = p.module_ast_const(e.module);
        let nm = a.at_const(a.ext_name(e.node)).as_data.name.text;
        h = fnv_mix(fnv_mix(h, e.key), e.fs.w[0] ^ e.fs.w[1] << 1);
        h = fnv_cont(h, p.modules[e.module as usize].source.as_str().slice(nm.start as usize, nm.end as usize));
    }
    h = fnv_mix(h, p.bootstrap as u64);
    h = fnv_mix(h, p.modules.len() as u64);
    // The ordered path list: prefixing (`user_mods > 1`), short-prefix collisions and ModuleId
    // numbering are all pure functions of it.
    for i in 0..p.modules.len() {
        h = fnv_cont(h, &p.modules[i].path);
        h = fnv_mix(h, p.modules[i].has_ast as u64);
    }
    // The reachability's package-wide answers; each module's rows key that module (`keys_compute`).
    let mut reach = p.co_state as u64 | p.cancel_state as u64 << 8;
    reach = reach | p.cancel_used as u64 << 16 | p.cancel_fnv as u64 << 17;
    h = fnv_mix(h, reach);
    return fnv_mix(h, p.cancel_fnv_mask);
}

// Module `m`'s coroutine and cancellation rows (`reach_fold`), order-free.
const fn rows_hash(p: &loader::Package, m: usize) u64 {
    let mut h = FNV_BASIS;
    if m < p.co_spans.len() {
        let row = p.co_spans.at(m);
        for k in 0..row.len() {
            h = h ^ fnv_mix(0x51, *row.at(k));
        }
    }
    if m < p.co_inst.len() {
        let row = p.co_inst.at(m);
        for k in 0..row.len() {
            h = h ^ fnv_mix(0x52, *row.at(k));
        }
    }
    if m < p.cancel_marks.len() {
        let mut it = p.cancel_marks.at(m).iter();
        while let Some(e) = it.next() {
            h = h ^ fnv_mix(0x53, *e);
        }
    }
    return h;
}

/// What the other modules' emission reads of each module, computed while the body syntax is live
/// (`shapes`). A body that is not generic, not a `const fn`, not an interface member and not a member of
/// a generic `extend` lives in the body arena (`Ast.b`): its text and nodes reach another module only
/// through a call of it, which the calling module's section lists (`dep_hash`), and in a build whose LIR
/// optimizer runs through what the module's functions reach (`reach_mix`). The rest is the module's
/// shape: its source outside those bodies' blocks and the kinds of its module-arena nodes, whose ids the
/// sections and the type tables name.
pub(package) struct Shapes {
    pub(package) mh: Vector<u64>,
    /// Per module: the kinds of its module-arena nodes, the hash of its text outside the blocks, and the
    /// hash of that text's tokens (`token_hash`), which the image keeps under it: the text of a module
    /// lexes again only when it changed.
    pub(package) kh: Vector<u64>,
    pub(package) raw: Vector<u64>,
    pub(package) tok: Vector<u64>,
    /// The functions with a body in the body arena or past the declarations (`Ast::past_decls`), as
    /// `module << 32 | node` ascending, each one's block span (`start << 32 | end`), and per module the
    /// first of its functions (`fo[m]..fo[m + 1]`).
    pub(package) fns: Vector<u64>,
    pub(package) blk: Vector<u64>,
    pub(package) fo: Vector<u32>,
    /// Per module, what the type check's evaluations ran and computed for it, the unknown site's, then per
    /// module the part outside function bodies (`ce_sites`); empty until `tuc_setup` fills it.
    pub(package) ceh: Vector<u64>,
    /// Per function, what the evaluations inside its body ran (`body_evals`); empty until `tuc_setup` fills
    /// it.
    pub(package) beh: Map<u64, u64>,
    /// Per item, the hash of its text's tokens outside those blocks with its attributes (`itok`); per
    /// module, the same of its text before its first item (`htok`): what an importer reads of an item it
    /// reaches (`keys_compute`). The image keeps them per module in item order (`item_toks`), so an
    /// unchanged module's text is not lexed again.
    pub(package) itok: Vector<u64>,
    pub(package) htok: Vector<u64>,
    /// Per constant item, the hash of the values the evaluations computed for it (`Package.ce_vals`).
    pub(package) cv: Map<u32, u64>,
}

// Whether a build of `p` into `gen_root` may keep the cache. The evaluator check runs every test's body as
// the emitter lowers it, and a build that asks for the LIR text (`lir_out`) or whose hooks read the LIR
// (`ext::reads_ir`) needs every body: a replayed body is not rendered. So does `--emit-c` of constant-time
// code: their object holds every one (`ct_object`); a `-fblock-counts` build, whose registry names
// every body's counter (`Lower::count_registry`); and a build a profile guides (`SC_PROFILE_USE`), whose
// file no cache key holds.
fn cacheable(p: &loader::Package, gen_root: str) bool {
    return !(gen_root.len() == 0 || p.modules.len() == 0 || p.lir_out != null || ext::reads_ir() || stdlib::getenv(
        "SC_LIR_EVAL",
    ) != null || stdlib::getenv("SC_PROFILE_USE") != null || !p.native && lct::loaded(p) || (p.cg & (bman::CG_BLOCK_COUNTS | bman::CG_BRANCH_HINTS)) != 0);
}

/// The shapes of `p`'s modules (`Shapes`) for a cache in `gen_root`, none when the build keeps no cache
/// there. `shapes_finish` gives the hashes.
pub(package) fn shapes(p: &loader::Package, gen_root: str) Shapes {
    let mut s = Shapes {};
    if !cacheable(p, gen_root) || stdlib::getenv("SC_NO_TU_CACHE") != null {
        return s;
    }
    let n = p.modules.len();
    s.kh.resize_default(n);
    s.raw.resize_default(n);
    let mut sp = Vector::<u64>::new();
    for m in 0..n {
        s.fo.push(s.fns.len() as u32);
        if !p.modules[m].has_ast {
            continue;
        }
        let a = p.module_ast_const(m as ModuleId);
        // The declarations' nodes: the pinned bodies past them count by their callers (`dep_hash`,
        // `reach_mix`).
        let nb = pick(a.decl_end != 0, a.decl_end as usize, a.nodes.len());
        let mut h = fnv_mix(FNV_BASIS, nb as u64);
        for id in 0..nb {
            let nd = a.at_const(id as NodeId);
            h = fnv_mix(h, nd.kind as u64);
            if nd.kind != NodeKind::NODE_FUNCTION {
                continue;
            }
            let b = a.ext(id as NodeId).function.body;
            if b != NODE_NONE && (Ast::in_body(b) || a.past_decls(b)) {
                if a.valid(b) {
                    let bs = a.at_const(b).span;
                    s.fns.push(m as u64 << 32 | id as u64);
                    s.blk.push(bs.start as u64 << 32 | bs.end as u64);
                } else if Ast::in_body(b) {
                    if let Some(sp) = a.body_spans.get(&b) {
                        s.fns.push(m as u64 << 32 | id as u64);
                        s.blk.push(*sp);
                    }
                }
            }
        }
        s.kh.set(m, h);
    }
    s.fo.push(s.fns.len() as u32);
    for m in 0..n {
        if p.modules[m].has_ast {
            let mut rh = FNV_BASIS;
            outside(
                &s,
                m,
                &p.modules[m].source,
                &mut sp,
                |piece: str| {
                    rh = fnv_mix(rh, str_id(piece));
                },
            );
            s.raw.set(m, rh | 1);
        }
    }
    return s;
}

// The text between extend item `i`'s braces (its members are items, each with its own text, their
// comments too), `(0, 0)` for another item: an extend's text is its head alone.
fn ext_inner(p: &loader::Package, a: &Ast, src: str, i: usize) (usize, usize) {
    let it = *p.idx().items.at(i);
    if it.kind != loader::ItemKind::IK_EXTEND as u8 {
        return (0, 0);
    }
    let sd = a.at_const(it.node).span;
    let ed = a.ext_extend(it.node);
    let mut at = a.at_const(ed.target_type).span.end as usize;
    if ed.interface_type != NODE_NONE {
        at = at.max(a.at_const(ed.interface_type).span.end as usize);
    }
    while at < sd.end as usize && src.byte_at(at) != b'{' {
        at += 1;
    }
    if at + 1 >= sd.end as usize {
        return (0, 0);
    }
    return (at + 1, sd.end as usize - 1);
}

/// The shapes of `p`'s modules as the prover reads them (`driver::emit::prove_keys`), finished: a module's
/// token hash is the cache image's in `gen_root` when its text outside the blocks is the same. None (empty)
/// when the build keeps no cache there.
pub(package) fn shapes_early(p: &loader::Package, gen_root: str) Shapes {
    let mut s = shapes(p, gen_root);
    if s.kh.len() == 0 {
        return s;
    }
    let n = p.modules.len();
    let mut path = String::from_str(gen_root);
    path.push_str("/.tu_cache");
    let need = 20 + n * 16;
    let mut head = Vector::<u8>::new();
    if let Ok(mut f) = fs::open(&path, fs::OpenOptions { read: true }) {
        head.resize_default(need);
        let mut got: usize = 0;
        while got < need {
            let k = switch f.read(head.as_mut_slice()[got..need]) {
                Ok(x) => x,
                Err(_) => 0,
            };
            if k == 0 {
                break;
            }
            got += k;
        }
        if got != need {
            head.truncate(0);
        }
        let _ = f.close();
    }
    let mut r = Rd { sp: head.as_slice(), at: 0, end: head.len(), ok: true };
    let mut oraw = Vector::<u64>::new();
    let mut otok = Vector::<u64>::new();
    if head.len() == need && r.r32() == TUC_MAGIC && r.r32() == TUC_VER {
        let _hdr = r.r64();
        if r.r32() as usize == n {
            for _ in 0..n {
                oraw.push(r.r64());
                otok.push(r.r64());
            }
            if !r.ok {
                oraw.truncate(0);
                otok.truncate(0);
            }
        }
    }
    shapes_finish(p, &mut s, &oraw, &otok);
    return s;
}

// Each piece of module `m`'s source `src` outside its functions' blocks, in source order, to `f`; `sp`
// is scratch. Nested blocks lie inside a block the walk skips.
fn outside<F: fn(str)>(s: &Shapes, m: usize, src: str, sp: &mut Vector<u64>, f: F) {
    sp.truncate(0);
    for k in s.fo[m] as usize..s.fo[m + 1] as usize {
        sp.push(s.blk[k]);
    }
    sp.sort();
    let mut at: usize = 0;
    for k in 0..sp.len() {
        let st = (sp[k] >> 32) as usize;
        let en = (sp[k] & 0xFFFFFFFF) as usize;
        if st < at || en > src.len() {
            continue;
        }
        f(src.slice(at, st));
        at = en;
    }
    f(src.slice(at, src.len()));
}

// The shapes' hashes (`Shapes.mh`): a module's token hash is the previous image's (`oraw`, `otok`) when
// its text outside the blocks is the same, else its text lexes again.
fn shapes_finish(p: &loader::Package, s: &mut Shapes, oraw: &Vector<u64>, otok: &Vector<u64>) {
    let n = p.modules.len();
    s.mh.resize_default(n);
    s.tok.resize_default(n);
    let mut sp = Vector::<u64>::new();
    let mut text = String::new();
    let mut toks = Vector::<tok::Token>::new();
    for m in 0..n {
        if !p.modules[m].has_ast {
            continue;
        }
        let mut th = 0u64;
        if m < oraw.len() && oraw[m] == s.raw[m] {
            th = otok[m];
        } else {
            // A block's braces are tokens at a token boundary, so the text between two blocks lexes alone.
            text.truncate(0);
            outside(
                s,
                m,
                &p.modules[m].source,
                &mut sp,
                |piece: str| {
                    text.push_str(piece);
                    text.push_str(" {} ");
                },
            );
            th = token_hash(FNV_BASIS, &mut text, &mut toks);
        }
        s.tok.set(m, th);
        s.mh.set(m, fnv_mix(s.kh[m], th));
    }
}

// The shapes' hashes (`shapes_finish`) with the items' and module heads' token hashes (`Shapes.itok`,
// `htok`), which the keys alone read: the previous image's when the module's text outside the blocks is
// the same (`oraw`, `otok`; `oit` from `ooff[m]`, its items' in order, then its head's; all empty without a
// previous image), else the module's text lexes once for all of them. A token counts for the innermost item whose
// text holds it (`ext_inner`: an extend's head alone; each of the items of one span), for the head before
// the first item, else for the module alone.
fn item_toks(
    p: &loader::Package,
    s: &mut Shapes,
    oraw: &Vector<u64>,
    otok: &Vector<u64>,
    oit: &Vector<u64>,
    ooff: &Vector<u32>,
) {
    let n = p.modules.len();
    s.mh.resize_default(n);
    s.tok.resize_default(n);
    s.itok.resize_default(p.idx().items.len());
    s.htok.resize_default(n);
    let mut at = Map::<u32, u64>::new();
    let mut sp = Vector::<u64>::new();
    let mut text = String::new();
    let mut pm = Vector::<u64>::new();
    let mut ord = Vector::<u64>::new();
    let mut hs = Vector::<u64>::new();
    let mut toks = Vector::<tok::Token>::new();
    for m in 0..n {
        if !p.modules[m].has_ast {
            continue;
        }
        let i0 = p.idx().mod_items[m] as usize;
        let i1 = p.idx().mod_items[m + 1] as usize;
        let same = m < oraw.len() && oraw[m] == s.raw[m];
        if same && ooff[m + 1] - ooff[m] == (i1 - i0 + 1) as u32 {
            let o = ooff[m] as usize;
            s.tok.set(m, otok[m]);
            s.mh.set(m, fnv_mix(s.kh[m], otok[m]));
            for i in i0..i1 {
                s.itok.set(i, oit[o + i - i0]);
            }
            s.htok.set(m, oit[o + i1 - i0]);
            continue;
        }
        let a = p.module_ast_const(m as ModuleId);
        let src = p.modules[m].source.as_str();
        // Each item's tokens start from its attributes' hash (kind, expression, argument, text).
        at.clear();
        for k in 0..a.attrs.len() {
            let r = a.attrs.at(k);
            let mut h = at.get(&r.owner).map(|x: &u64| *x).unwrap_or(FNV_BASIS);
            h = fnv_mix(fnv_mix(fnv_mix(h, r.kind), r.expr as u64), r.arg);
            if r.str_span.end as usize <= src.len() && r.str_span.start <= r.str_span.end {
                h = fnv_mix(h, str_id(src.slice(r.str_span.start as usize, r.str_span.end as usize)));
            }
            at.insert(r.owner, h);
        }
        // The text `outside` gives, with per piece its start in the text and in the source (a block's
        // braces stand at the block's start).
        text.truncate(0);
        pm.truncate(0);
        outside(
            s,
            m,
            src,
            &mut sp,
            |piece: str| {
                let so = (piece.ptr() as usize - src.ptr() as usize) as u64;
                pm.push(text.len() as u64 << 32 | so);
                text.push_str(piece);
                pm.push(text.len() as u64 << 32 | so + piece.len() as u64);
                text.push_str(" {} ");
            },
        );
        ord.truncate(0);
        hs.truncate(0);
        for i in i0..i1 {
            let span = a.at_const(p.idx().items.at(i).node).span;
            if span.start <= span.end && span.end as usize <= src.len() {
                ord.push(span.start as u64 << 32 | i as u64);
            }
            hs.push(fnv_mix(FNV_BASIS, at.get(&p.idx().items.at(i).node).map(|x: &u64| *x).unwrap_or(0)));
        }
        ord.sort();
        let mut lx = lex::Lexer::new(&mut text, "");
        toks.clear();
        lx.tokens = replace(&mut toks, Vector::<tok::Token>::new());
        lx.scan_tokens();
        let b = lx.bytes;
        let mut h = FNV_BASIS;
        let mut hh = FNV_BASIS;
        let mut k: usize = 0;
        let mut j: usize = 0;
        for q in 0..lx.tokens.len() {
            let t = lx.tokens[q];
            let sp9 = b.slice(t.start() as usize, t.end() as usize);
            h = fnv_cont(fnv_mix(h, t.kind() as u64), sp9);
            // The token's source offset: past its piece's start, or its block's for a block's braces.
            while k + 1 < pm.len() && (pm[k + 1] >> 32) as u32 <= t.start() {
                k += 1;
            }
            let o = if k % 2 == 0 {
                (pm[k] & 0xFFFFFFFF) as usize + (t.start() as usize - (pm[k] >> 32) as usize)
            } else {
                (pm[k] & 0xFFFFFFFF) as usize
            };
            while j < ord.len() && (ord[j] >> 32) as usize <= o {
                j += 1;
            }
            if j == 0 {
                hh = fnv_cont(fnv_mix(hh, t.kind() as u64), sp9);
                continue;
            }
            let last = (ord[j - 1] & 0xFFFFFFFF) as usize;
            let c = tok_owner(p, a, src, last, o);
            if c == loader::ITEM_NONE {
                continue;
            }
            let x = c as usize - i0;
            hs.set(x, fnv_cont(fnv_mix(hs[x], t.kind() as u64), sp9));
            if c as usize != last {
                continue;
            }
            // Items of one span (the extends one attribute generates) hold the same tokens.
            let sp0 = a.at_const(p.idx().items.at(last).node).span;
            let mut r = j - 1;
            while r > 0 {
                let y = (ord[r - 1] & 0xFFFFFFFF) as usize;
                let sp1 = a.at_const(p.idx().items.at(y).node).span;
                if sp1.start != sp0.start || sp1.end != sp0.end {
                    break;
                }
                hs.set(y - i0, fnv_cont(fnv_mix(hs[y - i0], t.kind() as u64), sp9));
                r -= 1;
            }
        }
        toks = lx.take_tokens();
        let th = if same {
            otok[m]
        } else {
            h
        };
        s.tok.set(m, th);
        s.mh.set(m, fnv_mix(s.kh[m], th));
        s.htok.set(m, hh);
        for i in i0..i1 {
            s.itok.set(i, hs[i - i0]);
        }
    }
}

// The item whose text holds source offset `o` of its module, `c` the last item whose text starts at or
// before it: `c`, or the extend that holds `c` where `o` is in neither the extend's members nor between its
// braces (`ext_inner`); ITEM_NONE between items.
fn tok_owner(p: &loader::Package, a: &Ast, src: str, c: usize, o: usize) loader::ItemId {
    let it = *p.idx().items.at(c);
    if o < a.at_const(it.node).span.end as usize {
        let (lo, hi) = ext_inner(p, a, src, c);
        return pick(o >= lo && o < hi, loader::ITEM_NONE, c as loader::ItemId);
    }
    if it.owner == loader::ITEM_NONE || o >= a.at_const(p.idx().items.at(it.owner as usize).node).span.end as usize {
        return loader::ITEM_NONE;
    }
    let (lo, hi) = ext_inner(p, a, src, it.owner as usize);
    return pick(o >= lo && o < hi, loader::ITEM_NONE, it.owner);
}

// `h` continued over the tokens of `text` (their kinds and spellings): a comment or a change of spacing
// leaves it as it is.
fn token_hash(h0: u64, text: &mut String, toks: &mut Vector<tok::Token>) u64 {
    let mut lx = lex::Lexer::new(text, "");
    toks.clear();
    lx.tokens = replace(toks, Vector::<tok::Token>::new());
    lx.scan_tokens();
    let mut h = h0;
    let b = lx.bytes;
    for i in 0..lx.tokens.len() {
        let t = lx.tokens[i];
        h = fnv_cont(fnv_mix(h, t.kind() as u64), b.slice(t.start() as usize, t.end() as usize));
    }
    *toks = lx.take_tokens();
    return h;
}

/// What a call of function `d` reads of it beyond its module's shape: its block's text when the Core IR
/// inliner may splice it (`ir::inline::InlineStore`), with its line for a feature clone, the capture facts
/// of the call (`ir::capture`), and its coroutine and cancellation marks. 0 when `d` is no function of the
/// package.
pub(package) fn dep_hash(p: &loader::Package, s: &Shapes, d: DefId) u64 {
    if d.module as usize >= p.modules.len() || !p.modules[d.module as usize].has_ast {
        return 0;
    }
    let a = p.module_ast_const(d.module);
    if Ast::in_body(d.node) || !a.valid(d.node) || a.at_const(d.node).kind != NodeKind::NODE_FUNCTION {
        return 0;
    }
    let sp = a.at_const(d.node).span;
    let src = p.modules[d.module as usize].source.as_str();
    let mut h = fnv_mix(FNV_BASIS, sid(p, d.module, d.node));
    // The declaration's text outside its block: a callee's module may lie outside the caller's closure.
    // A pinned body (generic, `const fn`, interface default) counts whole: no shape holds it.
    let mut bs: u64 = 0;
    let key = d.module as u64 << 32 | d.node as u64;
    if let Ok(i) = s.fns.binary_search(&key) {
        if Ast::in_body(a.ext(d.node).function.body) {
            bs = s.blk[i];
        }
    }
    let st = (bs >> 32) as usize;
    let en = (bs & 0xFFFFFFFF) as usize;
    let ist = p.inl_store as *const inl::InlineStore;
    let mut clone = false;
    let mut copied = false;
    if ist != null {
        let isr = unsafe &*ist;
        clone = isr.vec_body_ref(d).is_some();
        copied = clone || isr.keeps(d);
    }
    // A feature clone compiles the body with its own locations (an assertion's line, the debug rows): its
    // line counts. A splice spells none: its statements take the call's (`ir::inline`).
    if clone {
        h = fnv_mix(h, line_at(p, d.module as usize, sp.start));
    }
    if bs != 0 && sp.start as usize <= st && en <= sp.end as usize && sp.end as usize <= src.len() {
        h = fnv_mix(h, canon_fn_hash(p, d.module, d.node, copied));
    } else if sp.end as usize <= src.len() {
        h = fnv_mix(h, canon_fn_hash(p, d.module, d.node, true));
    }
    let cs = p.cap_store as *const cap::CaptureStore;
    if cs != null {
        h = fnv_mix(h, (unsafe &*cs).summary(p, d));
    }
    // What the evaluations computed for its module's declarations, and for a copy what those inside its
    // body ran: the copy holds their values.
    let n = p.modules.len();
    if s.ceh.len() == 2 * n + 1 {
        h = fnv_mix(h, s.ceh[n + 1 + d.module as usize]);
    }
    if copied {
        if let Some(b) = s.beh.get(&key) {
            h = fnv_mix(h, *b);
        }
    }
    // The bounds checks the prover proved in it: an inlined copy drops them too.
    if let Some(f) = p.prove_fd.get(&key) {
        h = fnv_mix(h, *f);
    }
    let marks = p.co_on(d.module, sp) as u64 | p.co_inst_on(d.module, sp) as u64 << 1 | p.cancel_on(d.module, sp) as u64 << 2;
    return fnv_mix(h, marks) | 1;
}

/// Fold `p`'s coroutine and cancellation reachability into hash `h0`. It is package-wide: a launched
/// body in one module decides the safepoints and cancellation probes emitted in modules it never
/// imports. The language server reads it to see whether a solve changed the answer.
pub(package) const fn reach_fold(h0: u64, p: &loader::Package) u64 {
    let mut h = h0;
    let mut reach = p.co_state as u64 | p.cancel_state as u64 << 8;
    if p.cancel_used {
        reach = reach | 1u64 << 16;
    }
    if p.cancel_fnv {
        reach = reach | 1u64 << 17;
    }
    h = fnv_mix(h, reach);
    h = fnv_mix(h, p.cancel_fnv_mask);
    for i in 0..p.co_spans.len() {
        let row = p.co_spans.at(i);
        h = fnv_mix(h, row.len() as u64);
        for k in 0..row.len() {
            h = fnv_mix(h, *row.at(k));
        }
    }
    for i in 0..p.co_inst.len() {
        let row = p.co_inst.at(i);
        h = fnv_mix(h, row.len() as u64);
        for k in 0..row.len() {
            h = fnv_mix(h, *row.at(k));
        }
    }
    for i in 0..p.cancel_marks.len() {
        let marks = p.cancel_marks.at(i);
        h = fnv_mix(h, marks.len() as u64);
        // Order-independent fold: the set's iteration order is not part of the key.
        let mut acc: u64 = 0;
        let mut it = marks.iter();
        loop {
            switch it.next() {
                Some(e) => {
                    acc = acc ^ fnv_mix(FNV_BASIS, *e);
                },
                _ => {
                    break;
                },
            }
        }
        h = fnv_mix(h, acc);
    }
    return h;
}

// Per-module fingerprint: the module's source and coroutine and cancellation rows, the shapes of the
// other modules of its transitive import closure (prelude included), the types of that closure that keep
// their declared order (`Package::c_shaped`: a signature in a module outside the closure can mark one),
// the module's own identity, and its prelude-live bit. Everything package-shaped lives in the header; what
// a module reads of the bodies it calls, its section's dependencies (`dep_hash`). The closure is a bit
// set: clearing and reading it in module order costs a word per 64 modules. Into `sk`, per module, the
// shapes of its closure, its own included (`reach_mix`).
fn keys_compute(
    p: &loader::Package,
    sh: &Shapes,
    live: *const bool,
    keys: &mut Vector<u64>,
    sk: &mut Vector<u64>,
    mk: &mut Vector<u64>,
    lite: &mut Vector<u64>,
) {
    let n = p.modules.len();
    let ni = p.idx().items.len();
    assert(p.sched.final_edges && p.sched.shp_off.len() == ni + 1, "the item edges precede the keys");
    let mut own = Vector::<u64>::new();
    let mut shp = Vector::<u64>::new();
    let mut pre = Vector::<u32>::new();
    // A module counts with what the evaluations ran and computed for it (`ce_sites`); an importer with the
    // part outside its function bodies, and with its head; a prelude module whole.
    for i in 0..n {
        let o = fnv_mix(fnv_mix(p.modules[i].src_id, rows_hash(p, i)), sh.ceh[i]);
        own.push(o);
        if p.modules[i].prelude {
            shp.push(fnv_mix(sh.mh[i], sh.ceh[n + 1 + i]));
            pre.push(i as u32);
        } else {
            shp.push(fnv_mix(fnv_mix(sh.htok[i], sh.ceh[n + 1 + i]), p.modules[i].has_ast as u64));
        }
    }
    // Order-free: the set's iteration order is not part of the key.
    let mut it = p.c_shaped.iter();
    while let Some(k) = it.next() {
        let i = (*k >> 32) as usize;
        let c = fnv_mix(FNV_BASIS, sid(p, i as ModuleId, (*k & 0xFFFFFFFF) as NodeId));
        own.set(i, own[i] ^ c);
        shp.set(i, shp[i] ^ c);
    }
    // What another module reads of an item: its name key, its text's tokens with its attributes, the
    // values the evaluations computed for it, and its module's head and declarations' evaluations (`shp`).
    // No node id: the sections name another module's nodes by name key and offset (`dref`), so an item
    // added or removed elsewhere in its module changes none of its readers' keys.
    let ish = lite;
    ish.reserve(ni);
    for i in 0..ni {
        let x = *p.idx().items.at(i);
        let h = fnv_mix(fnv_mix(p.sched.skey[i], sh.itok[i]), sh.cv.get(&(i as u32)).map(|v: &u64| *v).unwrap_or(0));
        ish.push(fnv_mix(h, shp[x.module as usize]));
    }
    // Per item, that and what it reaches through its declaration (`shp_edges`), closed: over the
    // components of that graph, dependencies first, each component's items and its dependencies' hashes
    // in order, so a change anywhere below an item changes its hash.
    let mut comp = Vector::<u32>::new();
    let nc = gitems::condense(ni, &p.sched.shp_off, &p.sched.shp_edges, &mut comp);
    // The items by component, ascending in each (a counting sort: the components are dense).
    let mut cat = Vector::<u32>::new();
    cat.resize_default(nc + 1);
    for i in 0..ni {
        cat[comp[i] as usize + 1] += 1;
    }
    for c in 0..nc {
        cat[c + 1] += cat[c];
    }
    let mut cof = Vector::<u32>::new();
    cof.resize_default(ni);
    let mut fill = cat.clone();
    for i in 0..ni {
        let c = comp[i] as usize;
        cof[fill[c] as usize] = i as u32;
        fill[c] += 1;
    }
    // Each set of dependencies counts each component once (`seen`, stamped with its owner's stamp: a
    // component's is 1 + its index, an item's 1 + nc + its index) and in no order (a sum of mixed hashes).
    let mut seen = Vector::<u32>::new();
    seen.resize_default(nc);
    let mut hc = Vector::<u64>::new();
    hc.resize_default(nc);
    for c in 0..nc {
        let mut h = FNV_BASIS;
        let mut ds = 0u64;
        for q in cat[c] as usize..cat[c + 1] as usize {
            let i = cof[q] as usize;
            h = fnv_mix(h, ish[i]);
            for e in p.sched.shp_off[i] as usize..p.sched.shp_off[i + 1] as usize {
                let d = comp[p.sched.shp_edges[e] as usize] as usize;
                if d != c && seen[d] != c as u32 + 1 {
                    seen[d] = c as u32 + 1;
                    ds = ds.wrapping_add(fnv_mix(FNV_BASIS, hc[d]));
                }
            }
        }
        hc.set(c, fnv_mix(h, ds));
    }
    // Per item, what its code reads: the closed hashes of the items its edges name (`fin_edges`, the
    // schedule's `pre_edges` with each type's extends) and its own, each once.
    let mut ri = Vector::<u64>::with_capacity(ni);
    for i in 0..ni {
        let st = (nc + 1 + i) as u32;
        let own_c = comp[i] as usize;
        seen[own_c] = st;
        let mut ds = fnv_mix(FNV_BASIS, hc[own_c]);
        for e in p.sched.fin_off[i] as usize..p.sched.fin_off[i + 1] as usize {
            let d = comp[p.sched.fin_edges[e] as usize] as usize;
            if seen[d] != st {
                seen[d] = st;
                ds = ds.wrapping_add(fnv_mix(FNV_BASIS, hc[d]));
            }
        }
        for e in p.sched.pre_off[i] as usize..p.sched.pre_off[i + 1] as usize {
            let d = comp[p.sched.pre_edges[e] as usize] as usize;
            if seen[d] != st {
                seen[d] = st;
                ds = ds.wrapping_add(fnv_mix(FNV_BASIS, hc[d]));
            }
        }
        ri.push(ds);
    }
    for m in 0..n {
        let mut h = FNV_BASIS;
        h = fnv_mix(h, m as u64);
        h = fnv_cont(h, &p.modules[m].path);
        h = fnv_mix(h, own[m]);
        let mut s = FNV_BASIS;
        for k in 0..pre.len() {
            let i = pre[k] as usize;
            if i != m {
                s = fnv_mix(fnv_mix(s, i as u64), shp[i]);
            }
        }
        for i in p.idx().mod_items[m] as usize..p.idx().mod_items[m + 1] as usize {
            s = fnv_mix(s, ri[i]);
        }
        h = fnv_mix(h, s);
        if live != null && (p.modules[m].prelude || p.prelude_dep(m)) {
            h = fnv_mix(
                h,
                if unsafe live[m] {
                    0x1Eu64
                } else {
                    0xDEADu64
                },
            );
        }
        // What the evaluations whose site is not known ran: any module may read their values.
        keys.push(fnv_mix(h, sh.ceh[n]));
        mk.push(fnv_mix(s, sh.ceh[m]));
    }
    // A copy of one of its bodies holds what the evaluations of the body computed (`ce_sites`).
    for i in 0..ni {
        sk.push(fnv_mix(ri[i], sh.ceh[p.idx().items.at(i).module as usize]));
    }
}

// Per method name (its FNV, as `mbe::Mangler::find_method` logs it), the extends with a method of that
// name, in module and declaration order, each by its module and name key, with the method's text outside
// its body (`Shapes.itok`): a lookup by name over every module's extends (`find_method`) picks the first
// that applies, so a method added, removed, renamed or given another signature anywhere changes what the
// sections that looked its name up read, and only those.
// The conformances to each interface name likewise, for the sections that asked for an interface's one
// conformance (`CEmit::sole_slot`).
fn method_surface(p: &loader::Package, sh: &Shapes) Map<u64, u64> {
    let mut out = Map::<u64, u64>::new();
    for i in 0..p.idx().items.len() {
        let it = *p.idx().items.at(i);
        if it.kind != loader::ItemKind::IK_METHOD as u8 || it.owner == loader::ITEM_NONE {
            continue;
        }
        let src = p.modules[it.module as usize].source.as_str();
        if (it.start + it.len) as usize > src.len() {
            continue;
        }
        let nh = fnv(src.slice(it.start as usize, (it.start + it.len) as usize));
        let h = out.get(&nh).map(|x: &u64| *x).unwrap_or(FNV_BASIS);
        out.insert(nh, fnv_mix(fnv_mix(fnv_mix(h, it.module), p.sched.skey[it.owner as usize]), sh.itok[i]));
    }
    // Per interface name (`mbe::conf_key`), the extends conforming to an interface of that name, in
    // package order, the same way: what `CEmit::sole_conformer` reads.
    for i in 0..p.idx().items.len() {
        let it = *p.idx().items.at(i);
        if it.kind != loader::ItemKind::IK_EXTEND as u8 {
            continue;
        }
        let d = p.ext_iface(it.module as u64 << 32 | it.node as u64);
        if d.node == NODE_NONE {
            continue;
        }
        let k = mbe::conf_key(p, d);
        let h = out.get(&k).map(|x: &u64| *x).unwrap_or(FNV_BASIS);
        out.insert(k, fnv_mix(fnv_mix(fnv_mix(h, it.module), p.sched.skey[i]), sh.itok[i]));
    }
    return out;
}

// What the code of the item owning node `node` of module `m` reads (`keys_compute`'s `sk`), its module's
// (`mk`) for a node no item owns.
// A reach unit's declaration `d` (`module << 32 | node`): its text (`body_hash`), what its item reads
// (`ItemSched.skey` keyed `sk`, else its module's `mk`), its stable identity (`sid`) and its line.
fn unit_hash(p: &loader::Package, sk: &Vector<u64>, mk: &Vector<u64>, d: u64) u64 {
    let m = (d >> 32 & 0xFFFF) as usize;
    let node = (d & 0xFFFFFFFF) as NodeId;
    let (it, off) = gitems::stable_ref(p, m as ModuleId, node);
    let s = sid_of(p, m as ModuleId, node, it, off);
    let rd = if it == loader::ITEM_NONE {
        mk[m]
    } else {
        sk[it as usize]
    };
    return fnv_mix(fnv_mix(body_hash_sid(p, d, s), rd), s ^ decl_line(p, d) << 40);
}

// Node `node` of module `m` as a key reads it: its owner item's name key and its offset there
// (`gitems::stable_ref`), which an item added or removed elsewhere in the module leaves as they are; its
// id when no item owns it.
fn sid(p: &loader::Package, m: ModuleId, node: NodeId) u64 {
    let (it, off) = gitems::stable_ref(p, m, node);
    return sid_of(p, m, node, it, off);
}

// `sid` of node `node` of module `m` from its `gitems::stable_ref`, `(it, off)`.
const fn sid_of(p: &loader::Package, m: ModuleId, node: NodeId, it: loader::ItemId, off: u32) u64 {
    if it == loader::ITEM_NONE {
        let mh = if m as usize < p.modules.len() {
            fnv_cont(FNV_BASIS, &p.modules.at(m as usize).path)
        } else {
            m as u64
        };
        return fnv_mix(mh, node) & ~(1u64 << 63);
    }
    return fnv_mix(p.sched.skey[it as usize], off) | 1u64 << 63;
}

// `reach_mix`'s units per chunk of `unit_chunk`.
const UNIT_CHUNK: usize = 1024;

// The tables `unit_chunk` reads, and the contents it writes, one slot per unit.
struct UnitCtx {
    p: *const loader::Package,
    g: *const ig::InstGraph,
    sk: *const Vector<u64>,
    mk: *const Vector<u64>,
    content: *mut u64,
}

// The contents of the units of chunk `c` (`reach_mix`): each chunk writes its own slots.
fn unit_chunk(ctx: *mut void, c: usize) {
    let x = unsafe &*(ctx as *const UnitCtx);
    let p = unsafe &*x.p;
    let g = unsafe &*x.g;
    let sk = unsafe &*x.sk;
    let mk = unsafe &*x.mk;
    let keys = g.units();
    for u in c * UNIT_CHUNK..(c * UNIT_CHUNK + UNIT_CHUNK).min(keys.len()) {
        let k = keys[u];
        let kind = k >> 61;
        // The declaration's identity and line too: a closure or a pinned body's node past the declarations
        // has no text of its own here, its name key and offset spell symbols (`closure_s<key>_<offset>`),
        // and its line the locations an inlined copy spells.
        let h = if kind == ig::UK_FN || kind == ig::UK_TY || kind == ig::UK_CALL {
            fnv_mix(unit_hash(p, sk, mk, k & 0x1FFFFFFFFFFFFFFFu64), kind)
        } else if kind == ig::UK_REC && k as usize < g.recs.len() {
            let r = g.recs.at(k as usize);
            fnv_mix(unit_hash(p, sk, mk, r.def.module as u64 << 32 | r.def.node as u64), r.args_len)
        } else {
            kind
        };
        unsafe x.content[u] = h;
    }
}

// What each module's code in a build whose LIR optimizer runs reads of the program beyond its closure's
// shapes: that optimizer inlines bodies across modules and infers each function's effects from its
// callees. Per module, the hashes of what its functions reach (`InstGraph::reach_hashes`), with what every
// module's code reaches implicitly (`roots` outside the project: the runtime's functions, the methods
// the emitter's fixed text calls). A function, a spliced call and an aggregate's declaration count by
// their text (`body_hash`) and the shapes of their module's closure (`sk`), a record by its declaration's.
fn reach_mix(p: &loader::Package, g: &ig::InstGraph, roots: &Vector<DefId>, sk: &Vector<u64>, mk: &Vector<u64>) Vector<
    u64
> {
    let n = p.modules.len();
    let keys = g.units();
    let mut content = Vector::<u64>::new();
    content.resize_default(keys.len());
    let mut x = UnitCtx { p: p, g: g, sk: sk, mk: mk, content: content.as_mut_ptr() };
    par::chunks((keys.len() + UNIT_CHUNK - 1) / UNIT_CHUNK, p.jobs, unit_chunk, (&mut x) as *mut UnitCtx);
    let rh = g.reach_hashes(&content);
    let mut implicit = Set::<u64>::new();
    for i in 0..roots.len() {
        let d = roots[i];
        if d.module as usize < n && p.modules[d.module as usize].pkg != loader::PKG_PROJECT {
            implicit.insert(ig::UK_FN << 61 | d.module as u64 << 32 | d.node as u64);
        }
    }
    let mut imp = FNV_BASIS;
    let mut ih = Vector::<u64>::new();
    for u in 0..keys.len() {
        if implicit.contains(&keys[u]) {
            ih.push(rh[u]);
        }
    }
    ih.sort();
    for i in 0..ih.len() {
        imp = fnv_mix(imp, ih[i]);
    }
    let mut out = Vector::<u64>::with_capacity(n);
    for _ in 0..n {
        out.push(imp);
    }
    // A module's functions in any order: the sum is order-free.
    for u in 0..keys.len() {
        let k = keys[u];
        if k >> 61 == ig::UK_FN {
            let m = (k >> 32 & 0xFFFF) as usize;
            if m < n {
                out.set(m, out[m].wrapping_add(fnv_mix(FNV_BASIS, rh[u])));
            }
        }
    }
    return out;
}

/// The next image's temporary file (`tmp_of` its path), opened with `out`, the image's sections, written
/// into it; every module's held record follows in module order (`held_head` and the record, or
/// `held_old`), then `Writer::finish`. None when it does not open.
pub(package) fn image_begin(t: &mut Tuc) Option<Writer> {
    let tmp = tmp_of(&t.path);
    let f = stdio::fopen(&tmp, "wb");
    if f == null {
        return None;
    }
    let mut w = Writer::to_file(f);
    w.bytes(t.out.as_str().ptr(), t.out.len());
    t.out = String::new();
    return Some(w);
}

// The 0-based line of byte `off` of module `m` (`Package.lines`, which every emitting build fills).
fn line_at(p: &loader::Package, m: usize, off: u32) u64 {
    if m >= p.lines.len() {
        return 0;
    }
    let ls = &p.lines[m];
    return switch ls.binary_search(&off) {
        Ok(i) => i as u64,
        Err(i) => i as u64 - pick(i > 0, 1, 0),
    };
}

// The line declaration `d` (`module << 32 | node`) starts on, 0 for a body-arena node or none.
fn decl_line(p: &loader::Package, d: u64) u64 {
    let m = (d >> 32) as usize;
    let node = (d & 0xFFFFFFFF) as NodeId;
    if m >= p.modules.len() || !p.modules[m].has_ast || Ast::in_body(node) {
        return 0;
    }
    let a = p.module_ast_const(m as ModuleId);
    if !a.valid(node) {
        return 0;
    }
    return line_at(p, m, a.at_const(node).span.start);
}

/// Per module, the hash of the functions the evaluations so far ran for it (`Package.ce_reads` by site,
/// `Package.ce_breads` by the function whose body they evaluated), each with its text (`body_hash`), and of
/// the values they computed for its constant items (`Package.ce_vals`): a constant counts by its value, not
/// by what computing it ran; in slot `n` the hash of the functions whose site is not known; in slot
/// `n + 1 + m` module `m`'s hash without the evaluations inside its functions' bodies, whose values reach
/// those functions' code alone (`body_evals`): what an importer reads of the module (`keys_compute`). Each
/// set of functions counts closed over what the evaluations inside their bodies ran (`ce_close`). The type
/// check's evaluations are complete before the proofs and the emission read them; a value one of them
/// computed for a module reaches only that module's code and declarations, which the modules of its
/// importers' closures read (the values the emission's constants pass computes go to the instance data,
/// which every build renders again).
pub(package) fn ce_sites(p: &loader::Package) Vector<u64> {
    let n = p.modules.len();
    let br = ce_pairs(p.ce_breads.get_ref());
    let mut ce = p.ce_reads.get_ref().clone();
    ce.sort();
    ce.dedup();
    let mut out = Vector::<u64>::with_capacity(2 * n + 1);
    for _ in 0..2 * n + 1 {
        out.push(0);
    }
    // The entries sort by site, then the pairs by function: each module's ranges in turn.
    let mut i: usize = 0;
    let mut b: usize = 0;
    let mut set = Vector::<u64>::new();
    for s in 0..n + 1 {
        set.truncate(0);
        while i < ce.len() && ((ce[i] >> 48) as usize == s || s == n && (ce[i] >> 48) as usize >= n) {
            set.push(ce[i] & 0xFFFFFFFFFFFFu64);
            i += 1;
        }
        if s < n {
            let mut decl = set.clone();
            ce_close(&br, &mut decl);
            out.set(n + 1 + s, set_hash(p, &decl));
            while b < br.len() && (br[b].key >> 32) as usize == s {
                set.push(br[b].h);
                b += 1;
            }
        }
        ce_close(&br, &mut set);
        out.set(s, set_hash(p, &set));
    }
    let cv = ce_pairs(p.ce_vals.get_ref());
    for k in 0..cv.len() {
        let m = (cv[k].key >> 32) as usize;
        if m < n {
            // An importer reads the value through the constant's item (`Shapes.cv`).
            out.set(
                m,
                fnv_mix(
                    fnv_mix(
                        fnv_mix(pick(out[m] == 0, FNV_BASIS, out[m]), 0x5641),
                        sid(p, m as ModuleId, (cv[k].key & 0xFFFFFFFF) as NodeId),
                    ),
                    cv[k].h,
                ),
            );
        }
    }
    return out;
}

/// Per module, the hash of the constant item values computed for it (`Package.ce_vals`),
/// independent of module numbering; 0 for none.
pub(package) fn ce_mod_vals(p: &loader::Package) Vector<u64> {
    let n = p.modules.len();
    let mut out = Vector::<u64>::with_capacity(n);
    out.resize_default(n);
    let cv = ce_pairs(p.ce_vals.get_ref());
    for k in 0..cv.len() {
        let m = (cv[k].key >> 32) as usize;
        if m < n {
            let entry = fnv_mix(
                fnv_mix(fnv_mix(FNV_BASIS, 0x5641), sid(p, m as ModuleId, (cv[k].key & 0xFFFFFFFF) as NodeId)),
                cv[k].h,
            );
            out.set(m, out[m].wrapping_add(entry));
        }
    }
    return out;
}

/// Per function (`module << 32 | node`), the hash of the functions the evaluations inside its body ran
/// (`Package.ce_breads`), closed (`ce_close`), each with its text (`body_hash`): what a copy of its body
/// holds of them (`dep_hash`).
pub(package) fn body_evals(p: &loader::Package) Map<u64, u64> {
    let br = ce_pairs(p.ce_breads.get_ref());
    let mut out = Map::<u64, u64>::new();
    let mut set = Vector::<u64>::new();
    let mut i: usize = 0;
    while i < br.len() {
        let o = br[i].key;
        set.truncate(0);
        while i < br.len() && br[i].key == o {
            set.push(br[i].h);
            i += 1;
        }
        ce_close(&br, &mut set);
        out.insert(o, set_hash(p, &set));
    }
    return out;
}

// Close `set` over the functions the evaluations inside each member's body ran (`br`, sorted by function),
// then sort it. A run of a body the borrow pass lowered holds the values its folds computed, where a body
// the evaluator lowers runs the same functions itself: either way the set comes out the same.
fn ce_close(br: &Vector<CeVal>, set: &mut Vector<u64>) {
    let mut seen = Set::<u64>::new();
    let mut w: usize = 0;
    for k in 0..set.len() {
        if !seen.contains(&set[k]) {
            seen.insert(set[k]);
            set.set(w, set[k]);
            w += 1;
        }
    }
    set.truncate(w);
    let mut q: usize = 0;
    while q < set.len() {
        let f = set[q];
        q += 1;
        // The first pair of `f` (binary search over the sorted functions).
        let mut lo: usize = 0;
        let mut hi = br.len();
        while lo < hi {
            let mid = (lo + hi) / 2;
            if br[mid].key < f {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        while lo < br.len() && br[lo].key == f {
            if !seen.contains(&br[lo].h) {
                seen.insert(br[lo].h);
                set.push(br[lo].h);
            }
            lo += 1;
        }
    }
    set.sort();
}

// The hash of the functions of `set`, each with its text (`body_hash`), independent of module numbering;
// 0 for none.
fn set_hash(p: &loader::Package, set: &Vector<u64>) u64 {
    if set.len() == 0 {
        return 0;
    }
    let mut hs = Vector::<u64>::with_capacity(set.len());
    for k in 0..set.len() {
        let s = sid(p, (set[k] >> 32 & 0xFFFF) as ModuleId, (set[k] & 0xFFFFFFFF) as NodeId);
        hs.push(fnv_mix(fnv_mix(FNV_BASIS, s), body_hash(p, set[k])));
    }
    hs.sort();
    let mut h = FNV_BASIS;
    for k in 0..hs.len() {
        h = fnv_mix(h, hs[k]);
    }
    return h;
}

// The pairs of `v` (`Package.ce_vals`, `ce_breads`), sorted, each once.
fn ce_pairs(v: &Vector<u64>) Vector<CeVal> {
    let mut cv = Vector::<CeVal>::with_capacity(v.len() / 2);
    for i in 0..v.len() / 2 {
        cv.push(CeVal { key: v[2 * i], h: v[2 * i + 1] });
    }
    cv.sort_by(
        |x: &CeVal, y: &CeVal| {
            if x.key != y.key {
                return pick(x.key < y.key, -1, 1);
            }
            return pick(x.h < y.h, -1, pick(x.h > y.h, 1, 0));
        },
    );
    let mut w: usize = 0;
    for i in 0..cv.len() {
        if i == 0 || cv[i].key != cv[w - 1].key || cv[i].h != cv[w - 1].h {
            cv.set(w, cv[i]);
            w += 1;
        }
    }
    cv.truncate(w);
    return cv;
}

// A pair of `Package.ce_vals` (a constant item and its value's hash) or `ce_breads` (a function and a
// function the evaluations inside its body ran).
struct CeVal {
    key: u64,
    h: u64,
}

/// The hash of function `key`'s (`module << 32 | node`) whole text with its module's path, or of the whole
/// module's source for NODE_NONE (a closure's function); 0 when the package has no such function.
pub(package) fn body_hash(p: &loader::Package, key: u64) u64 {
    let m = (key >> 32) as usize;
    let node = (key & 0xFFFFFFFF) as NodeId;
    if m >= p.modules.len() || !p.modules[m].has_ast {
        return 0;
    }
    return body_hash_sid(
        p,
        key,
        if node == NODE_NONE {
            0
        } else {
            sid(p, m as ModuleId, node)
        },
    );
}

// `body_hash` of function `key` with its `sid` `s` (0 for NODE_NONE).
fn body_hash_sid(p: &loader::Package, key: u64, s: u64) u64 {
    let m = (key >> 32) as usize;
    let node = (key & 0xFFFFFFFF) as NodeId;
    if m >= p.modules.len() || !p.modules[m].has_ast {
        return 0;
    }
    let src = p.modules[m].source.as_str();
    let h = fnv_cont(fnv_mix(FNV_BASIS, s), &p.modules[m].path);
    if node == NODE_NONE {
        return fnv_mix(h, canon_module_hash(p, m as ModuleId)) | 1;
    }
    let a = p.module_ast_const(m as ModuleId);
    if Ast::in_body(node) || !a.valid(node) || a.at_const(node).kind != NodeKind::NODE_FUNCTION {
        return 0;
    }
    let sp = a.at_const(node).span;
    if sp.end as usize > src.len() {
        return 0;
    }
    return fnv_mix(h, canon_fn_hash(p, m as ModuleId, node, true)) | 1;
}

/// Into `w`, module `m`'s held record header: the module's key, native key `nat` and the record's length
/// `len`, padded so that the record starts at a multiple of 16 bytes.
pub(package) fn held_head(t: &Tuc, w: &mut Writer, m: usize, nat: u64, len: usize) {
    let mut h = String::with_capacity(HELD_HEAD + 15);
    w64(&mut h, t.keys[m]);
    w64(&mut h, nat);
    w32(&mut h, len as u32);
    while (w.len() + h.len()) % 16 != 0 {
        h.push_byte(0);
    }
    w.bytes(h.as_str().ptr(), h.len());
}

/// Into `w`, module `m`'s held record when the module replays (the previous image's, under native key
/// `nat`), else none, with its header.
pub(package) fn held_old(t: &Tuc, w: &mut Writer, m: usize, nat: u64) {
    let rec = if t.hit[m] {
        held_of(t, m, nat)
    } else {
        ""
    };
    held_head(t, w, m, nat, rec.len());
    w.bytes(rec.ptr(), rec.len());
}

// A held record's header: the module's key, its native key and the record's length.
const HELD_HEAD: usize = 20;

/// Module `m`'s held record in the previous image under native key `nat` (low two bits aside); empty
/// when there is none.
pub(package) const fn held_of(t: &Tuc, m: usize, nat: u64) str {
    if t.hlen.len() <= m || t.hlen[m] == 0 || (t.hnat[m] & ~3u64) != (nat & ~3u64) {
        return "";
    }
    return t.hraw.as_str().slice(t.hoff[m] as usize, (t.hoff[m] + t.hlen[m]) as usize);
}

/// Open the cache for this build: compute every live module's key, load the previous image from
/// `gen_root`, mark the modules whose sections still match, and reserve `est` bytes for the next image.
/// Off when SC_NO_TU_CACHE is set, which also removes an existing image.
pub(package) fn tuc_setup(
    p: &loader::Package,
    sh: Shapes,
    live: *const bool,
    salt: &Vector<u64>,
    target: i32,
    gen_root: str,
    est: usize,
    g: &ig::InstGraph,
    roots: &Vector<DefId>,
) Tuc {
    let mut t = Tuc { sh: sh, tt: tt_new() };
    let n = p.modules.len();
    t.hit.resize_default(n);
    t.soff.resize_default(n);
    t.slen.resize_default(n);
    t.doff.resize_default(n);
    t.hoff.resize_default(n);
    t.hlen.resize_default(n);
    t.hnat.resize_default(n);
    if !cacheable(p, gen_root) {
        return t;
    }
    if stdlib::getenv("SC_NO_TU_CACHE") != null {
        // Remove the image an earlier cached build left: prune_orphans keeps every non-C file, so
        // the tree would otherwise hold a cache this build did not produce.
        let mut old = String::from_str(gen_root);
        old.push_str("/.tu_cache");
        let _ = fs::unlink(&old);
        old.truncate(gen_root.len());
        old.push_str("/.opt_cache");
        oc::remove(&old);
        return t;
    }
    t.hdr = header_hash(p, target);
    if t.hdr == 0 {
        return t;
    }
    t.path.push_str(gen_root);
    t.path.push_str("/.tu_cache");
    t.opt.push_str(gen_root);
    t.opt.push_str("/.opt_cache");
    // Remove temp files a stopped build left behind (the build holds the tree lock).
    if let Ok(mut d) = fs::read_dir(gen_root) {
        let mut stale = Vector::<String>::new();
        while let Some(Ok(e)) = d.next() {
            if e.name.starts_with(".tu_cache.") && e.name.ends_with(".tmp") {
                stale.push(format("{}/{}", gen_root, e.name));
            }
        }
        for q in 0..stale.len() {
            let _ = fs::unlink(&stale[q]);
        }
    }
    t.raw = (switch loader::read_file(&t.path) {
        Some(s) => s,
        None => String::new(),
    });
    let mut r = Rd { sp: ast::str_bytes(&t.raw), at: 0, end: t.raw.len(), ok: true };
    // A stale image (another header) misses every module; the new image still gets written.
    let same = t.raw.len() != 0 && r.r32() == TUC_MAGIC && r.r32() == TUC_VER && r.r64() == t.hdr && r.r32() as usize == n;
    let mut oraw = Vector::<u64>::new();
    let mut otok = Vector::<u64>::new();
    let mut oit = Vector::<u64>::new();
    let mut ooff = Vector::<u32>::with_capacity(n + 1);
    if same {
        for _ in 0..n {
            oraw.push(r.r64());
            otok.push(r.r64());
        }
        // Per module, its items' and its head's token hashes (`item_toks`).
        for _ in 0..n {
            let c = r.r32() as usize;
            if !r.ok || c as u64 * 8 > (r.end - r.at) as u64 {
                r.ok = false;
                break;
            }
            ooff.push(oit.len() as u32);
            for _ in 0..c {
                oit.push(r.r64());
            }
        }
        ooff.push(oit.len() as u32);
    }
    if !r.ok || ooff.len() != n + 1 {
        oraw.truncate(0);
        ooff.truncate(0);
    }
    item_toks(p, &mut t.sh, &oraw, &otok, &oit, &ooff);
    let mut sk = Vector::<u64>::new();
    let mut mk = Vector::<u64>::with_capacity(n);
    t.sh.ceh = ce_sites(p);
    t.sh.beh = body_evals(p);
    let cv = ce_pairs(p.ce_vals.get_ref());
    for k in 0..cv.len() {
        let it = p.item_of((cv[k].key >> 32) as ModuleId, (cv[k].key & 0xFFFFFFFF) as NodeId);
        if it != loader::ITEM_NONE {
            let v = t.sh.cv.get(&it).map(|x: &u64| *x).unwrap_or(FNV_BASIS);
            t.sh.cv.insert(it, fnv_mix(v, cv[k].h));
        }
    }
    t.msurf = method_surface(p, &t.sh);
    let mut lite = Vector::<u64>::new();
    keys_compute(p, &t.sh, live, &mut t.keys, &mut sk, &mut mk, &mut lite);
    // What the declaration tables read (`dref`, `Rd::read_table`).
    for i in 0..lite.len() {
        t.items.insert(fnv_mix(p.sched.skey[i], p.idx().items.at(i).module), i as u32);
    }
    t.tt.lite = lite;
    t.tt.kh = t.sh.kh.clone();
    if p.native && p.lir_opt {
        let rx = reach_mix(p, g, roots, &sk, &mk);
        for m in 0..n {
            t.keys.set(m, fnv_mix(t.keys[m], rx[m]));
        }
    }
    // The functions the seed pass emits per module (`salt`): a section holds the chunks of its own set;
    // and the bounds checks the prover proved in its bodies (`Package.prove_fd`), which their code drops.
    let mut fd = Vector::<u64>::new();
    fd.resize_default(n);
    for (k, h) in p.prove_fd.iter() {
        let m = (*k >> 32) as usize;
        if m < n {
            fd[m] = fd[m].wrapping_add(*h);
        }
    }
    for m in 0..n {
        t.keys.set(m, fnv_mix(fnv_mix(t.keys[m], salt[m]), fd[m]));
    }
    // Modules calling `Reflect::annotated` / `Reflect::annotated_fns` depend on the package-wide
    // set of top-level custom-attributed items across all modules.
    let mut has_ann_q = false;
    for m in 0..n {
        if p.modules[m].has_ast && p.modules[m].ast.get_ref().annotated_queries.len() != 0 {
            has_ann_q = true;
            break;
        }
    }
    if has_ann_q {
        let mut ad = ann_pkg_digest(p);
        for dm in 0..n {
            if p.modules[dm].has_ast && p.modules[dm].ast.get_ref().custom_attrs.len() != 0 {
                ad = fnv_mix(ad, t.sh.tok[dm]);
            }
        }
        for m in 0..n {
            if p.modules[m].has_ast && p.modules[m].ast.get_ref().annotated_queries.len() != 0 {
                t.keys.set(m, fnv_mix(t.keys[m], ad));
            }
        }
    }
    t.on = true;
    // The next image starts now: each module's text hashes (`Shapes.raw`, `tok`), then the sections in
    // module order as the seed loop runs.
    t.out.reserve(est);
    w32(&mut t.out, TUC_MAGIC);
    w32(&mut t.out, TUC_VER);
    w64(&mut t.out, t.hdr);
    w32(&mut t.out, n as u32);
    for m in 0..n {
        w64(&mut t.out, t.sh.raw[m]);
        w64(&mut t.out, t.sh.tok[m]);
    }
    for m in 0..n {
        let i0 = p.idx().mod_items[m] as usize;
        let i1 = p.idx().mod_items[m + 1] as usize;
        w32(&mut t.out, (i1 - i0 + 1) as u32);
        for i in i0..i1 {
            w64(&mut t.out, t.sh.itok[i]);
        }
        w64(&mut t.out, t.sh.htok[m]);
    }
    if !same || !r.ok {
        return t;
    }
    for m in 0..n {
        let key = r.r64();
        let ln = r.r32() as u64;
        if !r.ok || r.at as u64 + ln > r.end as u64 {
            return t;
        }
        let end = r.at + ln as usize;
        t.doff.set(m, r.at as u64);
        // The section's dependencies: each callee's `DefId` and its `dep_hash` when the section was made.
        if ln != 0 && ln < 4 {
            return t;
        }
        let mut same = key == t.keys[m] && ln != 0;
        let nd = if ln == 0 {
            0usize
        } else {
            r.r32() as usize
        };
        if !r.ok || nd as u64 * 24 > (end - r.at) as u64 {
            return t;
        }
        for _ in 0..nd {
            let dm = r.r32();
            let dk = r.r64();
            let dn = r.r32();
            let dh = r.r64();
            let node = if dk == 0 {
                dn
            } else {
                t.node_of(p, dm, dk, dn)
            };
            same = same && node != NODE_NONE && dep_hash(p, &t.sh, DefId { module: dm as ModuleId, node: node }) == dh;
        }
        let nn = if ln == 0 {
            0usize
        } else {
            r.r32() as usize
        };
        if !r.ok || nn as u64 * 16 > (end - r.at) as u64 {
            return t;
        }
        for _ in 0..nn {
            let nh = r.r64();
            let sh = r.r64();
            same = same && t.msurf.get(&nh).map(|x: &u64| *x).unwrap_or(0) == sh;
        }
        t.soff.set(m, r.at as u64);
        t.slen.set(m, (end - r.at) as u64);
        t.hit.set(m, same);
        r.at = end;
    }
    // The held records (`held_put`): a module's counts under its section's key. They move to `hraw` from a
    // multiple of 16 bytes on, so each stays 16-byte aligned.
    let hb = r.at / 16 * 16;
    for m in 0..n {
        let key = r.r64();
        let nk = r.r64();
        let ln = r.r32() as u64;
        r.at = (r.at + 15) / 16 * 16;
        if !r.ok || r.at as u64 + ln > r.end as u64 {
            r.at = 0;
            break;
        }
        if key == t.keys[m] {
            t.hoff.set(m, (r.at - hb) as u64);
            t.hlen.set(m, ln);
            t.hnat.set(m, nk);
        }
        r.at += ln as usize;
    }
    if r.at == r.end {
        t.hraw = String::from_str(t.raw.as_str().slice(hb, r.end));
    }
    if r.at != r.end {
        for m in 0..n {
            // Trailing garbage: distrust the whole image.
            t.hit.set(m, false);
            t.hlen.set(m, 0);
        }
    }
    return t;
}

// Payload layout: evb u32 | nev u32 | events (evb bytes) | ntab u32 | type-table entries. The events
// stream straight into the image and fill the table as they go, so the table follows them.
// Events carry table INDICES where they carried TypeIds (0xFFFFFFFF = TYPE_NONE); the table entry
// is a structural description whose children are earlier entries, re-interned at replay into the
// pool the consuming field names. Node ids and declaring modules are stable under the key (the
// sources of the whole import closure), so nominal leaves serialize as raw Ty bytes.

const TT_NONE: u32 = 0xFFFFFFFFu32;
const TT_RAW: u8 = 0;
const TT_WRAP: u8 = 1;
const TT_ARR: u8 = 2;
const TT_INST: u8 = 3;
const TT_PROJ: u8 = 4;
const TT_LIN: u8 = 5;
// A pattern type: `r0` its base, `aux` its pattern.
const TT_PAT: u8 = 6;
// A TYPE_PATTERN: `r0` and `aux` its bounds (TT_NONE when open).
const TT_PATREC: u8 = 7;

/// Structural type table under construction for one recorded section: types are written by
/// structure, never by TypeId, so a replay re-interns them under any pool state.
pub(package) struct TtRec {
    pub(package) memo: Map<u64, u64>, // (am << 32 | at) -> table index
    pub(package) tab: String,
    pub(package) count: u32,
    // The section's declaration table (`dref`): another module's nodes by their owner item's name key and
    // offset (`gitems::stable_ref`) with that item's hash (`lite`), so an item added or removed elsewhere in
    // that module moves none; `m` the section's module, whose own nodes stay ids (its key holds its text).
    pub(package) m: u32,
    pub(package) dmemo: Map<u64, u32>,
    pub(package) dt: String,
    pub(package) dcount: u32,
    pub(package) lite: Vector<u64>,
    pub(package) kh: Vector<u64>,
}

/// The tag of a node field that names an entry of its section's declaration table (`dref`).
const DREF: u32 = 0x80000000;

// Node `node` of module `dm` as section `r.m`'s record holds it: an id of its own module, else the index of
// its declaration table entry (DREF), added on first sight: the module, the owner's name key and offset
// and the owner's hash (`lite`), or for a node no item owns name key 0, the id and the module's node
// kinds (`Shapes.kh`).
fn dref(p: &loader::Package, r: &mut TtRec, dm: u32, node: u32) u32 {
    if dm == r.m || node == NODE_NONE || dm as usize >= p.modules.len() {
        return node;
    }
    let key = dm as u64 << 32 | node as u64;
    if let Some(k) = r.dmemo.get(&key) {
        return DREF | *k;
    }
    let (it, off) = gitems::stable_ref(p, dm as ModuleId, node);
    w32(&mut r.dt, dm);
    if it == loader::ITEM_NONE {
        w64(&mut r.dt, 0);
        w32(&mut r.dt, node);
        w64(&mut r.dt, r.kh[dm as usize]);
    } else {
        w64(&mut r.dt, p.sched.skey[it as usize]);
        w32(&mut r.dt, off);
        w64(&mut r.dt, r.lite[it as usize]);
    }
    // The node's kind, which the node it resolves to must have (`Rd::read_table`).
    w32(&mut r.dt, node_kind(p, dm, node));
    let k = r.dcount;
    r.dcount += 1;
    r.dmemo.insert(key, k);
    return DREF | k;
}

// The kind of node `node` of module `m`, a body-arena node's too.
fn node_kind(p: &loader::Package, m: u32, node: NodeId) u32 {
    if !p.modules[m as usize].has_ast {
        return 0xFFFF;
    }
    let a = p.module_ast_const(m as ModuleId);
    return pick(a.valid(node), a.at_const(node).kind as u32, 0xFFFF);
}

// Node field `v` of a record back as a node of this build (`dn`, the resolved table): an id as it is,
// NODE_NONE for an index outside the table.
const fn dnode(dn: &Vector<NodeId>, v: u32) NodeId {
    if (v & DREF) == 0 {
        return v;
    }
    let k = (v & ~DREF) as usize;
    return if k < dn.len() {
        dn[k]
    } else {
        NODE_NONE
    };
}

// Whether type kind `k` holds a declaration node in `as_data.decl` (a raw table entry, `tt_ref`).
const fn decl_kind(k: TypeKind) bool {
    return k == TypeKind::TYPE_STRUCT || k == TypeKind::TYPE_ENUM || k == TypeKind::TYPE_GENERIC || k == TypeKind::TYPE_OPAQUE || k == TypeKind::TYPE_FUNCTION;
}

/// An empty type table.
pub(package) const fn tt_new() TtRec {
    return TtRec {};
}

/// Table index for `(am, at)`, appending the entry (children first) on first sight.
pub(package) fn tt_ref(p: &loader::Package, r: &mut TtRec, am: ModuleId, at: TypeId) u32 {
    if at == TYPE_NONE {
        return TT_NONE;
    }
    let key = am as u64 << 32 | at as u64;
    switch r.memo.get(&key) {
        Some(v) => {
            return (*v) as u32;
        },
        None => {},
    }
    let a = p.module_ast_const(am);
    let ty = *a.type_at(at);
    let k = ty.kind;
    if ty.has_pat() {
        // The base is interned already: the pattern type was built from it.
        let br = tt_ref(p, r, am, unsafe (*p.module_ast_ptr(am)).pat_base(at));
        let pr = tt_ref(p, r, am, ty.pat());
        r.tab.push_byte(TT_PAT);
        w32(&mut r.tab, br);
        w32(&mut r.tab, pr);
    } else if k == TypeKind::TYPE_PATTERN {
        let lr = tt_ref(p, r, am, ty.as_data.arr.elem);
        let hr = tt_ref(p, r, am, ty.as_data.arr.len);
        r.tab.push_byte(TT_PATREC);
        r.tab.push_byte(ty.qualifier);
        r.tab.push_byte(ty.concrete as u8);
        w32(&mut r.tab, ty.module);
        w32(&mut r.tab, lr);
        w32(&mut r.tab, hr);
    } else if k == TypeKind::TYPE_POINTER || k == TypeKind::TYPE_REFERENCE || k == TypeKind::TYPE_SLICE {
        let er = tt_ref(p, r, am, ty.as_data.elem);
        r.tab.push_byte(TT_WRAP);
        r.tab.push_byte(k as u8);
        r.tab.push_byte(ty.qualifier);
        r.tab.push_byte(ty.concrete as u8);
        w32(&mut r.tab, ty.module);
        w32(&mut r.tab, er);
    } else if k == TypeKind::TYPE_ARRAY {
        let er = tt_ref(p, r, am, ty.as_data.arr.elem);
        // A symbolic length is a type too: its table ref replaces the pool id.
        let lr = if ty.arr_sym() {
            tt_ref(p, r, am, ty.as_data.arr.len)
        } else {
            ty.as_data.arr.len
        };
        r.tab.push_byte(TT_ARR);
        r.tab.push_byte(ty.qualifier);
        r.tab.push_byte(ty.concrete as u8);
        w32(&mut r.tab, ty.module);
        w32(&mut r.tab, er);
        w32(&mut r.tab, lr);
    } else if ty.rec() != NO_REC || ty.is_vec() {
        // A vector or mask replays as the instance it stands for, which interns back to it.
        let mut it = TyInstance {};
        if !a.targs_of(at, &mut it) {
            it = *a.instance(ty.rec());
        }
        let mut ar = Array::<u32, 8> {};
        for i in 0..it.n {
            ar[i as usize] = tt_ref(p, r, am, it.args[i as usize]);
        }
        r.tab.push_byte(TT_INST);
        r.tab.push_byte(k as u8);
        r.tab.push_byte(ty.qualifier);
        r.tab.push_byte(ty.concrete as u8);
        w32(&mut r.tab, ty.module);
        w32(&mut r.tab, it.module);
        let dcl = dref(p, r, it.module, it.decl);
        w32(&mut r.tab, dcl);
        r.tab.push_byte(it.n);
        for i in 0..it.n {
            w32(&mut r.tab, ar[i as usize]);
        }
        let lts_out: u64 = if ty.fn_inst() {
            dref(p, r, ty.module, ty.as_data.fnp.decl)
        } else {
            it.lts
        };
        w64(&mut r.tab, lts_out);
    } else if k == TypeKind::TYPE_FIELD_PROJECTION {
        let orf = tt_ref(p, r, am, ty.as_data.proj.owner);
        r.tab.push_byte(TT_PROJ);
        r.tab.push_byte(ty.qualifier);
        r.tab.push_byte(ty.concrete as u8);
        w32(&mut r.tab, ty.module);
        w32(&mut r.tab, orf);
        let bd = dref(p, r, ty.module, ty.as_data.proj.binder);
        w32(&mut r.tab, bd);
    } else if k == TypeKind::TYPE_CONST_EXPR {
        let l = *a.const_lin_at(ty.as_data.inst);
        r.tab.push_byte(TT_LIN);
        r.tab.push_byte(ty.qualifier);
        r.tab.push_byte(ty.concrete as u8);
        w32(&mut r.tab, ty.module);
        r.tab.push_byte(l.ty as u8);
        r.tab.push_byte(l.to as u8);
        w128(&mut r.tab, l.k);
        w128(&mut r.tab, l.div_of());
        w32(&mut r.tab, l.n as u32);
        for i in 0..l.n {
            let d = l.p[i as usize];
            w32(&mut r.tab, d.module);
            let dn = dref(p, r, d.module, d.node);
            w32(&mut r.tab, dn);
            w128(&mut r.tab, l.c[i as usize]);
        }
    } else {
        // Nominal / leaf payloads carry no pool-relative data: raw bytes round-trip.
        r.tab.push_byte(TT_RAW);
        let mut t2 = ty;
        if decl_kind(t2.kind) {
            t2.as_data.decl = dref(p, r, t2.module, t2.as_data.decl);
        }
        let tp = ((&t2) as *const Ty) as *const u8;
        for b in 0..sizeof(Ty) {
            r.tab.push_byte(unsafe tp[b]);
        }
    }
    let idx = r.count;
    r.count += 1;
    r.memo.insert(key, idx);
    return idx;
}

/// One decoded table entry; fields are tag-specific.
pub(package) struct TtEnt {
    pub(package) tag: u8,
    pub(package) kind: u8,
    pub(package) qual: u8,
    pub(package) conc: u8,
    pub(package) module: u32,
    pub(package) r0: u32, // elem/owner ref
    pub(package) aux: u32, // array len / projection binder
    pub(package) im: u32,
    pub(package) idecl: u32,
    pub(package) n: u8,
    pub(package) argr: [u32; 8],
    pub(package) lts: u64,
    pub(package) raw: [u8; 16],
    pub(package) lin: ConstLin,
}

// Whether child ref `r` of table entry `i` is absent or names an earlier entry.
const fn tt_earlier(r: u32, i: usize) bool {
    return r == TT_NONE || r as usize < i;
}

/// Intern table entry `idx` (children first) into module `am`'s pool. `cache` keys (idx, am).
pub(package) fn tt_id(p: &loader::Package, tab: &Vector<TtEnt>, cache: &mut Map<u64, u64>, idx: u32, am: ModuleId) TypeId {
    if idx == TT_NONE {
        return TYPE_NONE;
    }
    let key = idx as u64 << 32 | am as u64;
    switch cache.get(&key) {
        Some(v) => {
            return (*v) as TypeId;
        },
        None => {},
    }
    let e = tab.at(idx as usize);
    let a = unsafe &mut *p.module_ast_ptr(am);
    let mut id = TYPE_NONE;
    if e.tag == TT_RAW {
        let mut ty = Ty { kind: TypeKind::TYPE_ERROR, concrete: false };
        let tp = ((&mut ty) as *mut Ty) as *mut u8;
        for b in 0..sizeof(Ty) {
            unsafe tp[b] = e.raw[b];
        }
        id = a.intern_type(ty);
    } else if e.tag == TT_WRAP {
        let el = tt_id(p, tab, cache, e.r0, am);
        id = a.intern_type(
            Ty {
                kind: e.kind as TypeKind,
                qualifier: e.qual,
                concrete: e.conc != 0,
                module: e.module as ModuleId,
                as_data: TyAs { elem: el },
            },
        );
    } else if e.tag == TT_ARR {
        let el = tt_id(p, tab, cache, e.r0, am);
        let ln = if e.qual == ARR_SYM {
            tt_id(p, tab, cache, e.aux, am)
        } else {
            e.aux
        };
        id = a.intern_type(
            Ty {
                kind: TYPE_ARRAY,
                qualifier: e.qual,
                concrete: e.conc != 0,
                module: e.module as ModuleId,
                as_data: TyAs { arr: TyArr { elem: el, len: ln } },
            },
        );
    } else if e.tag == TT_INST {
        let mut ar = Array::<TypeId, 8> {};
        for i in 0..e.n {
            ar[i as usize] = tt_id(p, tab, cache, e.argr[i as usize], am);
        }
        id = if e.kind as TypeKind == TypeKind::TYPE_DYN {
            a.intern_dyn(e.im as ModuleId, e.idecl, ar.as_slice()[0..e.n as usize], e.qual)
        } else if e.kind as TypeKind == TypeKind::TYPE_ASSOC {
            a.intern_assoc(e.im as ModuleId, e.idecl, ar.as_slice()[0..e.n as usize])
        } else if e.kind as TypeKind == TypeKind::TYPE_FUNCTION && (e.qual & FN_INST) != 0 {
            a.intern_closure_inst(e.module as ModuleId, e.lts as NodeId, e.idecl, ar.as_slice()[0..e.n as usize])
        } else if e.kind as TypeKind == TypeKind::TYPE_FUNCTION {
            let mut it = TyInstance { module: e.im as ModuleId, decl: e.idecl, n: e.n, lts: e.lts };
            for i in 0..e.n {
                it.args[i as usize] = ar[i as usize];
            }
            a.intern_sig_rec(&it, e.qual)
        } else {
            a.intern_instance(e.im as ModuleId, e.idecl, ar.as_slice()[0..e.n as usize])
        };
    } else if e.tag == TT_PAT {
        let bt = tt_id(p, tab, cache, e.r0, am);
        let pt = tt_id(p, tab, cache, e.aux, am);
        id = a.with_pat(bt, pt);
    } else if e.tag == TT_PATREC {
        let lo = tt_id(p, tab, cache, e.r0, am);
        let hi = tt_id(p, tab, cache, e.aux, am);
        id = a.intern_type(
            Ty {
                kind: TYPE_PATTERN,
                qualifier: e.qual,
                concrete: e.conc != 0,
                module: e.module as ModuleId,
                as_data: TyAs { arr: TyArr { elem: lo, len: hi } },
            },
        );
    } else if e.tag == TT_PROJ {
        let ow = tt_id(p, tab, cache, e.r0, am);
        id = a.intern_type(
            Ty {
                kind: TYPE_FIELD_PROJECTION,
                qualifier: e.qual,
                concrete: e.conc != 0,
                module: e.module as ModuleId,
                as_data: TyAs { proj: TyProj { owner: ow, binder: e.aux } },
            },
        );
    } else {
        let l = e.lin;
        id = a.intern_const_lin(&l);
    }
    cache.insert(key, id);
    return id;
}

// The id slots per event kind (see RK_*): each pairs a TypeId field with the field naming its pool.
fn ev_tr(
    p: &loader::Package,
    r: &mut TtRec,
    ev: &mbe::RecEv,
    b_out: &mut u32,
    d_out: &mut u32,
    xs_out: &mut Vector<u32>,
    subs_out: &mut Vector<u32>,
) {
    *b_out = ev.b;
    *d_out = ev.d;
    if ev.kind == mbe::RK_GLUE || ev.kind == mbe::RK_STAT || ev.kind == mbe::RK_CA {
        *d_out = tt_ref(p, r, ev.a as ModuleId, ev.d);
    } else if ev.kind == mbe::RK_DYNREQ || ev.kind == mbe::RK_TI || ev.kind == mbe::RK_MDYN {
        *b_out = tt_ref(p, r, ev.a as ModuleId, ev.b);
    } else if ev.kind == mbe::RK_DYNTAB {
        *b_out = tt_ref(p, r, ev.a as ModuleId, ev.b);
        *d_out = tt_ref(p, r, ev.c as ModuleId, ev.d);
    }
    if ev.kind == mbe::RK_AGG || ev.kind == mbe::RK_CA {
        for i in 0..ev.xs.len() {
            xs_out.push(tt_ref(p, r, ev.a as ModuleId, ev.xs[i]));
        }
    } else {
        for i in 0..ev.xs.len() {
            xs_out.push(ev.xs[i]);
        }
    }
    if ev.kind == mbe::RK_DEMAND || ev.kind == mbe::RK_GLUE || ev.kind == mbe::RK_AGG || ev.kind == mbe::RK_DYNTAB {
        for i in 0..ev.subs.len() {
            subs_out.push(tt_ref(p, r, ev.subs.at(i).am, ev.subs.at(i).at));
        }
    } else {
        for i in 0..ev.subs.len() {
            subs_out.push(ev.subs.at(i).at);
        }
    }
}

// A table ref an event carries: none, or an entry of the section's table.
const fn tt_ref_ok(tab: &Vector<TtEnt>, r: u32) bool {
    return r == TT_NONE || r as usize < tab.len();
}

// Every table ref `ev_patch` rewrites is in range.
const fn ev_refs_ok(tab: &Vector<TtEnt>, ev: &mbe::RecEv) bool {
    if (ev.kind == mbe::RK_GLUE || ev.kind == mbe::RK_STAT || ev.kind == mbe::RK_DYNTAB || ev.kind == mbe::RK_CA) && !tt_ref_ok(
        tab,
        ev.d,
    ) {
        return false;
    }
    if (ev.kind == mbe::RK_DYNREQ || ev.kind == mbe::RK_TI || ev.kind == mbe::RK_MDYN || ev.kind == mbe::RK_DYNTAB) && !tt_ref_ok(
        tab,
        ev.b,
    ) {
        return false;
    }
    if ev.kind == mbe::RK_AGG || ev.kind == mbe::RK_CA {
        for i in 0..ev.xs.len() {
            if !tt_ref_ok(tab, ev.xs[i]) {
                return false;
            }
        }
    }
    if ev.kind == mbe::RK_DEMAND || ev.kind == mbe::RK_GLUE || ev.kind == mbe::RK_AGG || ev.kind == mbe::RK_DYNTAB {
        for i in 0..ev.subs.len() {
            if !tt_ref_ok(tab, ev.subs.at(i).at) {
                return false;
            }
        }
    }
    return true;
}

/// Rewrite a decoded event's table refs back to live TypeIds interned into the consuming pools. False,
/// with nothing rewritten, when a ref is outside the section's table: the section does not match.
pub(package) fn ev_patch(
    p: &loader::Package,
    tab: &Vector<TtEnt>,
    dn: &Vector<NodeId>,
    cache: &mut Map<u64, u64>,
    ev: &mut mbe::RecEv,
) bool {
    if !ev_refs_ok(tab, ev) {
        return false;
    }
    // The nodes the declaration table names (`dref`).
    if ev.kind == mbe::RK_DEMAND || ev.kind == mbe::RK_STAT || ev.kind == mbe::RK_AGG || ev.kind == mbe::RK_CA {
        ev.c = dnode(dn, ev.c);
    } else if ev.kind == mbe::RK_BLK || ev.kind == mbe::RK_FNREF {
        ev.b = dnode(dn, ev.b);
    }
    for i in 0..ev.subs.len() {
        let pn = dnode(dn, ev.subs.at(i).pnode);
        ev.subs.index_mut(i).pnode = pn;
    }
    if ev.kind == mbe::RK_GLUE || ev.kind == mbe::RK_STAT || ev.kind == mbe::RK_CA {
        ev.d = tt_id(p, tab, cache, ev.d, ev.a as ModuleId);
    } else if ev.kind == mbe::RK_DYNREQ || ev.kind == mbe::RK_TI || ev.kind == mbe::RK_MDYN {
        ev.b = tt_id(p, tab, cache, ev.b, ev.a as ModuleId);
    } else if ev.kind == mbe::RK_DYNTAB {
        ev.b = tt_id(p, tab, cache, ev.b, ev.a as ModuleId);
        ev.d = tt_id(p, tab, cache, ev.d, ev.c as ModuleId);
    }
    if ev.kind == mbe::RK_AGG || ev.kind == mbe::RK_CA {
        for i in 0..ev.xs.len() {
            ev.xs.set(i, tt_id(p, tab, cache, ev.xs[i], ev.a as ModuleId));
        }
    }
    if ev.kind == mbe::RK_DEMAND || ev.kind == mbe::RK_GLUE || ev.kind == mbe::RK_AGG || ev.kind == mbe::RK_DYNTAB {
        for i in 0..ev.subs.len() {
            let am = ev.subs.at(i).am;
            let nv = tt_id(p, tab, cache, ev.subs.at(i).at, am);
            ev.subs.index_mut(i).at = nv;
        }
    }
    return true;
}

// `xs` and `sat` are scratch reused across events.
fn ser_ev_tr(
    p: &loader::Package,
    r: &mut TtRec,
    o: &mut String,
    ev: &mbe::RecEv,
    xs: &mut Vector<u32>,
    sat: &mut Vector<u32>,
) {
    let mut b = ev.b;
    let mut d = ev.d;
    let mut c = ev.c;
    xs.truncate(0);
    sat.truncate(0);
    ev_tr(p, r, ev, &mut b, &mut d, xs, sat);
    if ev.kind == mbe::RK_DEMAND || ev.kind == mbe::RK_STAT || ev.kind == mbe::RK_AGG || ev.kind == mbe::RK_CA {
        c = dref(p, r, ev.b, ev.c);
    } else if ev.kind == mbe::RK_BLK || ev.kind == mbe::RK_FNREF {
        b = dref(p, r, ev.a, ev.b);
    }
    o.push_byte(ev.kind);
    w32(o, ev.a);
    w32(o, b);
    w32(o, c);
    w32(o, d);
    w64(o, ev.h);
    wstr(o, &ev.s1);
    wstr(o, &ev.s2);
    w32(o, ev.subs.len() as u32);
    for i in 0..ev.subs.len() {
        let sb = *ev.subs.at(i);
        w32(o, sb.pm);
        let pn = dref(p, r, sb.pm, sb.pnode);
        w32(o, pn);
        w32(o, sb.am);
        w32(o, sat[i]);
        w32(o, sb.lim);
    }
    w32(o, xs.len() as u32);
    for i in 0..xs.len() {
        w32(o, xs[i]);
    }
}

extend<'a> Rd<'a> {
    const fn r8(self: &mut Self) u8 {
        if !self.ok || self.at >= self.end {
            self.ok = false;
            return 0;
        }
        let v = self.sp[self.at];
        self.at += 1;
        return v;
    }

    pub(package) const fn r32(self: &mut Self) u32 {
        if !self.ok || self.at + 4 > self.end {
            self.ok = false;
            return 0;
        }
        let v = self.sp[self.at] as u32 | self.sp[self.at + 1] as u32 << 8 | self.sp[self.at + 2] as u32 << 16 | self.sp[self.at + 3] as u32 << 24;
        self.at += 4;
        return v;
    }

    const fn r64(self: &mut Self) u64 {
        let lo = self.r32() as u64;
        let hi = self.r32() as u64;
        return lo | hi << 32;
    }

    const fn r128(self: &mut Self) i128 {
        let mut v = i128::zero();
        v.set_limb(0, self.r64());
        v.set_limb(1, self.r64());
        return v;
    }

    fn rstr(self: &mut Self, out: &mut String) {
        let n = self.r32() as usize;
        if !self.ok || self.at + n > self.end {
            self.ok = false;
            return;
        }
        out.push_bytes(self.sp[self.at..self.at + n]);
        self.at += n;
    }

    /// Read the section's type table into `out`, then leave the cursor on the event count and end it at
    /// the last event; false when the image is truncated or malformed. The writer puts children first,
    /// so every child ref names an earlier entry: a self or forward ref (a cycle for `tt_id`) is
    /// malformed.
    pub(package) fn read_table(
        self: &mut Self,
        p: &loader::Package,
        t: &Tuc,
        out: &mut Vector<TtEnt>,
        dn: &mut Vector<NodeId>,
    ) bool {
        let evb = self.r32() as usize;
        let ev = self.at;
        if !self.ok || evb as u64 + 4 > (self.end - ev) as u64 {
            return false;
        }
        self.at = ev + 4 + evb;
        let ntab = self.r32() as usize;
        for i in 0..ntab {
            let mut e = TtEnt {
                tag: self.r8(),
                kind: 0,
                qual: 0,
                conc: 0,
                module: 0,
                r0: 0,
                aux: 0,
                im: 0,
                idecl: 0,
                n: 0,
                argr: [0; 8],
                lts: 0,
                raw: [0; 16],
                lin: ConstLin::new(BuiltinType::BT_COUNT),
            };
            if e.tag == TT_RAW {
                for b in 0..sizeof(Ty) {
                    e.raw[b] = self.r8();
                }
            } else if e.tag == TT_WRAP {
                e.kind = self.r8();
                e.qual = self.r8();
                e.conc = self.r8();
                e.module = self.r32();
                e.r0 = self.r32();
            } else if e.tag == TT_ARR {
                e.qual = self.r8();
                e.conc = self.r8();
                e.module = self.r32();
                e.r0 = self.r32();
                e.aux = self.r32();
            } else if e.tag == TT_INST {
                e.kind = self.r8();
                e.qual = self.r8();
                e.conc = self.r8();
                e.module = self.r32();
                e.im = self.r32();
                e.idecl = self.r32();
                e.n = self.r8();
                if e.n > 8 {
                    return false;
                }
                for i in 0..e.n {
                    e.argr[i as usize] = self.r32();
                }
                e.lts = self.r64();
            } else if e.tag == TT_PROJ || e.tag == TT_PATREC {
                e.qual = self.r8();
                e.conc = self.r8();
                e.module = self.r32();
                e.r0 = self.r32();
                e.aux = self.r32();
            } else if e.tag == TT_PAT {
                e.r0 = self.r32();
                e.aux = self.r32();
            } else if e.tag == TT_LIN {
                e.qual = self.r8();
                e.conc = self.r8();
                e.module = self.r32();
                let lt = self.r8();
                let lto = self.r8();
                if lt > BuiltinType::BT_COUNT as u8 || lto > BuiltinType::BT_COUNT as u8 {
                    return false;
                }
                e.lin.ty = lt as BuiltinType;
                e.lin.to = lto as BuiltinType;
                e.lin.k = self.r128();
                e.lin.div = self.r128();
                let ln = self.r32();
                if ln > 4 {
                    return false;
                }
                e.lin.n = ln as i32;
                for i in 0..ln {
                    let dm = self.r32() as ModuleId;
                    let dn = self.r32();
                    e.lin.p[i as usize] = DefId { module: dm, node: dn };
                    e.lin.c[i as usize] = self.r128();
                }
            } else {
                return false;
            }
            if !self.ok {
                return false;
            }
            let mut refs_ok = true;
            if e.tag == TT_PAT || e.tag == TT_PATREC {
                refs_ok = tt_earlier(e.r0, i) && tt_earlier(e.aux, i);
            } else if e.tag == TT_WRAP || e.tag == TT_ARR || e.tag == TT_PROJ {
                refs_ok = tt_earlier(e.r0, i) && (e.tag != TT_ARR || e.qual != ARR_SYM || tt_earlier(e.aux, i));
            } else if e.tag == TT_INST {
                for k in 0..e.n {
                    refs_ok = refs_ok && tt_earlier(e.argr[k as usize], i);
                }
            }
            if !refs_ok {
                return false;
            }
            out.push(e);
        }
        // The declaration table (`dref`): each entry as a node of this build, or the section does not hold.
        let ndt = self.r32() as usize;
        if !self.ok || ndt as u64 * 28 > (self.end - self.at) as u64 {
            return false;
        }
        for _ in 0..ndt {
            let dm = self.r32();
            let key = self.r64();
            let off = self.r32();
            let lite = self.r64();
            let kind = self.r32();
            if dm as usize >= p.modules.len() {
                return false;
            }
            let node = if key == 0 {
                pick(t.tt.kh[dm as usize] == lite, off, NODE_NONE)
            } else {
                switch t.items.get(&fnv_mix(key, dm)) {
                    Some(it) => pick(t.tt.lite[(*it) as usize] == lite, gitems::stable_node(p, *it, off), NODE_NONE),
                    None => NODE_NONE,
                }
            };
            if node == NODE_NONE || node_kind(p, dm, node) != kind {
                return false;
            }
            dn.push(node);
        }
        if !self.ok || self.at != self.end {
            return false;
        }
        for i in 0..out.len() {
            let e = out.index_mut(i);
            if e.tag == TT_RAW {
                let mut ty = Ty { kind: TypeKind::TYPE_ERROR, concrete: false };
                let tp = ((&mut ty) as *mut Ty) as *mut u8;
                for b in 0..sizeof(Ty) {
                    unsafe tp[b] = e.raw[b];
                }
                if decl_kind(ty.kind) {
                    ty.as_data.decl = dnode(dn, ty.as_data.decl);
                    for b in 0..sizeof(Ty) {
                        e.raw[b] = unsafe tp[b];
                    }
                }
            } else if e.tag == TT_INST {
                e.idecl = dnode(dn, e.idecl);
                if e.kind as TypeKind == TypeKind::TYPE_FUNCTION && (e.qual & FN_INST) != 0 {
                    e.lts = dnode(dn, e.lts as u32);
                }
            } else if e.tag == TT_PROJ {
                e.aux = dnode(dn, e.aux);
            } else if e.tag == TT_LIN {
                for k in 0..e.lin.n {
                    e.lin.p[k as usize].node = dnode(dn, e.lin.p[k as usize].node);
                }
            }
        }
        self.at = ev;
        self.end = ev + 4 + evb;
        return true;
    }

    /// Read one journaled event into `ev` (its vectors are reused); false when the image is truncated.
    pub(package) fn read_ev(self: &mut Self, ev: &mut mbe::RecEv) bool {
        ev.kind = self.r8();
        ev.a = self.r32();
        ev.b = self.r32();
        ev.c = self.r32();
        ev.d = self.r32();
        ev.h = self.r64();
        ev.s1.truncate(0);
        self.rstr(&mut ev.s1);
        ev.s2.truncate(0);
        self.rstr(&mut ev.s2);
        ev.subs.truncate(0);
        let ns = self.r32() as usize;
        for _i in 0..ns {
            let pm = self.r32() as ModuleId;
            let pnode = self.r32();
            let am = self.r32() as ModuleId;
            let at = self.r32();
            let lim = self.r32();
            ev.subs.push(mbe::MSub { pm: pm, pnode: pnode, am: am, at: at, lim: lim });
        }
        ev.xs.truncate(0);
        let nx = self.r32() as usize;
        for _i in 0..nx {
            ev.xs.push(self.r32());
        }
        return self.ok;
    }
}

extend Tuc {
    /// The node of module `dm` an earlier build named by its owner's name key `key` and offset `off`
    /// (`gitems::stable_ref`) in this build, NODE_NONE when no item has that key.
    pub(package) fn node_of(self: &Self, p: &loader::Package, dm: u32, key: u64, off: u32) NodeId {
        return switch self.items.get(&fnv_mix(key, dm)) {
            Some(it) => gitems::stable_node(p, *it, off),
            None => NODE_NONE,
        };
    }

    /// A reader over module `m`'s section of the previous image; the caller checked `hit[m]`.
    pub(package) const fn open<'a>(self: &'a Self, m: usize) Rd<'a> {
        return Rd {
            sp: ast::str_bytes(&self.raw),
            at: self.soff[m] as usize,
            end: (self.soff[m] + self.slen[m]) as usize,
            ok: true,
        };
    }

    /// Append module `m`'s live section to the next image: the events `evs[from..]`, chunk texts read
    /// from `bodies` (see `RK_CHUNK`), with every TypeId slot rewritten to an index of the section's
    /// structural type table.
    pub(package) fn sec_rec(
        self: &mut Self,
        p: &loader::Package,
        m: usize,
        evs: &Vector<mbe::RecEv>,
        from: usize,
        bodies: str,
        deps: &Vector<u64>,
        mlog: &Vector<u64>,
        mfrom: usize,
    ) {
        w64(&mut self.out, self.keys[m]);
        let at0 = self.out.len();
        w32(&mut self.out, 0); // section length
        w32(&mut self.out, deps.len() as u32);
        for i in 0..deps.len() {
            let d = DefId { module: (deps[i] >> 32) as ModuleId, node: (deps[i] & 0xFFFFFFFF) as NodeId };
            // By the callee's name key and offset (`gitems::stable_ref`), its id when no item owns it.
            let (it, off) = gitems::stable_ref(p, d.module, d.node);
            w32(&mut self.out, d.module);
            if it == loader::ITEM_NONE {
                w64(&mut self.out, 0);
                w32(&mut self.out, d.node);
            } else {
                w64(&mut self.out, p.sched.skey[it as usize]);
                w32(&mut self.out, off);
            }
            w64(&mut self.out, dep_hash(p, &self.sh, d));
        }
        // The method names the emission looked up over every module's extends, each once, with what
        // defines each (`msurf`).
        let mut names = Vector::<u64>::with_capacity(mlog.len() - mfrom);
        for i in mfrom..mlog.len() {
            names.push(mlog[i]);
        }
        names.sort();
        names.dedup();
        w32(&mut self.out, names.len() as u32);
        for i in 0..names.len() {
            w64(&mut self.out, names[i]);
            w64(&mut self.out, self.msurf.get(&names[i]).map(|x: &u64| *x).unwrap_or(0));
        }
        let at = self.out.len() - 4;
        w32(&mut self.out, 0); // evb
        w32(&mut self.out, (evs.len() - from) as u32);
        self.tt.memo.clear();
        self.tt.tab.truncate(0);
        self.tt.count = 0;
        self.tt.m = m as u32;
        self.tt.dmemo.clear();
        self.tt.dt.truncate(0);
        self.tt.dcount = 0;
        for i in from..evs.len() {
            let ev = evs.at(i);
            if ev.kind == mbe::RK_CHUNK && ev.s1.len() == 0 {
                // Chunk text lives in the bodies buffer at record time (a/b are its bounds).
                let o = &mut self.out;
                o.push_byte(ev.kind);
                w32(o, 0);
                w32(o, 0);
                w32(o, 0);
                w32(o, 0);
                w64(o, 0);
                wstr(o, bodies.slice(ev.a as usize, ev.b as usize));
                wstr(o, "");
                w32(o, 0);
                w32(o, 0);
            } else {
                ser_ev_tr(p, &mut self.tt, &mut self.out, ev, &mut self.xs, &mut self.sat);
            }
        }
        let evb = self.out.len() - at - 12;
        w32(&mut self.out, self.tt.count);
        self.out.push_string(&self.tt.tab);
        w32(&mut self.out, self.tt.dcount);
        self.out.push_string(&self.tt.dt);
        p32(&mut self.out, at0, (self.out.len() - at0 - 4) as u32);
        p32(&mut self.out, at + 4, evb as u32);
    }

    /// Carry a hit module's previous section into the next image byte for byte.
    pub(package) fn sec_keep(self: &mut Self, m: usize) {
        w64(&mut self.out, self.keys[m]);
        w32(&mut self.out, (self.soff[m] + self.slen[m] - self.doff[m]) as u32);
        self.out.push_str(self.raw.as_str().slice(self.doff[m] as usize, (self.soff[m] + self.slen[m]) as usize));
    }

    /// A module with no cacheable section (it emits nothing, or its replay failed after a hit): an empty
    /// payload never matches on load, so the next build re-emits it live.
    pub(package) fn sec_void(self: &mut Self, m: usize) {
        w64(&mut self.out, self.keys[m] ^ 0x5555555555555555u64);
        w32(&mut self.out, 0);
    }
}

// ---- AST-normalized canonical hashing (comment-, whitespace-, and local-rename-invariant) ---------

struct CanonHasher<'a> {
    a: *const Ast,
    src: str<'a>,
    h: u64,
    next_local: u32,
    locals: Map<NodeId, u32>,
    in_assert: u32,
    toks: Vector<tok::Token>,
    scratch: String,
}

extend<'a> CanonHasher<'a> {
    fn new(a: *const Ast, src: str<'a>) CanonHasher<'a> {
        return CanonHasher {
            a: a,
            src: src,
            h: FNV_BASIS,
            next_local: 1,
            locals: Map::<NodeId, u32>::new(),
            in_assert: 0,
            toks: Vector::<tok::Token>::new(),
            scratch: String::new(),
        };
    }

    const fn mix(self: &mut Self, v: u64) {
        self.h = fnv_mix(self.h, v);
    }

    const fn mix_str(self: &mut Self, s: str) {
        self.h = fnv_cont(fnv_mix(self.h, s.len() as u64), s);
    }

    const fn mix_span_text(self: &mut Self, sp: tok::Span) {
        if sp.start <= sp.end && sp.end as usize <= self.src.len() {
            self.mix_str(self.src.slice(sp.start as usize, sp.end as usize));
        } else {
            self.mix(0);
        }
    }

    fn mix_tokens_of(self: &mut Self, sp: tok::Span) {
        if sp.start <= sp.end && sp.end as usize <= self.src.len() {
            self.scratch.truncate(0);
            self.scratch.push_str(self.src.slice(sp.start as usize, sp.end as usize));
            self.h = token_hash(self.h, &mut self.scratch, &mut self.toks);
        } else {
            self.mix(0);
        }
    }

    fn bind_local(self: &mut Self, decl: NodeId) {
        if decl == NODE_NONE {
            return;
        }
        let ord = self.next_local;
        self.next_local += 1;
        self.locals.insert(decl, ord);
        self.mix(0x4C4F43414C5F4445u64);
        self.mix(ord);
    }

    const fn ast(self: &Self) &'static Ast {
        return unsafe &*self.a;
    }

    const fn node_ok(self: &Self, id: NodeId) bool {
        if id == NODE_NONE {
            return false;
        }
        let a = self.ast();
        if Ast::in_body(id) {
            return (id & ~NODE_BODY) as usize < a.b.nodes.len();
        }
        return a.valid(id);
    }

    fn mix_attrs(self: &mut Self, owner: NodeId) {
        let a = self.ast();
        self.mix(0x41545452535F3031u64);
        for i in 0..a.attrs.len() {
            let at = *a.attrs.at(i);
            if at.owner != owner {
                continue;
            }
            self.mix(at.kind);
            self.mix(at.expr as u64);
            self.mix_span_text(at.str_span);
            if at.expr {
                self.hash_node(at.arg as NodeId, 0);
            } else {
                self.mix(at.arg);
            }
        }
        for i in 0..a.custom_attrs.len() {
            let ca = *a.custom_attrs.at(i);
            if ca.owner != owner {
                continue;
            }
            self.mix(0x43415454525F3031u64);
            self.mix(ca.owner_kind);
            self.hash_node(ca.expr, 0);
        }
    }

    fn mix_lifetimes(self: &mut Self, owner: NodeId) {
        let a = self.ast();
        let lts = a.lifetimes_of(owner);
        self.mix(lts.len);
        for i in 0..lts.len {
            let lid = a.list(lts)[i as usize];
            if self.node_ok(lid) {
                self.mix_tokens_of(a.at_const(lid).span);
            }
        }
    }

    fn mix_contracts(self: &mut Self, owner: NodeId) {
        let a = self.ast();
        let (cs, ce) = a.contracts_of(owner);
        self.mix(ce - cs);
        for i in cs..ce {
            let c = *a.contracts.at(i as usize);
            self.mix(c.kind);
            if c.binder != NODE_NONE {
                self.bind_local(c.binder);
            }
            self.hash_node(c.expr, 0);
        }
    }

    fn is_assert_callee(self: &Self, callee: NodeId) bool {
        if !self.node_ok(callee) {
            return false;
        }
        let a = self.ast();
        let n = a.at_const(callee);
        if n.kind != NodeKind::NODE_IDENTIFIER {
            return false;
        }
        let sp = n.as_data.name.text;
        if sp.start > sp.end || sp.end as usize > self.src.len() {
            return false;
        }
        let name = self.src.slice(sp.start as usize, sp.end as usize);
        return name == "assert" || name == "assert_eq" || name == "assert_ne" || name == "assert_no_alloc" || name == "assert_allocs";
    }

    fn hash_list(self: &mut Self, list: NodeList, depth: u32) {
        let a = self.ast();
        self.mix(list.len);
        for i in 0..list.len {
            self.hash_node(a.list(list)[i as usize], depth + 1);
        }
    }

    fn hash_fn(self: &mut Self, fn_node: NodeId, include_body: bool) {
        if !self.node_ok(fn_node) {
            self.mix(0);
            return;
        }
        let a = self.ast();
        let fd = a.ext(fn_node).function;
        self.locals.clear();
        self.next_local = 1;
        self.mix(0x46554E435F534947u64);
        self.mix(fd.flags);
        self.mix(fd.vis);
        if self.node_ok(fd.name) {
            self.mix_span_text(a.at_const(fd.name).as_data.name.text);
        }
        self.mix_attrs(fn_node);
        self.mix_lifetimes(fn_node);
        self.mix(fd.generics.len);
        for i in 0..fd.generics.len {
            let gid = a.list(fd.generics)[i as usize];
            if self.node_ok(gid) {
                self.mix_tokens_of(a.at_const(gid).span);
            }
        }
        self.mix(fd.where_clause.len);
        for i in 0..fd.where_clause.len {
            let wid = a.list(fd.where_clause)[i as usize];
            if self.node_ok(wid) {
                self.mix_tokens_of(a.at_const(wid).span);
            }
        }
        // Parameters: hash mutability + type tokens + canonical local ordinal (NOT parameter spelling).
        self.mix(fd.params.len);
        for i in 0..fd.params.len {
            let pid = a.list(fd.params)[i as usize];
            if self.node_ok(pid) {
                let p = a.at_const(pid).as_parameter();
                self.mix(p.is_mutable as u64);
                if self.node_ok(p.ty) {
                    self.mix_tokens_of(a.at_const(p.ty).span);
                } else {
                    self.mix(0);
                }
                self.bind_local(pid);
            }
        }
        self.mix(fd.returns.len);
        for i in 0..fd.returns.len {
            let rid = a.list(fd.returns)[i as usize];
            if self.node_ok(rid) {
                self.mix_tokens_of(a.at_const(rid).span);
            }
        }
        self.mix(fd.named_returns.len);
        for i in 0..fd.named_returns.len {
            let nid = a.list(fd.named_returns)[i as usize];
            if self.node_ok(nid) {
                self.bind_local(nid);
            }
        }
        self.mix_contracts(fn_node);
        if include_body && fd.body != NODE_NONE {
            self.mix(0x46554E435F424F44u64);
            if self.node_ok(fd.body) {
                self.hash_node(fd.body, 0);
            } else {
                // Body arena unloaded: fall back to comment/whitespace-invariant token hash of fn span.
                self.mix_tokens_of(a.at_const(fn_node).span);
            }
        }
    }

    fn hash_node(self: &mut Self, id: NodeId, depth: u32) {
        if id == NODE_NONE || depth > 256 || !self.node_ok(id) {
            self.mix(0);
            return;
        }
        let a = self.ast();
        let n = *a.at_const(id);
        self.mix(n.kind as u64 + 1);
        switch n.kind {
            NODE_IDENTIFIER => {
                if self.in_assert == 0 {
                    let d = a.resolution_def(id);
                    if d.node != NODE_NONE && d.module == a.module {
                        let mut found = false;
                        let mut ord_v: u32 = 0;
                        if let Some(ord) = self.locals.get(&d.node) {
                            found = true;
                            ord_v = *ord;
                        }
                        if found {
                            self.mix(0x4C4F43414C5F5245u64);
                            self.mix(ord_v);
                            return;
                        }
                    }
                }
                self.mix(0x4944454E545F5458u64);
                self.mix_span_text(n.as_data.name.text);
            },
            NODE_LITERAL => {
                let lit = n.as_literal();
                self.mix(lit.token_type as u64);
                self.mix(lit.seg as u64);
                self.mix_span_text(lit.raw);
            },
            NODE_BLOCK | NODE_SELECT | NODE_SELECT_ARM | NODE_INTERP => {
                self.hash_list(n.as_data.block.statements, depth + 1);
            },
            NODE_LET => {
                let ld = n.as_let();
                self.mix(ld.is_mutable as u64);
                if self.node_ok(ld.ty) {
                    self.mix_tokens_of(a.at_const(ld.ty).span);
                } else {
                    self.mix(0);
                }
                // Hash initializer BEFORE binding the new local so shadowing `let x = x + 1` sees outer x.
                self.hash_node(ld.value, depth + 1);
                if self.node_ok(ld.name) && a.at_const(ld.name).kind == NodeKind::NODE_PATTERN_TUPLE {
                    let ch = a.at_const(ld.name).as_data.pattern.children;
                    self.mix(ch.len);
                    for i in 0..ch.len {
                        self.bind_local(a.list(ch)[i as usize]);
                    }
                } else {
                    self.bind_local(id);
                }
            },
            NODE_EXPRESSION_STATEMENT | NODE_OLD | NODE_LAUNCH => {
                self.mix(n.as_single().semi as u64);
                self.hash_node(n.as_data.single.value, depth + 1);
            },
            NODE_DEFER => {
                self.mix(n.as_data.single.mode);
                self.hash_node(n.as_data.single.value, depth + 1);
            },
            NODE_STATIC_ASSERT => {
                self.in_assert += 1;
                self.hash_node(n.as_data.single.value, depth + 1);
                self.in_assert -= 1;
            },
            NODE_SIZEOF | NODE_ALIGNOF => {
                if self.node_ok(n.as_data.single.value) {
                    self.mix_tokens_of(a.at_const(n.as_data.single.value).span);
                }
            },
            NODE_RETURN => {
                self.hash_list(n.as_data.return_stmt.values, depth + 1);
            },
            NODE_BREAK | NODE_CONTINUE => {
                let f = n.as_data.flow;
                self.mix_span_text(f.label);
                self.hash_node(f.value, depth + 1);
            },
            NODE_IF => {
                let ifs = n.as_data.if_stmt;
                self.hash_node(ifs.condition, depth + 1);
                self.hash_node(ifs.then_branch, depth + 1);
                self.hash_node(ifs.else_branch, depth + 1);
            },
            NODE_WHILE => {
                let ws = n.as_while();
                self.mix(ws.is_do as u64);
                self.mix_span_text(ws.label);
                self.hash_node(ws.condition, depth + 1);
                self.hash_node(ws.body, depth + 1);
            },
            NODE_FOR | NODE_INLINE_FOR | NODE_PARALLEL_FOR | NODE_FORALL | NODE_EXISTS => {
                let fr = a.ext_for(id);
                self.mix_span_text(fr.label);
                self.hash_node(fr.iterable, depth + 1);
                self.bind_local(id);
                if fr.binding != NODE_NONE && fr.binding != id {
                    let ord = self.next_local - 1;
                    self.locals.insert(fr.binding, ord);
                }
                self.hash_node(fr.body, depth + 1);
            },
            NODE_BINARY | NODE_ASSIGNMENT => {
                let b = n.as_binary();
                self.mix(b.op as u64);
                self.hash_node(b.left, depth + 1);
                self.hash_node(b.right, depth + 1);
            },
            NODE_UNARY => {
                let u = n.as_unary();
                self.mix(u.op as u64);
                self.mix(u.qualifier as u64);
                self.hash_node(u.operand, depth + 1);
            },
            NODE_CALL => {
                let c = n.as_data.call;
                self.hash_node(c.callee, depth + 1);
                let is_as = self.is_assert_callee(c.callee);
                if is_as {
                    self.in_assert += 1;
                }
                self.hash_list(c.args, depth + 1);
                if is_as {
                    self.in_assert -= 1;
                }
            },
            NODE_INDEX => {
                let ix = n.as_data.index;
                self.hash_node(ix.object, depth + 1);
                self.hash_node(ix.index, depth + 1);
            },
            NODE_MEMBER => {
                let md = n.as_member();
                self.mix(md.path as u64);
                self.hash_node(md.object, depth + 1);
                if self.node_ok(md.member) {
                    self.mix_span_text(a.at_const(md.member).as_data.name.text);
                }
                self.mix(md.targs.len);
                for i in 0..md.targs.len {
                    let ta = a.list(md.targs)[i as usize];
                    if self.node_ok(ta) {
                        self.mix_tokens_of(a.at_const(ta).span);
                    }
                }
            },
            NODE_CAST => {
                let cs = n.as_cast();
                self.mix(cs.checked as u64);
                self.hash_node(cs.expression, depth + 1);
                if self.node_ok(cs.ty) {
                    self.mix_tokens_of(a.at_const(cs.ty).span);
                }
            },
            NODE_GENERIC_SPECIALIZATION => {
                let gs = n.as_data.specialization;
                self.hash_node(gs.expression, depth + 1);
                self.mix(gs.types.len);
                for i in 0..gs.types.len {
                    let ta = a.list(gs.types)[i as usize];
                    if self.node_ok(ta) {
                        self.mix_tokens_of(a.at_const(ta).span);
                    }
                }
            },
            NODE_ARRAY_LITERAL | NODE_TUPLE => {
                let al = n.as_array_literal();
                self.mix(al.repeat as u64);
                self.hash_list(al.elements, depth + 1);
            },
            NODE_STRUCT_INITIALIZER => {
                let si = n.as_data.struct_initializer;
                self.hash_node(si.ty, depth + 1);
                self.hash_list(si.fields, depth + 1);
                self.hash_node(si.base, depth + 1);
            },
            NODE_FIELD_INITIALIZER => {
                let fi = n.as_data.field_initializer;
                if self.node_ok(fi.name) {
                    self.mix_span_text(a.at_const(fi.name).span);
                }
                self.hash_node(fi.value, depth + 1);
            },
            NODE_MATCH => {
                let md = n.as_data.match_expr;
                self.hash_node(md.value, depth + 1);
                self.hash_list(md.arms, depth + 1);
            },
            NODE_MATCH_ARM => {
                let ma = n.as_data.match_arm;
                self.hash_node(ma.pattern, depth + 1);
                self.hash_node(ma.guard, depth + 1);
                self.hash_node(ma.body, depth + 1);
            },
            NODE_MATCHES => {
                let ma = n.as_data.match_arm;
                self.hash_node(ma.body, depth + 1);
                self.hash_node(ma.pattern, depth + 1);
                self.hash_node(ma.guard, depth + 1);
            },
            NODE_PATTERN_WILDCARD => {},
            NODE_PATTERN_LITERAL => {
                self.hash_node(n.as_data.single.value, depth + 1);
            },
            NODE_PATTERN_RANGE | NODE_RANGE => {
                let pr = n.as_pattern_range();
                self.mix(pr.inclusive as u64);
                self.hash_node(pr.start, depth + 1);
                self.hash_node(pr.end, depth + 1);
            },
            NODE_PATTERN_NAME => {
                let pd = n.as_data.pattern;
                let d = if self.node_ok(pd.name) {
                    a.resolution_def(pd.name)
                } else {
                    DefId { module: 0, node: NODE_NONE }
                };
                // Unit enum variants keep their spelling; pattern bindings take canonical ordinals.
                let is_bind = d.node == id && d.module == a.module;
                if is_bind {
                    self.bind_local(id);
                } else if self.node_ok(pd.name) {
                    self.mix_span_text(a.at_const(pd.name).as_data.name.text);
                }
                self.hash_list(pd.children, depth + 1);
            },
            NODE_PATTERN_TUPLE | NODE_PATTERN_STRUCT | NODE_PATTERN_SLICE | NODE_PATTERN_OR => {
                let pd = n.as_data.pattern;
                if pd.qual != NODE_NONE {
                    self.hash_node(pd.qual, depth + 1);
                } else if pd.name != NODE_NONE && self.node_ok(pd.name) {
                    self.mix_span_text(a.at_const(pd.name).as_data.name.text);
                }
                self.hash_list(pd.children, depth + 1);
            },
            NODE_PATTERN_FIELD => {
                let pd = n.as_data.pattern;
                if self.node_ok(pd.name) {
                    self.mix_span_text(a.at_const(pd.name).as_data.name.text);
                }
                if pd.children.len == 0 {
                    // Shorthand `S { x }`: field name was hashed above; also register binding ordinal.
                    self.bind_local(pd.name);
                } else {
                    self.hash_list(pd.children, depth + 1);
                }
            },
            NODE_PATTERN_REST => {
                let pd = n.as_data.pattern;
                self.hash_node(pd.name, depth + 1);
            },
            NODE_CLOSURE => {
                let cl = a.ext_closure(id);
                self.mix(cl.expr_body as u64);
                self.mix(cl.params.len);
                for i in 0..cl.params.len {
                    let pid = a.list(cl.params)[i as usize];
                    if self.node_ok(pid) {
                        let p = a.at_const(pid).as_parameter();
                        self.mix(p.is_mutable as u64);
                        if self.node_ok(p.ty) {
                            self.mix_tokens_of(a.at_const(p.ty).span);
                        } else {
                            self.mix(0);
                        }
                        self.bind_local(pid);
                    }
                }
                self.mix(cl.returns.len);
                for i in 0..cl.returns.len {
                    let rid = a.list(cl.returns)[i as usize];
                    if self.node_ok(rid) {
                        self.mix_tokens_of(a.at_const(rid).span);
                    }
                }
                self.hash_node(cl.body, depth + 1);
            },
            NODE_FUNCTION => {
                self.hash_fn(id, true);
            },
            NODE_CONST => {
                let cd = n.as_const_def();
                self.mix(cd.vis);
                self.mix(cd.is_extern as u64);
                self.mix(cd.is_static_mut as u64);
                self.mix(cd.is_local as u64);
                if self.node_ok(cd.name) {
                    self.mix_span_text(a.at_const(cd.name).as_data.name.text);
                }
                if self.node_ok(cd.ty) {
                    self.mix_tokens_of(a.at_const(cd.ty).span);
                }
                self.hash_node(cd.value, depth + 1);
            },
            NODE_FIELD_FOR => {
                let fr = a.ext_for(id);
                self.hash_node(fr.iterable, depth + 1);
                self.bind_local(id);
                if fr.binding != NODE_NONE && fr.binding != id {
                    let ord = self.next_local - 1;
                    self.locals.insert(fr.binding, ord);
                }
                self.hash_node(fr.body, depth + 1);
            },
            NODE_FIELD_IF => {
                let ifs = n.as_data.if_stmt;
                self.hash_node(ifs.condition, depth + 1);
                self.hash_node(ifs.then_branch, depth + 1);
                self.hash_node(ifs.else_branch, depth + 1);
            },
            _ => {
                self.mix_tokens_of(n.span);
            },
        }
    }

    fn hash_module_ast(self: &mut Self) {
        let a = self.ast();
        if a.nodes.len() == 0 {
            self.mix_tokens_of(tok::Span::new(0, self.src.len() as u32));
            return;
        }
        let root = a.root;
        if !self.node_ok(root) || a.at_const(root).kind != NodeKind::NODE_PROGRAM {
            self.mix_tokens_of(tok::Span::new(0, self.src.len() as u32));
            return;
        }
        let items = a.at_const(root).as_data.program.items;
        self.mix(items.len);
        for i in 0..items.len {
            let iid = a.list(items)[i as usize];
            if !self.node_ok(iid) {
                continue;
            }
            let k = a.at_const(iid).kind;
            if k == NodeKind::NODE_FUNCTION {
                self.hash_fn(iid, true);
            } else if k == NodeKind::NODE_EXTEND {
                let ex = a.ext_extend(iid);
                self.mix(0x455854454E445F30u64);
                self.mix(ex.is_unsafe as u64);
                self.mix_attrs(iid);
                self.mix_lifetimes(iid);
                self.mix(ex.generics.len);
                for g in 0..ex.generics.len {
                    let gid = a.list(ex.generics)[g as usize];
                    if self.node_ok(gid) {
                        self.mix_tokens_of(a.at_const(gid).span);
                    }
                }
                if self.node_ok(ex.target_type) {
                    self.mix_tokens_of(a.at_const(ex.target_type).span);
                }
                if self.node_ok(ex.interface_type) {
                    self.mix_tokens_of(a.at_const(ex.interface_type).span);
                }
                self.mix(ex.items.len);
                for j in 0..ex.items.len {
                    let mid = a.list(ex.items)[j as usize];
                    if !self.node_ok(mid) {
                        continue;
                    }
                    if a.at_const(mid).kind == NodeKind::NODE_FUNCTION {
                        self.hash_fn(mid, true);
                    } else {
                        self.mix_attrs(mid);
                        self.mix_tokens_of(a.at_const(mid).span);
                    }
                }
            } else {
                self.mix_attrs(iid);
                self.mix_tokens_of(a.at_const(iid).span);
            }
        }
    }
    fn hash_nonfn_module_ast(self: &mut Self) {
        let a = unsafe &*self.a;
        if a.nodes.len() == 0 {
            self.mix_tokens_of(tok::Span::new(0, self.src.len() as u32));
            return;
        }
        let root = a.root;
        if !self.node_ok(root) || a.at_const(root).kind != NodeKind::NODE_PROGRAM {
            self.mix_tokens_of(tok::Span::new(0, self.src.len() as u32));
            return;
        }
        let items = a.at_const(root).as_data.program.items;
        self.mix(0x4E4F4E464E5F3032u64);
        for i in 0..items.len {
            let iid = a.list(items)[i as usize];
            if !self.node_ok(iid) {
                continue;
            }
            let k = a.at_const(iid).kind;
            if k == NodeKind::NODE_FUNCTION {
                let sp = a.at_const(iid).span;
                if sp.end >= sp.start + 9 && sp.end as usize <= self.src.len() && self.src.slice(
                    sp.start as usize,
                    sp.start as usize + 9,
                ) == "invariant" {
                    self.mix(0x494E565F464Eu64);
                    self.hash_fn(iid, true);
                }
            } else if k == NodeKind::NODE_EXTEND {
                let ex = unsafe a.ext(iid).extend_def;
                self.mix(0x455854454E445F30u64);
                self.mix(ex.is_unsafe as u64);
                self.mix_attrs(iid);
                self.mix_lifetimes(iid);
                self.mix(ex.generics.len);
                for g in 0..ex.generics.len {
                    let gid = a.list(ex.generics)[g as usize];
                    if self.node_ok(gid) {
                        self.mix_tokens_of(a.at_const(gid).span);
                    }
                }
                if self.node_ok(ex.target_type) {
                    self.mix_tokens_of(a.at_const(ex.target_type).span);
                }
                if self.node_ok(ex.interface_type) {
                    self.mix_tokens_of(a.at_const(ex.interface_type).span);
                }
                for j in 0..ex.items.len {
                    let mid = a.list(ex.items)[j as usize];
                    if !self.node_ok(mid) {
                        continue;
                    }
                    if a.at_const(mid).kind == NodeKind::NODE_FUNCTION {
                        let sp = a.at_const(mid).span;
                        if sp.end >= sp.start + 9 && sp.end as usize <= self.src.len() && self.src.slice(
                            sp.start as usize,
                            sp.start as usize + 9,
                        ) == "invariant" {
                            self.mix(0x494E565F4558u64);
                            self.hash_fn(mid, true);
                        }
                    } else {
                        self.mix_attrs(mid);
                        self.mix_tokens_of(a.at_const(mid).span);
                    }
                }
            } else {
                self.mix_attrs(iid);
                self.mix_tokens_of(a.at_const(iid).span);
            }
        }
    }
}

/// Comment-, whitespace-, and local/parameter-rename-invariant hash of function `fn_node` in `a`.
/// When `include_body` is false, only the signature, attributes, generics, and contracts are hashed
/// (signature early cutoff).
pub(package) fn canon_ast_fn_hash(a: &Ast, src: str, fn_node: NodeId, include_body: bool) u64 {
    let mut ch = CanonHasher::new(a, src);
    ch.hash_fn(fn_node, include_body);
    return ch.h;
}

/// Comment-, whitespace-, and local/parameter-rename-invariant hash of a whole module AST.
pub(package) fn canon_ast_module_hash(a: &Ast, src: str) u64 {
    let mut ch = CanonHasher::new(a, src);
    ch.hash_module_ast();
    return ch.h;
}

/// Canonical AST hash of function `fn_node` in module `m` of package `p`.
pub(package) fn canon_fn_hash(p: &loader::Package, m: ModuleId, fn_node: NodeId, include_body: bool) u64 {
    if m as usize >= p.modules.len() || !p.modules[m as usize].has_ast {
        return 0;
    }
    let a = p.module_ast_const(m);
    let src = p.modules[m as usize].source.as_str();
    return canon_ast_fn_hash(a, src, fn_node, include_body);
}

/// Canonical AST hash of module `m` of package `p`.
pub(package) fn canon_module_hash(p: &loader::Package, m: ModuleId) u64 {
    if m as usize >= p.modules.len() || !p.modules[m as usize].has_ast {
        return 0;
    }
    let a = p.module_ast_const(m);
    let src = p.modules[m as usize].source.as_str();
    return canon_ast_module_hash(a, src);
}

/// Deterministic digest of all top-level custom-attributed items across the package, used to
/// invalidate TU and proof caches of modules that call `Reflect::annotated` / `Reflect::annotated_fns`.
pub(package) fn ann_pkg_digest(p: &loader::Package) u64 {
    let nm = p.modules.len();
    let mut order = Vector::<usize>::new();
    for mi in 0..nm {
        if p.modules[mi].has_ast && p.modules[mi].ast.get_ref().custom_attrs.len() != 0 {
            order.push(mi);
        }
    }
    let no = order.len();
    let mut gap = no / 2;
    while gap > 0 {
        for i in gap..no {
            let tmp = order[i];
            let mut j = i;
            while j >= gap && p.modules[tmp].path.as_str() < p.modules[order[j - gap]].path.as_str() {
                order.set(j, order[j - gap]);
                j -= gap;
            }
            order.set(j, tmp);
        }
        gap /= 2;
    }
    let mut h: u64 = 14695981039346656037u64;
    for oi in 0..no {
        let mi = order[oi];
        let a = p.module_ast_const(mi as ModuleId);
        let src = p.modules[mi].source.as_str();
        let mpath = p.modules[mi].path.as_str();
        let mut ch = CanonHasher::new(a, src);
        for ci in 0..a.custom_attrs.len() {
            let ca = *a.custom_attrs.at(ci);
            if a.container_of(ca.owner) != NODE_NONE || p.is_gen_synth(mi as ModuleId, ca.owner) {
                continue;
            }
            h = fnv_mix(h, fnv(mpath));
            h = fnv_mix(h, ca.owner_kind);
            ch.h = 14695981039346656037u64;
            ch.hash_node(ca.expr, 0);
            let ok = a.at_const(ca.owner).kind;
            if ok == NodeKind::NODE_FUNCTION {
                ch.hash_fn(ca.owner, false);
            } else {
                ch.hash_node(ca.owner, 0);
            }
            h = fnv_mix(h, ch.h);
        }
    }
    return h;
}

/// Comment- and whitespace-invariant hash of all non-function declarations and struct invariants in
/// module `m` of package `p` (skips regular function bodies, which `prove_cached` hashes in parallel
/// via canonical Core IR).
pub(package) fn canon_nonfn_module_hash(p: &loader::Package, m: ModuleId) u64 {
    if m as usize >= p.modules.len() || !p.modules[m as usize].has_ast {
        return 0;
    }
    let a = p.module_ast_const(m);
    let src = p.modules[m as usize].source.as_str();
    let mut ch = CanonHasher::new(a, src);
    ch.hash_nonfn_module_ast();
    if a.annotated_queries.len() != 0 {
        ch.h = fnv_mix(ch.h, ann_pkg_digest(p));
    }
    return ch.h;
}
