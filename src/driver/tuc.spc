// Per-TU emission cache (see cemit_package): for every module whose fingerprint is unchanged the
// seed loop skips lowering and replays the module's journaled side effects (chunk texts, demand/
// glue/agg/proto attempts, liveness edges) through the emitter's own dedup gates. Sections are
// POSITION-INDEPENDENT: every TypeId a journaled event carries is translated to a section-local
// structural type table at record time and re-interned at replay, so a section records and replays
// under any pool state, including the parallel seed frontier, whose intern order is scheduling-
// dependent.
// The fingerprint is deliberately package-aware where emission is: it hashes the module's own source,
// the shapes of its transitive import closure (plus the prelude; `Shapes`: what other modules read of
// a module), the ordered module path list (short-prefix collisions and ModuleId order rename symbols
// in UNRELATED TUs), the package extend surface (method_by_name scans every module), the prelude-live
// bit, and the compiler binary itself. A section lists the functions its bodies call with what it read
// of each (`dep_hash`), which must still hold for it to replay. A module's key also holds the functions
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
import graph::instances as ig;
import lir::ocache as oc;

const TUC_MAGIC: u32 = 0x53435455; // "UTCS" little-endian spells SCTU on disk
const TUC_VER: u32 = 21;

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
pub(package) struct Rd {
    pub(package) sp: *const u8,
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
        let a = unsafe &*p.module_ast_const(e.module);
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
    // The extend surface: method_by_name resolves first-match over EVERY module's extends, so a
    // method added or renamed anywhere may respell calls in modules that never import it.
    for i in 0..p.modules.len() {
        if !p.modules[i].has_ast {
            continue;
        }
        let a = unsafe &*p.module_ast_const(i as ModuleId);
        let its = a.at_const(a.root).as_data.program.items;
        for k in 0..its.len {
            let nid = unsafe a.list(its)[k as usize];
            let n = a.at_const(nid);
            if n.kind != NodeKind::NODE_EXTEND {
                continue;
            }
            h = fnv_mix(h, i as u64 ^ 0xE0);
            h = fnv_mix(h, (a.ext(nid).extend_def.interface_type != NODE_NONE) as u64);
            let tg = a.resolution_def(a.ext(nid).extend_def.target_type);
            h = fnv_mix(h, tg.module);
            if tg.node != NODE_NONE {
                let da = unsafe &*p.module_ast_const(tg.module);
                let dn = da.at_const(tg.node);
                if dn.kind == NodeKind::NODE_STRUCT || dn.kind == NodeKind::NODE_ENUM {
                    {
                        let sp9 = da.at_const(da.ext_name(tg.node)).as_data.name.text;
                        h = fnv_cont(
                            h,
                            p.modules[tg.module as usize].source.as_str().slice(sp9.start as usize, sp9.end as usize),
                        );
                    }
                } else {
                    // Rarer targets: node identity (over-invalidates only).
                    h = fnv_mix(h, tg.node);
                }
            }
            let ms = a.ext(nid).extend_def.items;
            for j in 0..ms.len {
                let mid = unsafe a.list(ms)[j as usize];
                let mn = a.at_const(mid);
                if mn.kind == NodeKind::NODE_FUNCTION {
                    {
                        let sp9 = a.at_const(a.ext_name(mid)).as_data.name.text;
                        h = fnv_cont(h, p.modules[i].source.as_str().slice(sp9.start as usize, sp9.end as usize));
                    }
                }
            }
        }
    }
    // The reachability's package-wide answers; each module's rows key that module (`keys_compute`).
    let mut reach = p.co_state as u64 | p.cancel_state as u64 << 8;
    reach = reach | p.cancel_used as u64 << 16 | p.cancel_fnv as u64 << 17;
    return fnv_mix(h, reach);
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
}

// Whether a build of `p` into `gen_root` may keep the cache. The evaluator check runs every test's body as
// the emitter lowers it, and a build that asks for the LIR text (`lir_out`) or whose hooks read the LIR
// (`ext::reads_ir`) needs every body: a replayed body is not rendered. So does `--emit-c` of constant-time
// code: their object holds every one (`ct_object`); and a `-fblock-counts` build, whose registry names
// every body's counter (`Lower::count_registry`).
fn cacheable(p: &loader::Package, gen_root: str) bool {
    return !(gen_root.len() == 0 || p.modules.len() == 0 || p.lir_out != null || ext::reads_ir() || stdlib::getenv(
        "SC_LIR_EVAL",
    ) != null || !p.native && lct::loaded(p) || (p.cg & bman::CG_BLOCK_COUNTS) != 0);
}

/// The shapes of `p`'s modules (`Shapes`) for a cache in `gen_root`, none when the build keeps no cache
/// there. `shapes_finish` gives the hashes.
pub(package) fn shapes(p: &loader::Package, gen_root: str) Shapes {
    let mut s = Shapes {
        mh: Vector::<u64>::new(),
        kh: Vector::<u64>::new(),
        raw: Vector::<u64>::new(),
        tok: Vector::<u64>::new(),
        fns: Vector::<u64>::new(),
        blk: Vector::<u64>::new(),
        fo: Vector::<u32>::new(),
        ceh: Vector::<u64>::new(),
        beh: Map::<u64, u64>::new(),
    };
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
        let a = unsafe &*p.module_ast_const(m as ModuleId);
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
            if b != NODE_NONE && (Ast::in_body(b) || a.past_decls(b)) && a.valid(b) {
                let bs = a.at_const(b).span;
                s.fns.push(m as u64 << 32 | id as u64);
                s.blk.push(bs.start as u64 << 32 | bs.end as u64);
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
    let raw = loader::read_file(&path).unwrap_or(String::new());
    let mut r = Rd { sp: raw.as_str().ptr(), at: 0, end: raw.len(), ok: true };
    let mut oraw = Vector::<u64>::new();
    let mut otok = Vector::<u64>::new();
    if raw.len() != 0 && r.r32() == TUC_MAGIC && r.r32() == TUC_VER {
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
            th = token_hash(FNV_BASIS, &mut text);
        }
        s.tok.set(m, th);
        s.mh.set(m, fnv_mix(s.kh[m], th));
    }
}

// `h` continued over the tokens of `text` (their kinds and spellings): a comment or a change of spacing
// leaves it as it is.
fn token_hash(h0: u64, text: &mut String) u64 {
    let mut lx = lex::Lexer::new(text, "");
    lx.scan_tokens();
    let mut h = h0;
    let b = lx.bytes;
    for i in 0..lx.tokens.len() {
        let t = lx.tokens[i];
        h = fnv_cont(fnv_mix(h, t.kind() as u64), b.slice(t.start() as usize, t.end() as usize));
    }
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
    let a = unsafe &*p.module_ast_const(d.module);
    if Ast::in_body(d.node) || !a.valid(d.node) || a.at_const(d.node).kind != NodeKind::NODE_FUNCTION {
        return 0;
    }
    let sp = a.at_const(d.node).span;
    let src = p.modules[d.module as usize].source.as_str();
    let mut h = fnv_mix(FNV_BASIS, d.module as u64 << 32 | d.node as u64);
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
    let clone = ist != null && (unsafe &*ist).vec_body(d) != null;
    let copied = clone || ist != null && (unsafe &*ist).keeps(d);
    // A feature clone compiles the body with its own locations (an assertion's line, the debug rows): its
    // line counts. A splice spells none: its statements take the call's (`ir::inline`).
    if clone {
        h = fnv_mix(h, line_at(p, d.module as usize, sp.start));
    }
    if bs != 0 && sp.start as usize <= st && en <= sp.end as usize && sp.end as usize <= src.len() {
        h = fnv_mix(h, str_id(src.slice(sp.start as usize, st)));
        h = fnv_mix(h, str_id(src.slice(en, sp.end as usize)));
        if copied {
            h = fnv_mix(h, str_id(src.slice(st, en)));
        }
    } else if sp.end as usize <= src.len() {
        h = fnv_mix(h, str_id(src.slice(sp.start as usize, sp.end as usize)));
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
fn keys_compute(p: &loader::Package, sh: &Shapes, live: *const bool, keys: &mut Vector<u64>, sk: &mut Vector<u64>) {
    let n = p.modules.len();
    let mut own = Vector::<u64>::new();
    let mut shp = Vector::<u64>::new();
    let mut pre = Vector::<u32>::new();
    // A module counts with what the evaluations ran and computed for it (`ce_sites`); an importer with the
    // part outside its function bodies.
    for i in 0..n {
        let o = fnv_mix(fnv_mix(p.modules[i].src_id, rows_hash(p, i)), sh.ceh[i]);
        own.push(o);
        shp.push(fnv_mix(sh.mh[i], sh.ceh[n + 1 + i]));
        if p.modules[i].prelude {
            pre.push(i as u32);
        }
    }
    // Order-free: the set's iteration order is not part of the key.
    let mut it = p.c_shaped.iter();
    while let Some(k) = it.next() {
        let i = (*k >> 32) as usize;
        own.set(i, own[i] ^ fnv_mix(FNV_BASIS, *k));
        shp.set(i, shp[i] ^ fnv_mix(FNV_BASIS, *k));
    }
    let w = (n + 63) / 64;
    let mut inq = Vector::<u64>::new();
    inq.resize_default(w);
    let mut stack = Vector::<u32>::new();
    for m in 0..n {
        for k in 0..w {
            inq.set(k, 0);
        }
        stack.truncate(0);
        stack.push(m as u32);
        inq.set(m / 64, inq[m / 64] | 1u64 << (m as u64 & 63));
        for k in 0..pre.len() {
            let i = pre[k] as usize;
            if (inq[i / 64] >> (i as u64 & 63) & 1) == 0 {
                inq.set(i / 64, inq[i / 64] | 1u64 << (i as u64 & 63));
                stack.push(i as u32);
            }
        }
        while let Some(cur) = stack.pop() {
            let lo = (*p.idx().mod_imports.at(cur as usize)) as usize;
            let hi = (*p.idx().mod_imports.at(cur as usize + 1)) as usize;
            for e in lo..hi {
                let d = (*p.idx().imports.at(e)) as usize;
                if (inq[d / 64] >> (d as u64 & 63) & 1) == 0 {
                    inq.set(d / 64, inq[d / 64] | 1u64 << (d as u64 & 63));
                    stack.push(d as u32);
                }
            }
        }
        let mut h = FNV_BASIS;
        h = fnv_mix(h, m as u64);
        h = fnv_cont(h, &p.modules[m].path);
        let mut s = FNV_BASIS;
        for k in 0..w {
            let mut b = inq[k];
            while b != 0 {
                let i = k * 64 + b.trailing_zeros();
                b &= b - 1;
                s = fnv_mix(fnv_mix(s, i as u64), shp[i]);
                h = fnv_mix(h, i as u64);
                h = fnv_mix(
                    h,
                    if i == m {
                        own[i]
                    } else {
                        shp[i]
                    },
                );
            }
        }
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
        // A copy of one of its bodies holds what the evaluations of the body computed (`ce_sites`).
        sk.push(fnv_mix(s, sh.ceh[m]));
    }
}

// What each module's code in a build whose LIR optimizer runs reads of the program beyond its closure's
// shapes: that optimizer inlines bodies across modules and infers each function's effects from its
// callees. Per module, the hashes of what its functions reach (`InstGraph::reach_hashes`), with what every
// module's code reaches implicitly (`roots` outside the project: the runtime's functions, the methods
// the emitter's fixed text calls). A function, a spliced call and an aggregate's declaration count by
// their text (`body_hash`) and the shapes of their module's closure (`sk`), a record by its declaration's.
fn reach_mix(p: &loader::Package, g: &ig::InstGraph, roots: &Vector<DefId>, sk: &Vector<u64>) Vector<u64> {
    let n = p.modules.len();
    let keys = g.units();
    let mut content = Vector::<u64>::with_capacity(keys.len());
    for u in 0..keys.len() {
        let k = keys[u];
        let kind = k >> 61;
        // The declaration's id and line too: a closure or a pinned body's node past the declarations has
        // no text of its own here, its id spells symbols (`closure_<node>`), and its line the locations
        // an inlined copy spells.
        let c = if kind == ig::UK_FN || kind == ig::UK_TY || kind == ig::UK_CALL {
            let d = k & 0x1FFFFFFFFFFFFFFFu64;
            let m = (d >> 32 & 0xFFFF) as usize;
            fnv_mix(fnv_mix(fnv_mix(body_hash(p, d), sk[m]), kind), d ^ decl_line(p, d) << 40)
        } else if kind == ig::UK_REC && k as usize < g.recs.len() {
            let r = g.recs.at(k as usize);
            let m = r.def.module as usize;
            let d = m as u64 << 32 | r.def.node as u64;
            fnv_mix(fnv_mix(fnv_mix(body_hash(p, d), sk[m]), r.args_len), d ^ decl_line(p, d) << 40)
        } else {
            kind
        };
        content.push(c);
    }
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
    let a = unsafe &*p.module_ast_const(m as ModuleId);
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
    let br = ce_pairs(unsafe &*p.ce_breads.get());
    let mut ce = (unsafe &*p.ce_reads.get()).clone();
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
    let cv = ce_pairs(unsafe &*p.ce_vals.get());
    for k in 0..cv.len() {
        let m = (cv[k].key >> 32) as usize;
        if m < n {
            let d = n + 1 + m;
            out.set(m, fnv_mix(fnv_mix(fnv_mix(pick(out[m] == 0, FNV_BASIS, out[m]), 0x5641), cv[k].key), cv[k].h));
            out.set(d, fnv_mix(fnv_mix(fnv_mix(pick(out[d] == 0, FNV_BASIS, out[d]), 0x5641), cv[k].key), cv[k].h));
        }
    }
    return out;
}

/// Per function (`module << 32 | node`), the hash of the functions the evaluations inside its body ran
/// (`Package.ce_breads`), closed (`ce_close`), each with its text (`body_hash`): what a copy of its body
/// holds of them (`dep_hash`).
pub(package) fn body_evals(p: &loader::Package) Map<u64, u64> {
    let br = ce_pairs(unsafe &*p.ce_breads.get());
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

// The hash of the functions of `set` (sorted), each with its text (`body_hash`); 0 for none.
fn set_hash(p: &loader::Package, set: &Vector<u64>) u64 {
    if set.len() == 0 {
        return 0;
    }
    let mut h = FNV_BASIS;
    for k in 0..set.len() {
        h = fnv_mix(fnv_mix(h, set[k]), body_hash(p, set[k]));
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
    let src = p.modules[m].source.as_str();
    let h = fnv_cont(fnv_mix(FNV_BASIS, node), &p.modules[m].path);
    if node == NODE_NONE {
        return fnv_mix(h, str_id(src)) | 1;
    }
    let a = unsafe &*p.module_ast_const(m as ModuleId);
    if Ast::in_body(node) || !a.valid(node) || a.at_const(node).kind != NodeKind::NODE_FUNCTION {
        return 0;
    }
    let sp = a.at_const(node).span;
    if sp.end as usize > src.len() {
        return 0;
    }
    return fnv_mix(h, str_id(src.slice(sp.start as usize, sp.end as usize))) | 1;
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
    let mut t = Tuc {
        on: false,
        hdr: 0,
        keys: Vector::<u64>::new(),
        raw: String::new(),
        hit: Vector::<bool>::new(),
        soff: Vector::<u64>::new(),
        slen: Vector::<u64>::new(),
        doff: Vector::<u64>::new(),
        sh: sh,
        hraw: String::new(),
        hoff: Vector::<u64>::new(),
        hlen: Vector::<u64>::new(),
        hnat: Vector::<u64>::new(),
        out: String::new(),
        path: String::new(),
        opt: String::new(),
        tt: tt_new(),
        xs: Vector::<u32>::new(),
        sat: Vector::<u32>::new(),
    };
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
    t.raw = (switch loader::read_file(&t.path) {
        Some(s) => s,
        None => String::new(),
    });
    let mut r = Rd { sp: t.raw.as_str().ptr(), at: 0, end: t.raw.len(), ok: true };
    // A stale image (another header) misses every module; the new image still gets written.
    let same = t.raw.len() != 0 && r.r32() == TUC_MAGIC && r.r32() == TUC_VER && r.r64() == t.hdr && r.r32() as usize == n;
    let mut oraw = Vector::<u64>::new();
    let mut otok = Vector::<u64>::new();
    if same {
        for _ in 0..n {
            oraw.push(r.r64());
            otok.push(r.r64());
        }
    }
    shapes_finish(p, &mut t.sh, &oraw, &otok);
    let mut sk = Vector::<u64>::with_capacity(n);
    t.sh.ceh = ce_sites(p);
    t.sh.beh = body_evals(p);
    keys_compute(p, &t.sh, live, &mut t.keys, &mut sk);
    if p.native && p.lir_opt {
        let rx = reach_mix(p, g, roots, &sk);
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
        if !r.ok || nd as u64 * 16 > (end - r.at) as u64 {
            return t;
        }
        for _ in 0..nd {
            let dm = r.r32();
            let dn = r.r32();
            let dh = r.r64();
            same = same && dep_hash(p, &t.sh, DefId { module: dm as ModuleId, node: dn }) == dh;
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
}

/// An empty type table.
pub(package) fn tt_new() TtRec {
    return TtRec { memo: Map::<u64, u64>::new(), tab: String::new(), count: 0 };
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
    let a = unsafe &*p.module_ast_const(am);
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
            ar[i as usize] = tt_ref(p, r, am, unsafe it.args[i as usize]);
        }
        r.tab.push_byte(TT_INST);
        r.tab.push_byte(k as u8);
        r.tab.push_byte(ty.qualifier);
        r.tab.push_byte(ty.concrete as u8);
        w32(&mut r.tab, ty.module);
        w32(&mut r.tab, it.module);
        w32(&mut r.tab, it.decl);
        r.tab.push_byte(it.n);
        for i in 0..it.n {
            w32(&mut r.tab, ar[i as usize]);
        }
        w64(&mut r.tab, it.lts);
    } else if k == TypeKind::TYPE_FIELD_PROJECTION {
        let orf = tt_ref(p, r, am, ty.as_data.proj.owner);
        r.tab.push_byte(TT_PROJ);
        r.tab.push_byte(ty.qualifier);
        r.tab.push_byte(ty.concrete as u8);
        w32(&mut r.tab, ty.module);
        w32(&mut r.tab, orf);
        w32(&mut r.tab, ty.as_data.proj.binder);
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
            w32(&mut r.tab, (unsafe l.p[i as usize]).module);
            w32(&mut r.tab, (unsafe l.p[i as usize]).node);
            w128(&mut r.tab, unsafe l.c[i as usize]);
        }
    } else {
        // Nominal / leaf payloads carry no pool-relative data: raw bytes round-trip.
        r.tab.push_byte(TT_RAW);
        let tp = ((&ty) as *const Ty) as *const u8;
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
            unsafe tp[b] = unsafe e.raw[b];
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
            ar[i as usize] = tt_id(p, tab, cache, unsafe e.argr[i as usize], am);
        }
        id = if e.kind as TypeKind == TypeKind::TYPE_DYN {
            a.intern_dyn(e.im as ModuleId, e.idecl, &ar[0], e.n, e.qual)
        } else if e.kind as TypeKind == TypeKind::TYPE_ASSOC {
            a.intern_assoc(e.im as ModuleId, e.idecl, &ar[0], e.n)
        } else if e.kind as TypeKind == TypeKind::TYPE_FUNCTION {
            let mut it = TyInstance { module: e.im as ModuleId, decl: e.idecl, n: e.n, lts: e.lts };
            for i in 0..e.n {
                unsafe it.args[i as usize] = ar[i as usize];
            }
            a.intern_sig_rec(&it, e.qual)
        } else {
            a.intern_instance(e.im as ModuleId, e.idecl, &ar[0], e.n)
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
    if ev.kind == mbe::RK_GLUE || ev.kind == mbe::RK_STAT {
        *d_out = tt_ref(p, r, ev.a as ModuleId, ev.d);
    } else if ev.kind == mbe::RK_DYNREQ || ev.kind == mbe::RK_TI || ev.kind == mbe::RK_MDYN {
        *b_out = tt_ref(p, r, ev.a as ModuleId, ev.b);
    } else if ev.kind == mbe::RK_DYNTAB {
        *b_out = tt_ref(p, r, ev.a as ModuleId, ev.b);
        *d_out = tt_ref(p, r, ev.c as ModuleId, ev.d);
    }
    if ev.kind == mbe::RK_AGG {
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
    if (ev.kind == mbe::RK_GLUE || ev.kind == mbe::RK_STAT || ev.kind == mbe::RK_DYNTAB) && !tt_ref_ok(tab, ev.d) {
        return false;
    }
    if (ev.kind == mbe::RK_DYNREQ || ev.kind == mbe::RK_TI || ev.kind == mbe::RK_MDYN || ev.kind == mbe::RK_DYNTAB) && !tt_ref_ok(
        tab,
        ev.b,
    ) {
        return false;
    }
    if ev.kind == mbe::RK_AGG {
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
pub(package) fn ev_patch(p: &loader::Package, tab: &Vector<TtEnt>, cache: &mut Map<u64, u64>, ev: &mut mbe::RecEv) bool {
    if !ev_refs_ok(tab, ev) {
        return false;
    }
    if ev.kind == mbe::RK_GLUE || ev.kind == mbe::RK_STAT {
        ev.d = tt_id(p, tab, cache, ev.d, ev.a as ModuleId);
    } else if ev.kind == mbe::RK_DYNREQ || ev.kind == mbe::RK_TI || ev.kind == mbe::RK_MDYN {
        ev.b = tt_id(p, tab, cache, ev.b, ev.a as ModuleId);
    } else if ev.kind == mbe::RK_DYNTAB {
        ev.b = tt_id(p, tab, cache, ev.b, ev.a as ModuleId);
        ev.d = tt_id(p, tab, cache, ev.d, ev.c as ModuleId);
    }
    if ev.kind == mbe::RK_AGG {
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
    xs.truncate(0);
    sat.truncate(0);
    ev_tr(p, r, ev, &mut b, &mut d, xs, sat);
    o.push_byte(ev.kind);
    w32(o, ev.a);
    w32(o, b);
    w32(o, ev.c);
    w32(o, d);
    w64(o, ev.h);
    wstr(o, &ev.s1);
    wstr(o, &ev.s2);
    w32(o, ev.subs.len() as u32);
    for i in 0..ev.subs.len() {
        let sb = *ev.subs.at(i);
        w32(o, sb.pm);
        w32(o, sb.pnode);
        w32(o, sb.am);
        w32(o, sat[i]);
        w32(o, sb.lim);
    }
    w32(o, xs.len() as u32);
    for i in 0..xs.len() {
        w32(o, xs[i]);
    }
}

extend Rd {
    const fn r8(self: &mut Self) u8 {
        if !self.ok || self.at >= self.end {
            self.ok = false;
            return 0;
        }
        let v = unsafe self.sp[self.at];
        self.at += 1;
        return v;
    }

    pub(package) const fn r32(self: &mut Self) u32 {
        if !self.ok || self.at + 4 > self.end {
            self.ok = false;
            return 0;
        }
        let v = (unsafe self.sp[self.at]) as u32 | (unsafe self.sp[self.at + 1]) as u32 << 8 | (unsafe self.sp[self.at + 2]) as u32 << 16 | (unsafe self.sp[self.at + 3]) as u32 << 24;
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
        out.push_str(unsafe str::from_raw(self.sp + self.at, n));
        self.at += n;
    }

    /// Read the section's type table into `out`, then leave the cursor on the event count and end it at
    /// the last event; false when the image is truncated or malformed. The writer puts children first,
    /// so every child ref names an earlier entry: a self or forward ref (a cycle for `tt_id`) is
    /// malformed.
    pub(package) fn read_table(self: &mut Self, out: &mut Vector<TtEnt>) bool {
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
                    unsafe e.raw[b] = self.r8();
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
                    unsafe e.argr[i as usize] = self.r32();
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
                    unsafe e.lin.p[i as usize] = DefId { module: dm, node: dn };
                    unsafe e.lin.c[i as usize] = self.r128();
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
                    refs_ok = refs_ok && tt_earlier(unsafe e.argr[k as usize], i);
                }
            }
            if !refs_ok {
                return false;
            }
            out.push(e);
        }
        if !self.ok || self.at != self.end {
            return false;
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
    /// A reader over module `m`'s section of the previous image; the caller checked `hit[m]`.
    pub(package) const fn open(self: &Self, m: usize) Rd {
        return Rd {
            sp: self.raw.as_str().ptr(),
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
    ) {
        w64(&mut self.out, self.keys[m]);
        let at0 = self.out.len();
        w32(&mut self.out, 0); // section length
        w32(&mut self.out, deps.len() as u32);
        for i in 0..deps.len() {
            let d = DefId { module: (deps[i] >> 32) as ModuleId, node: (deps[i] & 0xFFFFFFFF) as NodeId };
            w32(&mut self.out, d.module);
            w32(&mut self.out, d.node);
            w64(&mut self.out, dep_hash(p, &self.sh, d));
        }
        let at = self.out.len() - 4;
        w32(&mut self.out, 0); // evb
        w32(&mut self.out, (evs.len() - from) as u32);
        self.tt.memo.clear();
        self.tt.tab.truncate(0);
        self.tt.count = 0;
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
