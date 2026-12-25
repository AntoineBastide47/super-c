// Streaming C emitter for verified Core IR bodies: one function at a time into one reusable
// buffer, as strict portable C11 (explicit temporaries, no GNU statement expressions, no
// `__auto_type`). Control flow structures through emit::cflow, with goto over `bb_N` labels as
// the fallback; emission is a pure function of the Core body, so serial runs are byte-identical.
// Types and symbols come from the frozen mangler (emit::mangle): the emitter reads only Core IR
// and pools, never resolving, inferring, or interning. Unsupported bodies refuse with a reason.
import ast::ast as *;
import std::platform::process;
import emit::mangle as mbe;
import emit::cflow as cfl;
import emit::probe as prb;
import ir::interp as iri;
import ir::layout as lay;
import ir::core as ir;
import lexer::token_type as tt;
import lexer::token as tok;
import module::loader as loader;
import emit::simd_plan as sp;
import ir::cpu_features as cf;
import ir::inline as inl;
import target::table as tgt;
import target::assembler as asmr;
import target::ctxswitch as ctxs;
import lir::lower as lw;
import lir::ir as lir_ir;
import lir::config as lcfg;
import lir::ct as lct;
import codegen::obj as cob;
import target::native as nat;
import emit::rt_h as rth;
import typechecker::render as rnd;
import build_system::manifest as bman;
import build_system::ext as ext;

/// Nesting bound for the recursive renderers (operands through inlined temporaries, structured
/// control flow through regions): clang's default bracket depth, past which the C would not
/// compile either. Exceeding it fails the body with a diagnostic instead of exhausting the stack.
/// The panic of a `zeroed` instance whose value holds a Box (it has no all-zero form).
pub(package) const ZEROED_BOX_MSG: str = "zeroed: a value that holds a Box has no all-zero form";
const RENDER_NEST_MAX: u32 = 256;

// No context operation (`Emitter::ctx_prim_of`).
const NONE16: u16 = 0xFFFF;

/// Case labels on one line of a goto-layout `switch` (a range pattern lists every value).
const SWITCH_LINE_CASES: u32 = 16;

/// Deepest chain of nested generic instantiations a body is emitted under. Realistic code nests a
/// few dozen levels; a generic function that reaches itself with a growing type argument (`f::<W<T>>`
/// inside `f<T>`) never stops, and every level deepens each type the mangler spells.
const INST_DEPTH_MAX: u32 = 256;

/// The refusal reason of a body past INST_DEPTH_MAX: a user error, reported as written.
pub(package) const fn inst_depth_why() str<'static> {
    return "generic instantiation nests deeper than 256 levels: a generic function or type reaches itself with a growing type argument";
}

/// Statements `compute_inline` steps over between a candidate's definition and its read.
const INLINE_LOOKAHEAD: u32 = 256;

/// A reader that holds a definition folded into a call argument, an intrinsic operand or an index
/// (`compute_inline`).
const RD_NEW: u32 = 0x80000000;

/// Definitions `fold_reads` walks for one candidate before it calls its read set incomplete.
const FOLD_READS_MAX: u32 = 64;

/// Longest chain of folded temporaries one read spells (see `compute_inline`); well under
/// RENDER_NEST_MAX so a chain nests inside other renderer levels.
const INLINE_CHAIN_MAX: u32 = 64;

/// Mixed into a symbol hash in `extern_seen`: the extern function is one `super_rt.h` defines, so it takes no
/// prototype.
const RT_DEFINED_KEY: u64 = 0x5bd1e9955bd1e995;

// The key of an interface and a type that conforms to it (`CEmit::conf_ix`).
const fn conf_key(im: ModuleId, inode: NodeId, tm: ModuleId, tnode: NodeId) u64 {
    return (im as u64 << 32 | inode as u64).wrapping_mul(0x9E3779B97F4A7C15u64) ^ (tm as u64 << 32 | tnode as u64);
}

/// A body the backend refused to emit: its module, a source span inside it (the function's or
/// closure's own span when it has a return slot or parameter) and the first reason.
pub(package) struct Refusal {
    pub(package) m: ModuleId,
    pub(package) start: u32,
    pub(package) end: u32,
    pub(package) why: str<'static>,
}

// A dyn table `dyn_pair` demanded while a body's LIR lowering held the lowering: `dyn_pair_tabs`'s
// arguments.
struct DynDue {
    pub(package) pm: ModuleId,
    pub(package) dt: TypeId,
    pub(package) srm: ModuleId,
    pub(package) srt: TypeId,
    pub(package) own: bool,
    pub(package) am: ModuleId,
    pub(package) at: TypeId,
    pub(package) pair: String,
    pub(package) stem: String,
    pub(package) src: String,
    pub(package) h: u64,
    pub(package) own9: ModuleId,
}

/// A module's backend bits: the C renderer emits its C; LIR lowers its bodies; LIR lowers its
/// constant-time bodies, whose C is their declarations alone (`--emit-c`: the native backend compiles them
/// after the constant-time check, into `__sc_ct.o`).
pub(package) const BK_C: u8 = 1;
pub(package) const BK_LIR: u8 = 2;
pub(package) const BK_CT: u8 = 4;

/// What the processor features `fs` (closed) give `pk`'s native backend (`lir::ir::Cpu`): the build's set
/// makes the package's facts, a function's wider set its bodies' own.
pub(package) const fn cpu_facts(pk: &loader::Package, fs: cf::CpuFeatureSet) lir_ir::Cpu {
    return lcfg::cpu_facts_for(pk.arch, fs);
}

/// Whether the start-up of `pk`'s program stores in the byte `__sc_sve` whether the processor has SVE
/// (`lir::ir::SYS_SVE`): a native build with run-time copies (`simd_dispatch` not `off`) for a target whose
/// kernel reports it (`Target.sve_hwcap`), whose features lack it.
pub(package) const fn sve_byte(pk: &loader::Package) bool {
    let hw = switch tgt::target_of(pk.build_target, pk.arch) {
        Some(r) => r.sve_hwcap,
        None => false,
    };
    return hw && pk.native && pk.simd_dispatch.as_str() != "off" && !lcfg::has_feature(
        pk.arch,
        cf::close(pk.features),
        "sve",
    );
}

/// The backends of each module of `pk`: LIR for every module of a native build (`native_on`) and for the
/// modules `SC_LIR` names (`in_list`), which the LIR check covers (`Lower::check_all`); the C renderer
/// for every module of a build that is not native, and LIR for its constant-time bodies when it loads
/// `std::crypto::secret` (`lir::ct`). A native build's declarations still render.
pub(package) fn backends_of(pk: &loader::Package) Vector<u8> {
    let n = pk.modules.len();
    let mut out = Vector::<u8>::with_capacity(n);
    let all = pk.native;
    let ct = !all && lct::loaded(pk);
    let sel = stdlib::get_env("SC_LIR").unwrap_or(String::new());
    for i in 0..n {
        let on = all || pk.lir_out != null || ext::reads_ir() || in_list(&sel, &pk.modules.at(i).path);
        out.push(ast::pick(all, 0u8, BK_C) | ast::pick(on, BK_LIR, 0u8) | ast::pick(ct, BK_CT, 0u8));
    }
    return out;
}

/// The single-line signature prefix of an emitted function body (up to its ` {`, or the `;` of a
/// declaration the body's file-scope assembly defines), as a prototype.
pub(package) fn proto_of(body: str, out: &mut String) {
    let bs = body;
    let n = bs.len();
    // A shared declaration must not carry optimization-only specifiers: an `inline` prototype whose
    // TU has no definition is flagged (`-Werror` inline-never-defined), and `__attribute__((always_
    // inline, ...))` needs the `inline` keyword it would then lose. The definition keeps them; the
    // `_Noreturn` specifier and return type follow this prefix and stay.
    let mut start: usize = 0;
    loop {
        if start + 7 <= n && bs.slice(start, start + 7) == "inline " {
            start += 7;
        } else if start + 13 <= n && bs.slice(start, start + 13) == "__attribute__" {
            let mut j = start + 13;
            let mut depth: i32 = 0;
            let mut began = false;
            while j < n {
                let c = bs.byte_at(j);
                if c == 40 {
                    depth += 1;
                    began = true;
                } else if c == 41 {
                    depth -= 1;
                }
                j += 1;
                if began && depth == 0 {
                    break;
                }
            }
            while j < n && bs.byte_at(j) == 32 {
                j += 1;
            }
            start = j;
        } else {
            break;
        }
    }
    let mut i = start;
    while i + 1 < n {
        if bs.byte_at(i) == 32 && bs.byte_at(i + 1) == 123 || bs.byte_at(i) == 59 {
            break;
        }
        i += 1;
    }
    out.push_str(bs.slice(start, i));
    out.push_str(";\n");
}

/// Whether the build lowers bodies to LIR for the LIR check or for a client of it (`SC_LIR`,
/// `Package.lir_out`, hooks that read it: `build_system::ext::reads_ir`).
pub(package) fn lir_requested(pk: &loader::Package) bool {
    return pk.lir_out != null || ext::reads_ir() || stdlib::getenv("SC_LIR") != null;
}

/// Whether module `path` is in `sel`: `1` names every module, else a comma-separated list of module paths
/// (`lir::lower,std::string`).
pub(package) const fn in_list(sel: str, path: str) bool {
    if sel == "1" {
        return true;
    }
    let mut rest = sel;
    for _ in 0..sel.len() + 1 {
        if rest.len() == 0 {
            return false;
        }
        let c = rest.find_byte(b',');
        let item = if c < 0 {
            rest
        } else {
            rest.slice(0, c as usize)
        };
        if item == path {
            return true;
        }
        if c < 0 {
            return false;
        }
        rest = rest.slice(c as usize + 1, rest.len());
    }
    return false;
}

// The LIR of the dyn table `CEmit::dyn_pair_tabs` builds for unit `unit`: `ok` while its unit lowers to
// LIR and every slot so far has LIR; its slots' symbols in table order, each a function or (`data`) a
// table.
struct DynLir {
    pub(package) unit: ModuleId,
    pub(package) ok: bool,
    pub(package) slots: Vector<String>,
    pub(package) data: Vector<bool>,
}

extend DynLir {
    fn new(unit: ModuleId, ok: bool) DynLir {
        return DynLir { unit: unit, ok: ok, slots: Vector::<String>::new(), data: Vector::<bool>::new() };
    }
}

/// The body emitter: per-TU output buffers, the mangler, the dedup gates every demand kind goes
/// through, and the per-body scratch (local names, coalescing, inlining decisions).
pub(package) struct CEmit {
    pub(package) pkg: *const loader::Package,
    /// The LIR lowering of the bodies of the modules whose backend holds BK_LIR; none when no module's
    /// does. It reads what the rendering bound and writes no C.
    pub(package) lir: Option<Box<lw::Lower>>,
    /// Each module's backends (`backends_of`): BK_C, plus BK_LIR where LIR lowers its bodies too.
    pub(package) backends: Vector<u8>,
    snap_out: *mut Vector<mbe::MSub>, // `callee_binds`: where `callee_sym` puts a generic callee's bindings
    // Whether `callee_sym` put them (`snap_out`) and the destination type did not name the receiver
    // instance: the bindings a call without it (`callee_binds`) takes.
    snap_took: bool,
    pub(package) out: String, // the reusable output buffer (caller-owned lifecycle, cleared per TU)
    pub(package) err: str<'static>, // first unsupported-construct reason ("" = ok)
    pub(package) refused: Vector<Refusal>, // every body `emit_fn`/`emit_closure` refused, for the driver's report
    pub(package) mg: mbe::Mangler,
    /// Demand-driven monomorphization: when collecting, every per-instance callee this emitter
    /// spells is queued with its SYMBOL and the substitution chain that spelled it, so a driver
    /// can drain the queue to the closed instance set.
    pub(package) collect_demand: bool,
    pub(package) demand: Vector<Demand>,
    pub(package) glue_envs: Vector<GlueEnv>,
    // The current body returns a fixed array by value (in its carrier, `mret`).
    arr_ret: bool,
    // The current body carries `@tail_call` (`SC_MUSTTAIL` on matching forwarded tail calls).
    cur_tail_call: bool,
    /// Set by the caller before `emit_fn` for a `@noreturn` item: the signature (and so its
    /// prototype) gets the `_Noreturn` specifier; without it -Werror flags the paths behind a
    /// panic as reading uninitialized locals. Cleared on every emission.
    pub(package) noret: bool,
    // Closure env bridge: Core IR closure bodies take captures as TRAILING arg locals, but the C
    // ABI passes one env pointer: locals >= cap_base spell `__env-><name>` while `cap_on` is
    // set (a void zero-param closure's captures start at local 0, so 0 is not a valid sentinel).
    cap_base: u32,
    cap_on: bool,
    // Bit k set: capture k is mutated (an implicit `&mut`) or borrowed (an implicit `&`) by the
    // body, so the env holds a pointer to the captured binding and the body spells it
    // `(*__env-><name>)`.
    cap_mut: u64,
    // Capture `k`'s C name is `cap_pool[cap_off[k] .. cap_off[k] + cap_len[k]]`.
    cap_pool: String,
    cap_off: Vector<u32>,
    cap_len: Vector<u32>,
    /// Out-of-line declarations a body needs BEFORE itself (its `_ret` typedef); caller-cleared.
    pub(package) aux: String,
    /// Closure-env forward typedefs: spliced into the shared header's FORWARD section.
    pub(package) env_fwd: String,
    /// Env structs the DECLARATION pass already defined (embedded in aggregates): skip ours.
    pub(package) env_skip: Map<u64, u64>,
    /// Env structs THIS emitter defined (the late aggregate replay must skip them).
    pub(package) env_hashes: Vector<u64>,
    /// `extern <decl>;` stubs for every static/const item bodies reference (fusion-TU gate).
    pub(package) stat_decls: String,
    pub(package) fn_attrs: String,
    /// The backend table has an entry the build's features hold, and SC_SIMD_SCALAR is not 1:
    /// vector statements go through the planner (`simd_plan`). `simd_trace` (SC_SIMD_TRACE=1) reports
    /// each operation without a native entry.
    pub(package) simd_on: bool,
    /// The bodies this emitter writes keep the struct ABI for `[]mut T` parameters (`split_abi`):
    /// vector-backend entries, whose callers spell their signatures, and every body of a native build,
    /// whose objects define that ABI only.
    pub(package) no_split: bool,
    /// Every body renders, whatever its module's backends: C text no native object replaces (a vector
    /// backend entry's header).
    pub(package) render_all: bool,
    /// The run-time copies of the body being emitted without C (`dispatch_prologue`), the highest level
    /// first, and each one's level (1-based, `simd_levels`, bit 8 set when a higher level does not
    /// contain this one so LIR checks `==` instead of `>=`): its LIR opens with the choice among them.
    pub(package) disp: Vector<String>,
    pub(package) disp_k: Vector<u32>,
    /// Forwarded call texts spelled so far: a call argument whose spelling grew it repeats a call
    /// when spelled twice.
    fwd_spelled: u64,
    simd_trace: bool,
    /// The effective features of the function being emitted (`Package::fn_set`): the planner's.
    pub(package) fs: cf::CpuFeatureSet,
    /// Per local of the body being emitted: the statement of the one `choose` that reads it, when it
    /// is a comparison result nothing else reads (`lane_only`); IR_NONE otherwise. Empty until a
    /// comparison asks. `ml_chunks`: per such local the comparison rendered as lane-mask temps, their
    /// chunk count (0: bits in the local).
    ml_ch: Vector<u32>,
    ml_chunks: Vector<u32>,
    /// Per local: the comparison result it copies when that copy is the one read of both (`let m =
    /// a.lt(b); m.choose(..)`): the `choose` reads the comparison's temps. IR_NONE otherwise.
    ml_alias: Vector<u32>,
    /// Per local: its reads, its one definition (IR_NONE - 1 for several), the statement of its one
    /// read (`mask_red`).
    ml_cnt: Vector<u32>,
    ml_def: Vector<u32>,
    ml_use: Vector<u32>,
    /// Per local: its lane-mask form beyond `lane_only` (`lf_scan`), empty without one.
    ml_lf: Vector<LfMask>,
    /// The program names a vector or mask type (`Package::names_vectors`): `lf_scan` has work.
    vec_prog: bool,
    /// The control flow of the body being emitted (`emit_body_core_o`), for `lane_only`.
    ml_cf: *const cfl::CFlow,
    pub(package) blk_defs: String,
    pub(package) blk_seen: Set<u64>,
    /// The wrappers spelled while a lowering held the LIR (`lir_put` lowers them).
    blk_due: Vector<DefId>,
    dyn_due: Vector<DynDue>, // the dyn tables a body's LIR lowering demanded, emitted when it ends
    dyn_flushing: bool,
    /// Block-wrapper prototypes, one per `sh_blk_k` row (ends in `sh_blk_e2`).
    pub(package) blk_protos: String,
    pub(package) uses_tasks: u8,
    pub(package) stat_seen: Set<u64>,
    /// The referenced items themselves (the definition pass folds each into `<T> <sym> = <v>;`).
    pub(package) stat_items: Vector<StatRef>,
    /// Derived destructor worklist: every `__free__d` symbol bodies referenced, with the resolved
    /// type it destroys (the glue pass emits their definitions, recursing into fields).
    pub(package) glue: Vector<StatRef>,
    pub(package) glue_seen: Set<u64>,
    /// Prototypes for every called EXTERN function (their headers may not be included).
    pub(package) extern_protos: String,
    pub(package) extern_seen: Set<u64>,
    mret: String, // the carrier a body with several stored results or a fixed-array result returns
    /// `SC_DYN_<stem>` typedef blocks (vtable + fat value + inline free) for every dyn stem any
    /// spelling touched; assembled between forward typedefs and aggregate definitions.
    pub(package) dyn_defs: String,
    pub(package) dyn_def_seen: Set<u64>,
    /// Per-coercion thunks (static) + vtable definitions (extern const): exactly one TU owns them.
    pub(package) dyn_tabs: String,
    pub(package) dyn_tab_seen: Set<u64>,
    /// `extern const <stem>__vt <pair>__vtbl;` for every referenced vtable (every TU sees these).
    pub(package) dyn_decls: String,
    /// `type_info::<T>()` sites: each names an exported descriptor group the driver evaluates
    /// through the CTFE static graph and defines once (`__sc_ti__<mangle>`).
    pub(package) ti_reqs: Vector<StatRef>,
    pub(package) ti_seen: Set<u64>,
    /// Custom attribute query (`Reflect::attr` / `attrs` / binder) export requests (`__sc_ca__...`).
    pub(package) ca_reqs: Vector<CustomAttrReq>,
    pub(package) ca_seen: Set<u64>,
    /// Extern fns and statics whose `extern "C" "<header>"` block ships real declarations: the include
    /// supplies them, so a call-site proto would conflict. Keyed (module << 32 | node), driver-filled.
    pub(package) ext_backed: Set<u64>,
    /// Aligned ZST sentinels: one program-level byte per alignment an address-observable ZST
    /// needs (`__sc_zst_<A>`). Every ZST reference of that alignment shares it; the language
    /// permits equal addresses. Definitions land in the instance TU, externs in the protos header.
    pub(package) sent_decls: String,
    pub(package) sent_defs: String,
    pub(package) sent_seen: Set<u64>,
    /// Reusable per-function scratch for structured emission: blocks already spelled, and blocks a
    /// forward goto targets (their label prints when the block is reached). Cleared per body.
    sx_emitted: Vector<bool>,
    sx_lbl: Vector<bool>,
    /// Set by emit_region when it returned by reaching its follow (control can continue past the
    /// region), cleared when it returned by a terminator/transfer. A switch case reads it to decide
    /// whether a trailing `break;` is reachable.
    sx_fell: bool,
    sx_nest: u32, // live depth of the recursive renderers, bounded by RENDER_NEST_MAX
    /// Set during the label-planning pass when the structure would need a `goto` (a cross edge or a
    /// secondary merge the region tree cannot place). Its presence makes the whole body fall back to
    /// the goto layout, so structured output never emits an unplaceable jump.
    sx_goto: bool,
    /// The loop break the arms of the native `switch` being emitted spell as a forward `goto` (a C
    /// `break` there would leave the switch); NONE outside such arms.
    sx_sw_brk: u32,
    /// Per-body local spelling, rebuilt by setup_locals. `sx_coal[l]` is the local `l` coalesces
    /// into (itself when it does not): a transparent `_dst = move _src` where the source is used
    /// nowhere else shares one C variable. `sx_name[l]` is the C identifier for local `l`: the
    /// preserved user name (keyword/collision-disambiguated) or `_N` for temps and return slots.
    sx_coal: Vector<u32>,
    // `sx_nm_pool[sx_nm_off[l] .. +sx_nm_len[l]]`; a zero length spells `_<id>`.
    sx_nm_pool: String,
    sx_nm_off: Vector<u32>,
    sx_nm_len: Vector<u32>,
    /// `sx_used[l]` is false when local `l` is referenced nowhere in the body; its declaration is
    /// then dropped (a dead temporary the plan requires we not emit).
    sx_used: Vector<bool>,
    /// `sx_addr[l]`: the body takes the address of local `l` or of a part of it (`&`, a raw address).
    sx_addr: Vector<bool>,
    /// `sx_rw[l]`: a block `CFlow` reaches writes, views or drops coalesce root `l`
    /// (`mark_reached_writes`).
    sx_rw: Vector<bool>,
    /// `sx_drop[bi]`: block `bi` ends in a drop that emits code (not `drop_emits_nothing`). Set by
    /// `count_all`.
    sx_drop: Vector<bool>,
    /// `sx_uses[l]`, `sx_bare[l]`, `sx_deref[l]`: the operands that read local `l`: all of them, those
    /// that read it whole, and those that read `*l` alone. Set by `count_all`.
    sx_uses: Vector<u32>,
    sx_bare: Vector<u32>,
    sx_deref: Vector<u32>,
    /// `sx_rtrap[r]`: whether rvalue `r`'s own operation can panic (`rv_traps`): 0 not yet asked, 1
    /// no, 2 yes. Sized by `compute_inline`.
    sx_rtrap: Vector<u8>,
    /// `sx_gload[r]`: for the gather of rvalue `r`, the slice load (an rvalue) that defined its index
    /// vector earlier in its block with nothing between that writes memory (`gather_loads`): its lane
    /// loop reads the indexes from that slice. IR_NONE otherwise.
    sx_gload: Vector<u32>,
    /// `sx_inline[l]` is the rvalue that defines a single-use pure temporary whose sole read is
    /// adjacent to its definition (nothing runs between them): the definition statement is skipped
    /// and the rvalue is spelled directly at the read, so `_t = a + b; x = _t;` reads `x = a + b;`.
    /// IR_NONE when local `l` is not inlined. Set by setup_locals; consumed by emit_operand.
    sx_inline: Vector<u32>,
    /// `sx_fuse[l]` is true when local `l` declares at its initializing write instead of up front:
    /// its first write is a plain whole-local store that dominates every access, so `int32_t t; t = 0;`
    /// becomes `int32_t t = 0;`. Set per body from the CFG; `sx_declared[l]` records that the fused
    /// declaration has been emitted (later writes to `l` then spell a plain assignment).
    sx_fuse: Vector<bool>,
    sx_declared: Vector<bool>,
    /// A single-return call whose result is used exactly once, in the continuation block with nothing
    /// effectful before the use, forwards into that use: `_r = f(..); return _r;` reads `return f(..);`.
    /// `sx_call_fwd[l]` marks such a destination; the call terminator writes its `f(..)` spelling into
    /// `sx_call_str[l]` (emitting nothing itself), which the single read then spells in place.
    sx_call_fwd: Vector<bool>,
    // `sx_cs_pool[sx_cs_off[l] .. +sx_cs_len[l]]` is local `l`'s forwarded call text.
    sx_cs_pool: String,
    sx_cs_off: Vector<u32>,
    sx_cs_len: Vector<u32>,
    assert_helpers: u8,
    /// String constants past STR_LIT_MAX bytes the current body spells: `lit_decls` declares each as
    /// a body-scope static array `__sc_lit<constant id>` (constant ids in `lit_ids`), placed ahead of
    /// the body's statements. `lit_on` is set only while a body renders.
    lit_on: bool,
    lit_ids: Vector<u32>,
    lit_decls: String,
    /// One induction update moved into the active C `for` clause.
    sx_skip_place: u32,
    sx_skip_rvalue: u32,
    // Newline offsets of every module source (CSR: per-module ranges into one pool), built on the
    // first assert line lookup: line numbers must not rescan the source per assert site.
    line_pool: Vector<u32>,
    line_off: Vector<u64>,
    // Plain concrete-call symbols per (fm, fnode), valid for one mark_ctx (cleared on change so
    // cross-TU spelling edges still record once per spelling TU). Every body re-spells the same
    // callees; the mangle walk must not repeat per call site.
    // The memo maps the callee key to a slot: `sym_pool[sym_off[slot] .. +sym_len[slot]]` is the
    // symbol, `sym_hash[slot]` its reserved-identifier hash (setup_locals reserves it without a
    // second spelling). Bit 63 of a generic call's slot marks a spelling whose demand is pending
    // (see callee_sym_i).
    sym_memo: Map<u64, u64>,
    sym_memo_ctx: i64,
    /// The extends that make a type conform to an interface (`conf_for_args`), by `conf_key` of the
    /// interface and the target, each `module << 32 | extend` in module and item order; built for
    /// `conf_mods` modules.
    conf_ix: Map<u64, Vector<u64>>,
    conf_mods: usize,
    // The emission's master (`new_like` of a prepared one, `prepare_shared`), whose `conf_ix` this
    // emitter reads: complete before the shards start and written no more. Null: its own.
    base: *const CEmit,
    shared: bool, // `prepare_shared` built this emitter's package tables
    /// The build's features with what they imply (`cf::close`).
    build_fs: cf::CpuFeatureSet,
    sym_pool: String,
    sym_off: Vector<u32>,
    sym_len: Vector<u32>,
    sym_hash: Vector<u64>,
    // Reusable spelling buffers: the statement/place emitters build every C fragment in a
    // temporary String, so the pool keeps their capacity across the whole emission.
    scratch: Vector<String>,
    // Reusable per-function CFG analyses (a CFlow rebuilds in place without allocating).
    cf_pool: Vector<cfl::CFlow>,
    // Per-body u32/bool scratch arrays for the local-analysis passes (setup_locals, fusion,
    // call forwarding): reallocating them for every body dominated the emitter's allocator traffic.
    u32_pool: Vector<Vector<u32>>,
    bool_pool: Vector<Vector<bool>>,
    // Per-(spelling context, module, TypeId) declaration-render memo: `decl_txt[i]` is ty_c's spelling
    // with an empty name, `decl_mode[i]` how the name joins (0 = space, 1 = direct, 2 = not
    // prefix-form: call ty_c). Validated per type by comparing against a real ty_c render, so hits
    // are byte-exact. The first render in each context (`mg.mark_ctx`: a TU) records the type's
    // edge there; setup_locals reserves the spelling's identifiers.
    decl_memo: Map<u64, u64>,
    decl_txt: Vector<String>,
    // `is_destructible` verdicts (1 = needs a free call) of substitution-free types, keyed by the
    // mixed (module, TypeId).
    destr_memo: Map<u64, u64>,
    // The current body's write index (`wx_build`), built on first demand; `setup_locals` drops it.
    // Per local: ST_ASSIGN writes by base in statement order (`wx_wst[wx_woff[l]..wx_woff[l + 1]]`,
    // statement indexes) and one-destination calls into it in block order
    // (`wx_cblk[wx_coff[l]..wx_coff[l + 1]]`, block indexes); per statement its block (`wx_sblk`,
    // ir::IR_NONE when no block holds it).
    wx_on: bool,
    wx_woff: Vector<u32>,
    wx_wst: Vector<u32>,
    wx_coff: Vector<u32>,
    wx_cblk: Vector<u32>,
    wx_sblk: Vector<u32>,
    // The current body's result packs with no C value (`pack_void`), built on first demand;
    // `setup_locals` drops it.
    pv_on: bool,
    pv_void: Vector<bool>,
    decl_mode: Vector<u8>,
    /// Caller-provided CFG for the next `emit_fn` (null = build internally). The drain loop
    /// re-emits one lowered body per instantiation; its CFlow is substitution-independent, so the
    /// driver builds it once per body and lends it here.
    pub(package) cf_ext: *const cfl::CFlow,
    // setup_locals' reserved/assigned identifier sets and distinct local types, cleared per body
    // (capacity retained).
    sx_reserved: Map<u64, u64>,
    sx_assigned: Map<u64, u64>,
    sx_seen_ty: Map<u64, u64>,
    // Fingerprints of demands already queued: many call sites raise the identical
    // (sym, chain, sfx) demand, and a duplicate can never emit anything the first did not.
    pub(package) demand_seen: Set<u64>,
    // Per (module, TypeId): the reserved-set ident hashes of the type's C spelling (CSR pool;
    // empty-env spellings only).
    // setup_locals spells every local's type per body; this makes revisits two pool scans.
    ti_memo2: Map<u64, u64>,
    /// Frontier shard capture: when `sh_on`, every first-claimant emission records (key, buffer
    /// end[s]) so the driver can merge shards into the master CEmit in module order, reproducing
    /// the serial claim history byte-for-byte. Value-vector pairs record post-push lengths.
    pub(package) sh_on: bool,
    pub(package) sh_env_k: Vector<u64>,
    pub(package) sh_env_e: Vector<u32>,
    pub(package) sh_stat_k: Vector<u64>,
    pub(package) sh_stat_v: Vector<u32>,
    pub(package) sh_glue_k: Vector<u64>,
    pub(package) sh_glue_v: Vector<u32>,
    pub(package) sh_ext_k: Vector<u64>,
    pub(package) sh_ext_e: Vector<u32>,
    pub(package) sh_dyd_k: Vector<u64>,
    pub(package) sh_dyd_e: Vector<u32>,
    pub(package) sh_dyt_k: Vector<u64>,
    pub(package) sh_dyt_e: Vector<u32>,
    pub(package) sh_dyt_e2: Vector<u32>,
    pub(package) sh_blk_k: Vector<u64>,
    pub(package) sh_blk_e: Vector<u32>,
    pub(package) sh_blk_e2: Vector<u32>,
    pub(package) sh_sent_k: Vector<u64>,
    pub(package) sh_sent_e: Vector<u32>,
    pub(package) sh_sent_e2: Vector<u32>,
    pub(package) sh_ti_k: Vector<u64>,
    pub(package) sh_ti_v: Vector<u32>,
    pub(package) sh_ca_k: Vector<u64>,
    pub(package) sh_ca_v: Vector<u32>,
    pub(package) sh_aux_k: Vector<u64>,
    pub(package) sh_aux_e: Vector<u32>,
    /// Owner module of every `aux` entry (0xFFFF = shared helper, forward header), parallel to
    /// `sh_aux_k`; and of every `stat_decls` entry (the constant's declaring module), with the
    /// entry's end offset. Both are kept on every emitter, not only shards.
    pub(package) aux_own: Vector<ModuleId>,
    pub(package) stat_end: Vector<u32>,
    /// Owner module of every dyn table (`sh_dyt_k` row): the receiver type's module, else the
    /// interface's. Block wrappers are keyed by their callee's DefId (`sh_blk_k >> 32`).
    pub(package) dyt_own: Vector<ModuleId>,
    /// The table symbol of every dyn table (`sh_dyt_k` row).
    pub(package) dyt_sym: Vector<String>,
    // The LIR of the dyn table `dyn_pair_tabs` builds.
    dyl: DynLir,
    /// Header dependencies bodies added: a `_ret` typedef in module `hdr_k`'s prototype header
    /// names the result carrier whose C name has FNV `hdr_h` (see `Mangler::ret_pack`).
    pub(package) hdr_k: Vector<ModuleId>,
    pub(package) hdr_h: Vector<u64>,
    tid_start: Vector<u32>,
    tid_pool: Vector<u64>,
    /// Emission counters (SC_CEMIT_STATS): declaration planning, rendering, symbol construction.
    pub(package) pr: prb::Probe,
}

/// The substitution env a glue entry was RECORDED under (its type may still name generics).
pub(package) struct GlueEnv {
    pub(package) subs: Vector<mbe::MSub>,
}

/// One static/const definition demanded by an emitted body, keyed for the instance TU.
pub(package) struct StatRef {
    pub(package) em: ModuleId,
    pub(package) def: DefId,
    pub(package) sym: String,
    /// The reference site's local type (pool `em`): what the stub declared, so the definition
    /// must spell the same C type (decl-side types may be unrecorded).
    pub(package) ty: TypeId,
    /// A generic extend constant's instance: each target parameter (`pm`, `pnode`) bound to its
    /// concrete argument (`am`, `at`). Empty for any other item.
    pub(package) args: Vector<mbe::MSub>,
}

/// One demanded custom-attribute static export (`mode`: 0 = `Option<A>`, 1 = `Slice<'static, A>`,
/// 2 = `Slice<'static, AnnotatedItem<A>>`, 3 = `Slice<'static, AnnotatedFn<A, F>>`).
pub(package) struct CustomAttrReq {
    pub(package) em: ModuleId,
    pub(package) def: DefId,
    pub(package) attr_ty: TypeId,
    pub(package) res_ty: TypeId,
    pub(package) mode: u8,
    pub(package) sym: String,
}

/// One demanded per-instance emission: the generic declaration, its C symbol, and the full
/// substitution chain (parent chain + this instance's own bindings, innermost last).
/// A call's generic arguments (`n` types of pool `m` at `at`) passed on to the method an interface
/// method call dispatches to.
pub(package) struct IfTargs<'a> {
    pub(package) m: ModuleId,
    pub(package) at: Slice<'a, TypeId>,
}

pub(package) struct Demand {
    pub(package) def: DefId,
    pub(package) sym: String,
    /// The record-time dedupe key when this demand came through the gated method path (0 =
    /// ungated); the frontier merge re-applies cross-module suppression with it.
    pub(package) dk: u64,
    pub(package) subs: Vector<mbe::MSub>,
    /// The instantiation's closure suffix (receiver-args for methods, targs for fn specs);
    /// hoisted closures of the instance body append it to their symbols.
    pub(package) sfx: String,
    /// A feature clone's set (`clone_set`): the body emits under it instead of its own; empty for
    /// every other demand.
    pub(package) fs: cf::CpuFeatureSet,
}

extend CEmit {
    /// An emitter over `pkg` (which must outlive it) with empty buffers and gates.
    pub(package) fn new(pkg: *const loader::Package) CEmit {
        let pk = unsafe &*pkg;
        return CEmit::make(pkg, mbe::Mangler::new(pkg), backends_of(pk), pk.names_vectors());
    }

    /// An emitter as `new` makes for `proto`'s package (a shard of `proto`'s emission), the package's
    /// constants taken from `proto`.
    pub(package) fn new_like(proto: &CEmit) CEmit {
        let mut c = CEmit::make(proto.pkg, mbe::Mangler::new_like(&proto.mg), proto.backends.clone(), proto.vec_prog);
        c.base = pick::<*const CEmit>(proto.shared, proto, proto.base);
        return c;
    }

    /// A lightweight unused shard placeholder that skips allocating `Lower` and cloning `backends`.
    pub(package) fn new_empty(proto: &CEmit) CEmit {
        let mut c = CEmit::make(proto.pkg, mbe::Mangler::new_like(&proto.mg), Vector::<u8>::new(), proto.vec_prog);
        c.base = pick::<*const CEmit>(proto.shared, proto, proto.base);
        return c;
    }

    /// Whether the C header of an extern block declares item key `k` (`ext_backed`: the master's, for a
    /// shard that reads its tables).
    const fn ext_backs(self: &Self, k: &u64) bool {
        if self.base != null {
            return unsafe (*self.base).ext_backed.contains(k);
        }
        return self.ext_backed.contains(k);
    }

    /// Whether closure environment hash `eh` is already defined (`env_skip`: checks the master's
    /// frozen table as well as any local additions on a shard).
    const fn env_skipped(self: &Self, eh: &u64) bool {
        if self.base != null && unsafe (*self.base).env_skip.contains_key(eh) {
            return true;
        }
        return self.env_skip.contains_key(eh);
    }

    /// Whether this emitter reads its master's package tables (`base`).
    pub(package) const fn shares(self: &Self) bool {
        return self.base != null;
    }

    /// Build the package tables whole (`conf_ix`, `ext_backed` as it stands, the mangler's), for the emitters
    /// `new_like` makes of this one to read instead of each building its own (`Mangler::prepare_shared`).
    pub(package) fn prepare_shared(self: &mut Self) {
        if self.conf_mods != self.p().modules.len() {
            self.index_confs();
        }
        self.mg.prepare_shared();
        self.shared = true;
    }

    fn make(pkg: *const loader::Package, mg0: mbe::Mangler, backends: Vector<u8>, vec_prog: bool) CEmit {
        let mut mg = mg0;
        // The emitted text's type uses decide each unit's definition headers.
        mg.tn_on = true;
        let pk = unsafe &*pkg;
        let simd_on = mg.vec_regs;
        let mut any = false;
        for i in 0..backends.len() {
            any = any || (backends[i] & (BK_LIR | BK_CT)) != 0;
        }
        let lir = if any {
            let mut l = Box::new(
                lw::Lower::new(lay::target_for(pk.arch).ptr as u32, pk.bc_value(BC_OVERFLOW_CHECKS) == 0),
            );
            if !simd_on {
                l.pkg.vec_regs = 0;
            } else {
                l.pkg.vec_regs = mg.vec_reg_bytes as u32;
            }
            lcfg::configure_target(&mut l.pkg, pk.build_target, pk.arch, pk.features, pk.opt, pk.cg, pk.pic);
            l.strict = (pk.cg & bman::CG_STRICT_ALIASING) != 0;
            l.counts = (pk.cg & bman::CG_BLOCK_COUNTS) != 0;
            l.branch_hints = (pk.cg & bman::CG_BRANCH_HINTS) != 0;
            l.sample_profile = (pk.cg & bman::CG_SAMPLE_PROFILE) != 0;
            l.relaxed_acquire = (pk.cg & bman::CG_RELAXED_ACQUIRE) != 0;
            l.rt_counts_mod = pk.rt_counts;
            l.rt_branch_hints_mod = pk.rt_branch_hints;
            l.rt_sampler_mod = pk.rt_sampler;
            // A training run's counts guide the build (`lir::ir::profile_parse`).
            if let Some(path) = stdlib::get_env("SC_PROFILE_USE") {
                switch loader::read_file(&path) {
                    Some(text) => {
                        l.prof = lir_ir::profile_parse(&text);
                    },
                    None => {
                        l.prof_bad = true;
                    },
                }
            }
            for k in 0..pk.simd_levels.len() {
                l.pkg.copy_flags.push(cpu_facts(pk, pk.simd_levels[k]).flags() & lir_ir::CPU_SCALAR);
            }
            l.pkg.sve_byte = sve_byte(pk);
            // The widest registers a body may get: a function's own features, a run-time copy's level.
            l.pkg.vec_max = l.pkg.vec_max.max(cpu_facts(pk, cf::close(cf::join(pk.features, pk.fn_union))).vector);
            for i in 0..pk.simd_levels.len() {
                l.pkg.vec_max = l.pkg.vec_max.max(
                    cpu_facts(pk, cf::close(cf::join(pk.features, pk.simd_levels[i]))).vector,
                );
            }
            // Debug information as the profile asks, relative to this process's directory.
            l.pkg.debug = pk.debug_info;
            if l.pkg.debug {
                l.pkg.comp_dir = process::current_dir().unwrap_or(String::new());
            }
            Option::<Box<lw::Lower>>::Some(l)
        } else {
            Option::<Box<lw::Lower>>::None
        };
        return CEmit {
            pkg: pkg,
            lir: lir,
            backends: backends,
            simd_on: simd_on,
            vec_prog: vec_prog,
            no_split: pk.native,
            simd_trace: stdlib::env_is("SC_SIMD_TRACE", "1"),
            fs: pk.features,
            mg: mg,
            sx_sw_brk: cfl::NONE,
            sx_skip_place: ir::IR_NONE,
            sx_skip_rvalue: ir::IR_NONE,
            sym_memo_ctx: -2,
            build_fs: cf::close(pk.features),
            dyl: DynLir::new(0, false),
            pr: prb::Probe::new(stdlib::getenv("SC_CEMIT_STATS") != null, stdlib::getenv("SC_BUILD_MEM") != null),
        };
    }

    fn cfget(self: &mut Self) cfl::CFlow {
        let c9 = switch self.cf_pool.pop() {
            Some(c) => c,
            None => cfl::CFlow::new_empty(),
        };
        return c9;
    }

    fn cfput(self: &mut Self, cf: cfl::CFlow) {
        self.cf_pool.push(cf);
    }

    fn sget(self: &mut Self) String {
        let s9 = switch self.scratch.pop() {
            Some(s) => s,
            None => String::new(),
        };
        return s9;
    }

    fn sput(self: &mut Self, s: String) {
        let mut s9 = s;
        s9.clear();
        self.scratch.push(s9);
    }
    fn uget(self: &mut Self) Vector<u32>
        panics if true
        ensures |r| r.view().len() == 0
        ensures self.sx_inline.view().len() == old(self.sx_inline.view()).len() && self.sx_rtrap.view().len() == old(self.sx_rtrap.view()).len() && self.sx_uses.view().len() == old(self.sx_uses.view()).len() && self.sx_bare.view().len() == old(self.sx_bare.view()).len() && self.sx_deref.view().len() == old(self.sx_deref.view()).len() && self.sx_drop.view().len() == old(self.sx_drop.view()).len() && self.sx_call_fwd.view().len() == old(self.sx_call_fwd.view()).len() && self.sx_cs_off.view().len() == old(self.sx_cs_off.view()).len() && self.sx_cs_len.view().len() == old(self.sx_cs_len.view()).len()
    {
        let mut v9 = switch self.u32_pool.pop() {
            Some(v) => v,
            None => Vector::<u32>::new(),
        };
        v9.clear_copy();
        return v9;
    }

    fn uput(self: &mut Self, v: Vector<u32>)
        panics if true
        ensures self.sx_inline.view().len() == old(self.sx_inline.view()).len() && self.sx_rtrap.view().len() == old(self.sx_rtrap.view()).len() && self.sx_uses.view().len() == old(self.sx_uses.view()).len() && self.sx_bare.view().len() == old(self.sx_bare.view()).len() && self.sx_deref.view().len() == old(self.sx_deref.view()).len() && self.sx_drop.view().len() == old(self.sx_drop.view()).len() && self.sx_call_fwd.view().len() == old(self.sx_call_fwd.view()).len() && self.sx_cs_off.view().len() == old(self.sx_cs_off.view()).len() && self.sx_cs_len.view().len() == old(self.sx_cs_len.view()).len()
    {
        let mut v9 = v;
        v9.clear_copy();
        self.u32_pool.push(v9);
    }

    fn bget(self: &mut Self) Vector<bool>
        panics if true
        ensures |r| r.view().len() == 0
        ensures self.sx_inline.view().len() == old(self.sx_inline.view()).len() && self.sx_rtrap.view().len() == old(self.sx_rtrap.view()).len() && self.sx_uses.view().len() == old(self.sx_uses.view()).len() && self.sx_bare.view().len() == old(self.sx_bare.view()).len() && self.sx_deref.view().len() == old(self.sx_deref.view()).len() && self.sx_drop.view().len() == old(self.sx_drop.view()).len() && self.sx_call_fwd.view().len() == old(self.sx_call_fwd.view()).len() && self.sx_cs_off.view().len() == old(self.sx_cs_off.view()).len() && self.sx_cs_len.view().len() == old(self.sx_cs_len.view()).len()
    {
        let mut v9 = switch self.bool_pool.pop() {
            Some(v) => v,
            None => Vector::<bool>::new(),
        };
        v9.clear_copy();
        return v9;
    }

    fn bput(self: &mut Self, v: Vector<bool>)
        panics if true
        ensures self.sx_inline.view().len() == old(self.sx_inline.view()).len() && self.sx_rtrap.view().len() == old(self.sx_rtrap.view()).len() && self.sx_uses.view().len() == old(self.sx_uses.view()).len() && self.sx_bare.view().len() == old(self.sx_bare.view()).len() && self.sx_deref.view().len() == old(self.sx_deref.view()).len() && self.sx_drop.view().len() == old(self.sx_drop.view()).len() && self.sx_call_fwd.view().len() == old(self.sx_call_fwd.view()).len() && self.sx_cs_off.view().len() == old(self.sx_cs_off.view()).len() && self.sx_cs_len.view().len() == old(self.sx_cs_len.view()).len()
    {
        let mut v9 = v;
        v9.clear_copy();
        self.bool_pool.push(v9);
    }

    // Feed local type `(m, t)`'s C-spelling identifiers into the reserved set, through the
    // per-type cache when the substitution env is empty. The spelling records no edge: a local
    // the output declares records its own (a zero-sized one is never declared).
    fn reserve_local_ty(self: &mut Self, m: ModuleId, t: TypeId) {
        let cacheable = self.mg.subs.len() == 0;
        let mut key: u64 = 0;
        let mut ei: usize = 0;
        if cacheable {
            if self.tid_start.len() == 0 {
                self.tid_start.push(0);
            }
            key = skey_mix(0, m as u64 << 32 | t as u64);
            if let Some(v) = self.ti_memo2.get(&key) {
                let hit = (*v) as usize;
                for k in *self.tid_start.at(hit)..*self.tid_start.at(hit + 1) {
                    self.sx_reserved.insert(*self.tid_pool.at(k as usize), 1);
                }
                return;
            }
            ei = self.tid_start.len() - 1;
        }
        let mut cs = self.sget();
        self.mg.no_edges = true;
        let okc = self.mg.ctype(m, t, "", &mut cs);
        self.mg.no_edges = false;
        if okc {
            let h0 = self.tid_pool.len();
            collect_ident_hashes(&cs, &mut self.tid_pool);
            for k in h0..self.tid_pool.len() {
                self.sx_reserved.insert(*self.tid_pool.at(k), 1);
            }
            if !cacheable {
                // The tail of the per-type pool serves as scratch: this env's spelling is not cached.
                self.tid_pool.truncate(h0);
            }
        }
        self.sput(cs);
        if cacheable {
            self.tid_start.push(self.tid_pool.len() as u32);
            self.ti_memo2.insert(key, ei as u64);
        }
    }

    // 1-based line of byte offset `pos` in module `m`'s source (line ends strictly before `pos`: `\n`,
    // `\r\n` at its `\n`, or a lone `\r`, as the diagnostics count them).
    fn src_line(self: &mut Self, m: ModuleId, pos: u64) u64 {
        if self.line_off.len() == 0 {
            // Slots for every module; a module's newline table fills on its first lookup (most
            // modules never ask, and scanning every source per emitter was measurable).
            for _mi in 0..self.p().modules.len() {
                self.line_off.push(0xFFFFFFFFFFFFFFFFu64);
                self.line_off.push(0);
            }
        }
        if self.line_off[m as usize * 2] == 0xFFFFFFFFFFFFFFFFu64 {
            let start = self.line_pool.len() as u64;
            let src = self.p().modules.at(m as usize).source.as_str();
            for k in 0..src.len() {
                let c = src.byte_at(k);
                if c == 10 || c == 13 && (k + 1 == src.len() || src.byte_at(k + 1) != 10) {
                    self.line_pool.push(k as u32);
                }
            }
            self.line_off.set(m as usize * 2, start);
            self.line_off.set(m as usize * 2 + 1, self.line_pool.len() as u64);
        }
        let s = self.line_off[m as usize * 2] as usize;
        let mut lo = s;
        let mut hi = self.line_off[m as usize * 2 + 1] as usize;
        while lo < hi {
            let mid = (lo + hi) / 2;
            if self.line_pool[mid] as u64 < pos {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        return 1 + (lo - s) as u64;
    }

    const fn p<'a>(self: &Self) &'a loader::Package {
        return unsafe &*self.pkg;
    }

    // The build's instruction set.
    const fn isa(self: &Self) tgt::Isa {
        return tgt::isa(self.p().arch);
    }

    const fn fail(self: &mut Self, why: str<'static>) bool {
        if self.err.len() == 0 {
            self.err = why;
        }
        return false;
    }

    // `(pm, t)` as a C declarator around `decl`; TYPE_NONE (unit) spells `void`.
    fn ty_c(self: &mut Self, m: ModuleId, t: TypeId, decl: str, out: &mut String) bool {
        if t == TYPE_NONE {
            out.push_str("void");
            if decl.len() != 0 {
                out.push_str(" ");
                out.push_str(decl);
            }
            return true;
        }
        if !self.mg.ctype(m, t, decl, out) {
            return self.fail("ctype");
        }
        return true;
    }

    // `ty_c` of a function's result (`Mangler::ret_ctype`); TYPE_NONE spells `void`.
    fn ret_c(self: &mut Self, m: ModuleId, t: TypeId, decl: str, out: &mut String) bool {
        if t == TYPE_NONE {
            return self.ty_c(m, t, decl, out);
        }
        if !self.mg.ret_ctype(m, t, decl, out) {
            return self.fail("ctype");
        }
        return true;
    }

    // `ty_c` of a parameter (`Mangler::param_ctype`).
    fn param_c(self: &mut Self, m: ModuleId, t: TypeId, decl: str, out: &mut String) bool {
        if !self.mg.param_ctype(m, t, decl, out) {
            return self.fail("ctype");
        }
        return true;
    }

    // Push a demand binding unless it is the identity (a receiver spelled with its own param:
    // `self.method()` inside the generic body): the outer chain already binds it, and an
    // identity entry would make resolution loop.
    // `lim` is the snapshot length where the bind GROUP starts: every payload references the env
    // below the group, never a sibling frame (extend + struct params alias the same spellings).
    fn push_bind(
        self: &Self,
        snap: &mut Vector<mbe::MSub>,
        pm: ModuleId,
        pnode: NodeId,
        am: ModuleId,
        at: TypeId,
        lim: u32,
    ) {
        let y = *self.p().module_ast_const(am).type_at(at);
        if y.kind == TypeKind::TYPE_GENERIC && y.module == pm && y.as_data.decl == pnode {
            return;
        }
        snap.push(mbe::MSub { pm: pm, pnode: pnode, am: am, at: at, lim: lim });
    }

    // Bind the parameters of the conformance of receiver `(rm, rt)` to interface `iface` into `snap`:
    // the extend's from the receiver, then the interface's to the arguments the conformance writes,
    // which name the extend's. `conf` is the conformance extend when the caller chose one among
    // several (`conf_for_args`); node NODE_NONE takes the first (`conform_ext`).
    fn bind_conformance(
        self: &mut Self,
        snap: &mut Vector<mbe::MSub>,
        rm: ModuleId,
        rt: TypeId,
        iface: DefId,
        conf: DefId,
    ) {
        let mut em = conf.module;
        let ext = if conf.node != NODE_NONE {
            conf.node
        } else {
            self.mg.conform_ext(rm, rt, iface, &mut em)
        };
        if ext == NODE_NONE {
            return;
        }
        let y = *self.p().module_ast_const(rm).type_at(rt);
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *self.p().module_ast_const(rm).instance(y.as_data.inst);
            self.bind_recv(snap, em, ext, rm, &it);
        }
        let ea = self.p().module_ast_const(em);
        let itn = ea.ext(ext).extend_def.interface_type;
        if ea.at_const(itn).kind != NodeKind::NODE_TYPE_PATH {
            return;
        }
        let targs = ea.at_const(itn).as_data.type_path.args;
        let igens = self.p().module_ast_const(iface.module).ext(iface.node).interface_def.generics;
        let l0 = snap.len() as u32;
        let mut g: u32 = 0;
        while g < targs.len && g < igens.len {
            let at = ea.type_of(ea.list(targs)[g as usize]);
            if at != TYPE_NONE {
                self.push_bind(
                    snap,
                    iface.module,
                    self.p().module_ast_const(iface.module).list(igens)[g as usize],
                    em,
                    at,
                    l0,
                );
            }
            g += 1;
        }
    }

    // Among several extends conforming resolved receiver `(rm, rt)` to the interface of instance
    // `iit` (arguments in pool `pm`), the one whose interface arguments, under the extend's
    // parameters bound to the receiver, equal `iit`'s: the one the checker admitted the coercion
    // through. Node NODE_NONE when at most one conformance applies (the by-name lookup finds it).
    fn conf_for_args(self: &mut Self, rm: ModuleId, rt: TypeId, pm: ModuleId, iit: &TyInstance) DefId {
        let none = DefId { module: 0, node: NODE_NONE };
        let y = *self.p().module_ast_const(rm).type_at(rt);
        let mut rit = TyInstance { module: y.module, decl: NODE_NONE, n: 0 };
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            rit.decl = y.as_data.decl;
        } else if self.p().module_ast_const(rm).targs_of(rt, &mut rit) {} else if y.kind == TypeKind::TYPE_BUILTIN {
            rit.module = self.p().core_module;
            rit.decl = self.p().builtin_decl(y.builtin());
        }
        if rit.decl == NODE_NONE {
            return none;
        }
        let mut hit = none;
        let mut napply: u32 = 0;
        let cx = if self.base != null {
            self.base
        } else {
            if self.conf_mods != self.p().modules.len() {
                self.index_confs();
            }
            self as *const CEmit
        };
        let key = conf_key(iit.module, iit.decl, rit.module, rit.decl);
        let nx = switch unsafe (*cx).conf_ix.get(&key) {
            Some(v) => v.len(),
            None => 0,
        };
        for xi in 0..nx {
            let e = unsafe (*cx).conf_ix.get(&key).unwrap()[xi];
            let em = (e >> 32) as ModuleId;
            let iid = e as NodeId;
            let da = self.p().module_ast_const(em);
            let ed = da.ext_extend(iid);
            let ir0 = da.resolution_def(ed.interface_type);
            let tg = da.resolution_def(ed.target_type);
            if ir0.module != iit.module || ir0.node != iit.decl || tg.module != rit.module || tg.node != rit.decl {
                continue;
            }
            if rit.n != 0 && !self.mg.ext_applies_inst(em, iid, rm, &rit) {
                continue;
            }
            napply += 1;
            if hit.node != NODE_NONE {
                continue;
            }
            let mut snap = mbe::subs_copy(&self.mg.subs);
            let base = snap.len();
            if rit.n != 0 {
                self.bind_recv(&mut snap, em, iid, rm, &rit);
            }
            for k in base..snap.len() {
                self.mg.push_msub(snap[k]);
            }
            // The conformance's whole argument list, defaults included, as the checker recorded it
            // on the interface path (`dyn I<args>`).
            let dt = da.type_of(ed.interface_type);
            let mut same = dt != TYPE_NONE;
            if same {
                let di = *da.instance(da.type_at(dt).as_data.inst);
                same = di.n == iit.n;
                let mut k: u8 = 0;
                while same && k < di.n {
                    let mut g1 = TYPE_NONE;
                    let mut g2 = TYPE_NONE;
                    same = self.mg.ground(em, di.args[k as usize], pm, &mut g1) && self.mg.ground(
                        pm,
                        iit.args[k as usize],
                        pm,
                        &mut g2,
                    ) && g1 == g2;
                    k += 1;
                }
            }
            self.mg.pop_subs(snap.len() - base);
            if same {
                hit = DefId { module: em, node: iid };
            }
        }
        return pick(napply > 1, hit, none);
    }

    // `conf_ix`: every extend of the package that names an interface by path, by `conf_key`.
    fn index_confs(self: &mut Self) {
        self.conf_ix.clear();
        self.conf_mods = self.p().modules.len();
        for xm in 0..self.conf_mods {
            if !self.p().modules.at(xm).has_ast {
                continue;
            }
            let da = self.p().module_ast_const(xm as ModuleId);
            let items = da.at_const(da.root).as_data.program.items;
            for i in 0..items.len {
                let iid = da.list(items)[i as usize];
                if da.at_const(iid).kind != NodeKind::NODE_EXTEND || self.p().is_gen_tmpl_ext(xm as ModuleId, iid) {
                    continue;
                }
                let ed = da.ext_extend(iid);
                if ed.interface_type == NODE_NONE || da.at_const(ed.interface_type).kind != NodeKind::NODE_TYPE_PATH {
                    continue;
                }
                let ir0 = da.resolution_def(ed.interface_type);
                let tg = da.resolution_def(ed.target_type);
                let key = conf_key(ir0.module, ir0.node, tg.module, tg.node);
                self.conf_ix.entry(key).or_default().push(xm as u64 << 32 | iid as u64);
            }
        }
    }

    // Bind the receiver instance `it` (args in module `am`) to the generics of extend `ext` (declared
    // in module `em`) AND to the struct declaration's own generics: body types reference either decl.
    // An extend whose target is not its parameters in order binds each through the argument that
    // solves it (`xarg_of`): a form's parameter takes the value that inverts it, interned in `am`.
    fn bind_recv(self: &Self, snap: &mut Vector<mbe::MSub>, em: ModuleId, ext: NodeId, am: ModuleId, it: &TyInstance) {
        let g0 = snap.len() as u32;
        let ea = self.p().module_ast_const(em);
        let eg = ea.ext(ext).extend_def.generics;
        let pat = ea.type_of(ea.ext(ext).extend_def.target_type);
        if ext_is_identity(ea, pat, ea, em, ext) {
            let mut gi: u32 = 0;
            while gi < eg.len && gi as u8 < it.n {
                self.push_bind(snap, em, ea.list(eg)[gi as usize], am, it.args[gi as usize], g0);
                gi += 1;
            }
        } else {
            let mut pi = TyInstance {};
            let _ = ea.targs_of(pat, &mut pi);
            let np = ext_arity(ea, ext, pi.n);
            let mut j: u32 = 0;
            while j < np && j < it.n {
                let x = xarg_of(ea, pi.args[j as usize], ea, em, eg);
                let at = it.args[j as usize];
                if x.kind == XA_PARAM {
                    self.push_bind(snap, em, ea.list(eg)[x.par as usize], am, at, g0);
                } else if x.kind == XA_FORM {
                    let gid = ea.list(eg)[x.par as usize];
                    let gbt = self.p().const_param_bt(em, gid);
                    let mut v: i64 = 0;
                    let mut vbt = BuiltinType::BT_COUNT;
                    let mut q = i128::zero();
                    let ptr32 = lay::target_for(self.p().arch).ptr == 4;
                    if self.mg.fold_cval_at(am, at, &mut v, &mut vbt, self.mg.subs.len()) && xarg_solve(
                        &x,
                        cval_exact(v, vbt),
                        gbt,
                        ptr32,
                        &mut q,
                    ) {
                        let ct = unsafe (*self.p().module_ast_ptr(am)).const_value(cval_bits(q), gbt);
                        self.push_bind(snap, em, gid, am, ct, g0);
                    }
                }
                j += 1;
            }
        }
        let ra = self.p().module_ast_const(it.module);
        let sg = ra.ext(it.decl).aggregate.generics;
        let mut gj: u32 = 0;
        while gj < sg.len && gj as u8 < it.n {
            self.push_bind(snap, it.module, ra.list(sg)[gj as usize], am, it.args[gj as usize], g0);
            gj += 1;
        }
    }

    // Is declaration (m, decl) the prelude's type `name`? A user type of that name is not.
    const fn is_prelude(self: &Self, m: ModuleId, decl: NodeId, name: str) bool {
        return self.p().is_prelude_item(DefId { module: m, node: decl }, name);
    }

    // The prelude `str` view type.
    const fn is_str_ty(self: &Self, rm: ModuleId, rt: TypeId) bool {
        let a = self.p().module_ast_const(rm);
        let y = *a.type_at(rt);
        return y.kind == TypeKind::TYPE_STRUCT && self.is_prelude(y.module, y.as_data.decl, "str");
    }

    // The cast that prefixes each operand of comparison `t` over operand type `rt`: an ordered raw-pointer
    // comparison compares addresses as `uintptr_t`, because C defines `<` only within one object.
    const fn ptr_order_cast(self: &Self, rm: ModuleId, rt: TypeId, t: tt::TokenType) str<'static> {
        if rt == TYPE_NONE || t != tt::TokenType::LessThan && t != tt::TokenType::LessThanEqual && t != tt::TokenType::GreaterThan && t != tt::TokenType::GreaterThanEqual {
            return "";
        }
        return mbe::if_s(self.p().module_ast_const(rm).type_at(rt).kind == TypeKind::TYPE_POINTER, "(uintptr_t)", "");
    }

    // The C-visible fixed-array length of the value a place denotes, or -1: the recorded types may
    // say "slice" (a checker coercion), but a FIELD's declared type says what C emitted.
    fn place_c_arr_len(self: &mut Self, b: &ir::CoreBody, plid: ir::PlaceId) i64 {
        let pl = b.place(plid);
        if pl.proj_len == 0 {
            let n = self.arr_n(b, b.local(pl.base).ty);
            if n > 0 {
                return n;
            }
            return 0 - 1;
        }
        let pj = b.proj(pl.proj_start + pl.proj_len - 1);
        if pj.kind != ir::PJ_FIELD {
            return 0 - 1;
        }
        let prev = if pl.proj_len >= 2 {
            b.proj(pl.proj_start + pl.proj_len - 2).ty
        } else {
            b.local(pl.base).ty
        };
        let mut rm = b.module;
        let mut rt = prev;
        self.rty(b, prev, &mut rm, &mut rt);
        self.peel_refs(&mut rm, &mut rt);
        let dm = self.agg_module_res(rm, rt);
        let da = self.p().module_ast_const(dm);
        // Named field: `sub` is the NODE_FIELD. Tuple member: `sub` is NODE_NONE and `data` is the index.
        let ftn = if pj.sub != NODE_NONE {
            if da.at_const(pj.sub).kind != NodeKind::NODE_FIELD {
                return 0 - 1;
            }
            da.at_const(pj.sub).as_data.field.ty
        } else {
            let decl = self.agg_decl_res(rm, rt);
            if decl == NODE_NONE {
                return 0 - 1;
            }
            let ms = da.ext(decl).aggregate.members;
            if pj.data >= ms.len {
                return 0 - 1;
            }
            da.list(ms)[pj.data as usize]
        };
        let ftl = da.type_of(ftn);
        if ftl == TYPE_NONE {
            return 0 - 1;
        }
        let yF = *da.type_at(ftl);
        if yF.kind != TypeKind::TYPE_ARRAY {
            return 0 - 1;
        }
        // A symbolic field length folds under the aggregate instance's arguments.
        let ay = *self.p().module_ast_const(rm).type_at(rt);
        let mut nb: usize = 0;
        if yF.arr_sym() && ay.kind == TypeKind::TYPE_INSTANCE {
            let it = *self.p().module_ast_const(rm).instance(ay.as_data.inst);
            nb = self.mg.push_generics(dm, da.ext(it.decl).aggregate.generics, rm, &it);
        }
        let n = self.mg.arr_len(dm, &yF);
        self.mg.pop_subs(nb);
        if n > 0 {
            return n;
        }
        return 0 - 1;
    }

    // Does argument `i` lose its C slot? Only a BY-VALUE zero-sized argument does: when the
    // callee's declared param is a reference or pointer (a receiver auto-ref), the slot is a real
    // pointer even though the OPERAND is recorded with the value type. Mirrors emit_call_arg's
    // param inspection so caller and callee always agree.
    fn arg_slot_erased(self: &mut Self, b: &ir::CoreBody, callee0: DefId, i: u32, opid: ir::OperandId) bool {
        let aty = b.operand(opid).ty;
        if aty == TYPE_NONE || !self.erased(b, aty) {
            return false;
        }
        if callee0.node == NODE_NONE {
            // Fn-value call: reference params carry reference-typed operands.
            return true;
        }
        let mut callee = callee0;
        if self.mg.in_interface(callee0.module, callee0.node) != NODE_NONE && self.mg.last_method_def.node != NODE_NONE {
            callee = self.mg.last_method_def;
        }
        return self.param_by_value(callee, i, true);
    }

    // The declared type of parameter `i` of function `d`, in the module of `d`; TYPE_NONE when `d` is
    // no function, has no such parameter or leaves it untyped.
    fn param_decl_ty(self: &Self, d: DefId, i: u32) TypeId {
        let fa = self.p().module_ast_const(d.module);
        let fnn = fa.at_const(d.node);
        if fnn.kind != NodeKind::NODE_FUNCTION || i >= fa.ext(d.node).function.params.len {
            return TYPE_NONE;
        }
        let pn = fa.at_const(fa.list(fa.ext(d.node).function.params)[i as usize]);
        if pn.kind != NodeKind::NODE_PARAMETER || pn.as_data.parameter.ty == NODE_NONE {
            return TYPE_NONE;
        }
        return fa.type_of(pn.as_data.parameter.ty);
    }

    // Does parameter `i` of `callee` take its argument by value, not as a reference or pointer (a
    // generic one by its bound type)? `missing` answers for a parameter `param_decl_ty` does not find.
    fn param_by_value(self: &mut Self, callee: DefId, i: u32, missing: bool) bool {
        let pty = self.param_decl_ty(callee, i);
        if pty == TYPE_NONE {
            return missing;
        }
        let mut pk = self.p().module_ast_const(callee.module).type_at(pty).kind;
        if pk == TypeKind::TYPE_GENERIC {
            let mut xm = callee.module;
            let mut xt = pty;
            if self.mg.resolve(callee.module, pty, &mut xm, &mut xt) {
                pk = self.p().module_ast_const(xm).type_at(xt).kind;
            }
        }
        return pk != TypeKind::TYPE_REFERENCE && pk != TypeKind::TYPE_POINTER;
    }

    // Render one call argument with the implicit adjustments the language applies at calls:
    // autoref (`&` when the param is a reference and the arg a value) and Box auto-deref
    // (`b.ptr` bridges Box<T> receivers to T* params).
    fn emit_call_arg(self: &mut Self, b: &ir::CoreBody, callee0: DefId, i: u32, opid: ir::OperandId, dst: &mut String) bool {
        // A nested array passes to a parameter `T const (*)[M]`: ISO C before C23 accepts the
        // `T (*)[M]` of a non-const array only through a cast (`-Wpedantic`).
        let mut rm = b.module;
        let mut rt = b.operand(opid).ty;
        if rt != TYPE_NONE && (callee0.node == NODE_NONE || self.param_decl_kind(callee0, i) == TypeKind::TYPE_ARRAY) {
            self.rty(b, rt, &mut rm, &mut rt);
            let y = *self.p().module_ast_const(rm).type_at(rt);
            if y.kind == TypeKind::TYPE_ARRAY && self.p().module_ast_const(rm).type_at(y.as_data.arr.elem).kind == TypeKind::TYPE_ARRAY {
                dst.push_str("(");
                if !self.mg.param_ctype(rm, y.as_data.arr.elem, "(*)", dst) {
                    return self.fail("ctype");
                }
                dst.push_str(")");
            }
        }
        return self.emit_call_arg_i(b, callee0, i, opid, dst);
    }

    // The type of operand `opid`: a copy or move without one has its place's.
    const fn operand_ty(self: &Self, b: &ir::CoreBody, opid: ir::OperandId) TypeId {
        let op = b.operand(opid);
        if op.ty == TYPE_NONE && (op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE) {
            return b.place(op.data).ty;
        }
        return op.ty;
    }

    // The kind of the declared type of parameter `i` of `d`; `TYPE_NEVER` when it has none.
    fn param_decl_kind(self: &Self, d: DefId, i: u32) TypeKind {
        let pty = self.param_decl_ty(d, i);
        if pty == TYPE_NONE {
            return TYPE_NEVER;
        }
        return self.p().module_ast_const(d.module).type_at(pty).kind;
    }

    fn emit_call_arg_i(self: &mut Self, b: &ir::CoreBody, callee0: DefId, i: u32, opid: ir::OperandId, dst: &mut String) bool {
        // A 128-bit integer by value, which every C signature takes as C's `__int128`
        // (`Mangler::param_ctype`): its limbs converted.
        let k = self.c128_arg(b, callee0, i, opid);
        if k != 0 {
            dst.push_str(mbe::if_s(k == 1, "SC_C128_IN_S(", "SC_C128_IN_U("));
        }
        let ok = self.emit_call_arg_v(b, callee0, i, opid, dst);
        if k != 0 {
            dst.push_str(")");
        }
        return ok;
    }

    // The 128-bit integer kind (`Mangler::c128_kind`) of type `t` of body `b`, 0 for another.
    fn c128_of(self: &Self, b: &ir::CoreBody, t: TypeId) u8 {
        if t == TYPE_NONE {
            return 0;
        }
        let mut rm = b.module;
        let mut rt = t;
        self.rty(b, t, &mut rm, &mut rt);
        return self.mg.c128_kind(rm, rt);
    }

    // The 128-bit integer kind (`c128_of`) of argument operand `opid` of body `b` to parameter `i` of `callee`
    // (none: a function value's), which C takes by value; 0 for another, or a parameter that takes a reference
    // (a reference operand to a parameter by value is the value's).
    fn c128_arg(self: &mut Self, b: &ir::CoreBody, callee: DefId, i: u32, opid: ir::OperandId) u8 {
        let mut rm = b.module;
        let mut rt = self.operand_ty(b, opid);
        if rt == TYPE_NONE {
            return 0;
        }
        self.rty(b, rt, &mut rm, &mut rt);
        let by_val = callee.node == NODE_NONE || self.param_by_value(callee, i, true);
        if !by_val {
            return 0;
        }
        // A reference the call reads the value through (`want_val`).
        for _ in 0..4 {
            let y = *self.p().module_ast_const(rm).type_at(rt);
            if y.kind != TypeKind::TYPE_REFERENCE {
                break;
            }
            let e = y.as_data.elem;
            let mut em = rm;
            let mut et = e;
            if self.mg.resolve(rm, e, &mut em, &mut et) {
                rm = em;
                rt = et;
            } else {
                rt = e;
            }
        }
        return self.mg.c128_kind(rm, rt);
    }

    fn emit_call_arg_v(self: &mut Self, b: &ir::CoreBody, callee0: DefId, i: u32, opid: ir::OperandId, dst: &mut String) bool {
        if callee0.node == NODE_NONE {
            return self.emit_operand(b, opid, dst);
        }
        // A bound-dispatched interface member resolved to a concrete impl: the IMPL's params
        // decide the arg shapes (its `&mut Box<..>` self must not take the auto-deref hop).
        let mut callee = callee0;
        if self.mg.in_interface(callee0.module, callee0.node) != NODE_NONE && self.mg.last_method_def.node != NODE_NONE {
            callee = self.mg.last_method_def;
        }
        let fa = self.p().module_ast_const(callee.module);
        let fnn = fa.at_const(callee.node);
        if fnn.kind == NodeKind::NODE_FUNCTION && i >= fa.ext(callee.node).function.params.len && fa.ext(callee.node).function.is_variadic() {
            return self.emit_vararg(b, opid, dst);
        }
        if self.extern_fn(callee) && self.wrap_ptr(b, b.operand(opid).ty) {
            // C declares the parameter a pointer to the array itself: convert the value.
            dst.push_str("(void *)(");
            let okx = self.emit_operand(b, opid, dst);
            dst.push_str(")");
            return okx;
        }
        if self.extern_fn(callee) && self.void_ptr_param(callee, i) && self.typed_ptr(b, b.operand(opid).ty) {
            // The pointer converts to the declared `void *`, which the C call must spell: the
            // header may declare another pointee (Winsock's `char *` option values).
            dst.push_str("(void *)(");
            let okv = self.emit_operand(b, opid, dst);
            dst.push_str(")");
            return okv;
        }
        let mut want_ref = false;
        let mut want_val = false; // the param takes the VALUE: reference args deref
        let mut param_box = false; // the param's own pointee IS a Box or a generic: no deref hop
        if fnn.kind == NodeKind::NODE_FUNCTION {
            let ps = fa.ext(callee.node).function.params;
            if i < ps.len {
                let pn = fa.at_const(fa.list(ps)[i as usize]);
                if pn.kind == NodeKind::NODE_PARAMETER && pn.as_data.parameter.ty != NODE_NONE {
                    let mut pty = fa.type_of(pn.as_data.parameter.ty);
                    let mut fap = fa;
                    // A GENERIC param decides shapes by its BOUND type under the active
                    // substitution (T = &i64 is a reference param, not a by-value one); an
                    // UNRESOLVED generic decides nothing, so the lowered operand's shape stands.
                    // An associated type (`T::Output`) is known per instance only, like a parameter.
                    if pty != TYPE_NONE && (fap.type_at(pty).kind == TypeKind::TYPE_GENERIC || fap.type_at(pty).kind == TypeKind::TYPE_ASSOC) {
                        let mut xm = callee.module;
                        let mut xt = pty;
                        let grounded = self.mg.resolve(callee.module, pty, &mut xm, &mut xt);
                        let xk = self.p().module_ast_const(xm).type_at(xt).kind;
                        if grounded && xk != TypeKind::TYPE_GENERIC && xk != TypeKind::TYPE_ASSOC {
                            pty = xt;
                            fap = self.p().module_ast_const(xm);
                        } else {
                            pty = TYPE_NONE;
                        }
                    }
                    if pty != TYPE_NONE && fap.type_at(pty).kind != TypeKind::TYPE_REFERENCE && fap.type_at(pty).kind != TypeKind::TYPE_POINTER {
                        want_val = true;
                        // A wide-literal arg into a SCALAR param (a `from` widening shim) fits
                        // one limb by construction.
                        if fap.type_at(pty).kind == TypeKind::TYPE_BUILTIN {
                            // Every unit includes <tgmath.h>, whose math names are type-generic: an
                            // `f32` argument to an `f64` parameter of a function with such a C name (a
                            // binding, or an `@export` of wasm's libm) would call the `float` function,
                            // so the widening is spelled.
                            if fap.type_at(pty).builtin() == BuiltinType::BT_F64 && self.is_f32(
                                b,
                                self.operand_ty(b, opid),
                            ) {
                                dst.push_str("(double)(");
                                let okd = self.emit_operand(b, opid, dst);
                                dst.push_str(")");
                                return okd;
                            }
                            if self.extern_fn(callee) && self.emit_int_arg(b, opid, fap.type_at(pty).builtin(), dst) {
                                return true;
                            }
                            let pbt = fap.type_at(pty).builtin();
                            let abt = self.int_builtin(b, self.operand_ty(b, opid));
                            if self.extern_fn(callee) && b.operand(opid).kind != ir::OP_CONST && abt != pbt && bt_int_width(
                                abt,
                                false,
                            ) != 0 && bt_int_width(pbt, false) != 0 {
                                // An integer value the checker widens to a C function's parameter type
                                // converts explicitly: C would check the call against the value's own type
                                // (`abs` of a `uint8_t` is a -Wabsolute-value warning). A constant is spelled
                                // as a literal of a suitable type already.
                                dst.push_str("(");
                                dst.push_str(mbe::bt_c_decl(pbt));
                                dst.push_str(")(");
                                let okw = self.emit_operand(b, opid, dst);
                                dst.push_str(")");
                                return okw;
                            }
                            let op0 = b.operand(opid);
                            if op0.kind == ir::OP_CONST {
                                let c0 = b.constant(op0.data);
                                if c0.kind == ir::CK_WIDE {
                                    let aW = self.p().module_ast_const(b.module);
                                    let wW = *aW.wide_lits.at(c0.val as usize);
                                    dst.push_str("0x");
                                    dst.push_hex(wW.limbs[0], false);
                                    dst.push_str("ULL");
                                    return true;
                                }
                            }
                        }
                    }
                    if pty != TYPE_NONE && fap.type_at(pty).kind == TypeKind::TYPE_REFERENCE {
                        want_ref = true;
                        let pe = fap.type_at(pty).as_data.elem;
                        if pe != TYPE_NONE && fap.type_at(pe).kind == TypeKind::TYPE_GENERIC {
                            // A generic pointee binds to the argument's own type (a Deref coercion
                            // the checker chose is already in the operand): no hop either.
                            param_box = true;
                        } else if pe != TYPE_NONE && fap.type_at(pe).kind == TypeKind::TYPE_INSTANCE {
                            let pit = *fap.instance(fap.type_at(pe).as_data.inst);
                            param_box = self.is_prelude(pit.module, pit.decl, "Box");
                        }
                    }
                }
            }
        }
        if !want_ref {
            if want_val {
                let aty0 = self.operand_ty(b, opid);
                let mut rm0 = b.module;
                let mut rt0 = aty0;
                self.rty(b, aty0, &mut rm0, &mut rt0);
                if self.p().module_ast_const(rm0).type_at(rt0).kind == TypeKind::TYPE_REFERENCE {
                    dst.push_str("(*");
                    let ok0 = self.emit_operand(b, opid, dst);
                    dst.push_str(")");
                    return ok0;
                }
            }
            return self.emit_operand(b, opid, dst);
        }
        let aty = b.operand(opid).ty;
        let mut rm = b.module;
        let mut rt = aty;
        self.rty(b, aty, &mut rm, &mut rt);
        let mut ay = *self.p().module_ast_const(rm).type_at(rt);
        let mut through_ref = false;
        if ay.kind == TypeKind::TYPE_REFERENCE || ay.kind == TypeKind::TYPE_POINTER {
            // A reference arg may still need the Box hop: peel one level and check.
            let mut em2 = rm;
            let mut et2 = ay.as_data.elem;
            if self.mg.resolve(rm, ay.as_data.elem, &mut em2, &mut et2) {
                let ey = *self.p().module_ast_const(em2).type_at(et2);
                if ey.kind == TypeKind::TYPE_INSTANCE {
                    rm = em2;
                    rt = et2;
                    ay = ey;
                    through_ref = true;
                } else {
                    return self.emit_operand(b, opid, dst);
                }
            } else {
                return self.emit_operand(b, opid, dst);
            }
        }
        // Box<T> receivers deref through their owning pointer.
        if ay.kind == TypeKind::TYPE_INSTANCE {
            let a2 = self.p().module_ast_const(rm);
            let it = *a2.instance(ay.as_data.inst);
            if !param_box && self.is_prelude(it.module, it.decl, "Box") {
                // A folded definition (`&b`) binds looser than the member access.
                let op9 = b.operand(opid);
                let folded = op9.kind != ir::OP_CONST && b.place(op9.data).proj_len == 0 && *self.sx_inline.at(
                    b.place(op9.data).base as usize,
                ) != ir::IR_NONE;
                dst.push_str(mbe::if_s(folded, "(", ""));
                let ok = self.emit_operand(b, opid, dst);
                dst.push_str(mbe::if_s(folded, ")", ""));
                dst.push_str(mbe::if_s(through_ref, "->ptr", ".ptr"));
                return ok;
            }
        }
        if through_ref {
            // An ordinary reference arg passes through.
            return self.emit_operand(b, opid, dst);
        }
        if !self.is_unit(b, aty) && self.erased(b, aty) {
            // A zero-sized receiver/argument taken by reference: no storage exists, so its
            // auto-ref binds to the aligned sentinel.
            return self.zst_sentinel_ref(rm, rt, dst);
        }
        dst.push_str("&");
        return self.emit_operand(b, opid, dst);
    }

    // Unit-typed data carries no C: TYPE_NONE or the void builtin (what generic unit
    // instantiations resolve to).
    fn is_unit(self: &Self, b: &ir::CoreBody, t: TypeId) bool {
        if t == TYPE_NONE {
            return true;
        }
        let y = self.rty_y(b, t);
        if y.kind == TypeKind::TYPE_NEVER {
            // Never-typed temps hold no value (their writers do not return).
            return true;
        }
        return y.kind == TypeKind::TYPE_BUILTIN && y.builtin() == BuiltinType::BT_VOID;
    }

    // A body value with no C storage: unit-like (no value exists) or zero-sized (the value exists
    // but its storage is elided). Both suppress locals, loads, stores, and data movement; a ZST
    // additionally keeps its effects and drops, and its references bind to the aligned sentinel.
    // Raw-kind fast paths keep the (memoized) resolve+layout off scalar and pointer values.
    fn erased(self: &mut Self, b: &ir::CoreBody, t: TypeId) bool {
        if t == TYPE_NONE {
            return true;
        }
        let y = *self.p().module_ast_const(b.module).type_at(t);
        if y.kind == TypeKind::TYPE_BUILTIN {
            // `int` and `nat` exist in ghost code only: a skipped contract's temporaries.
            let bt = y.builtin();
            return bt == BuiltinType::BT_VOID || bt == BuiltinType::BT_INT || bt == BuiltinType::BT_NAT;
        }
        if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_FUNCTION || y.kind == TypeKind::TYPE_DYN {
            return false;
        }
        if y.kind == TypeKind::TYPE_NEVER {
            return true;
        }
        if self.mg.macro_on {
            return false;
        }
        return (self.mg.zclass(b.module, t) & 6) != 0;
    }

    /// Demand the sentinel byte for `align` and spell its name. One byte per alignment program-
    /// wide; every ZST reference of that alignment shares its address.
    pub(package) fn sentinel(self: &mut Self, align: u64, dst: &mut String) {
        let fresh = !self.sent_seen.contains(&align);
        if self.mg.rec_on && self.mg.rec_dup_once(align ^ 18) {
            let mut ev = mbe::RecEv::blank(mbe::RK_ZST);
            ev.a = align as u32;
            self.mg.rec.push(ev);
        }
        if fresh {
            self.sent_seen.insert(align);
            self.sent_decls.push_str("extern unsigned char __sc_zst_");
            self.sent_decls.push_u64(align);
            self.sent_decls.push_str(";\n");
            if align > 1 {
                self.sent_defs.push_str("_Alignas(");
                self.sent_defs.push_u64(align);
                self.sent_defs.push_str(") ");
            }
            self.sent_defs.push_str("unsigned char __sc_zst_");
            self.sent_defs.push_u64(align);
            self.sent_defs.push_str(";\n");
            if self.sh_on {
                self.sh_sent_k.push(align);
                self.sh_sent_e.push(self.sent_decls.len() as u32);
                self.sh_sent_e2.push(self.sent_defs.len() as u32);
            }
        }
        dst.push_str("__sc_zst_");
        dst.push_u64(align);
    }

    /// A reference to a zero-sized value of resolved type `(rm, rt)`: the aligned sentinel as
    /// `void *` (C converts it implicitly to any object-pointer type, so no per-type cast spelling
    /// is needed; ZST loads and stores never dereference it).
    pub(package) fn zst_sentinel_ref(self: &mut Self, rm: ModuleId, rt: TypeId, dst: &mut String) bool {
        let lo = self.mg.layout_sub(rm, rt);
        let mut a9: u64 = 1;
        if lo.ok && lo.align > 1 {
            a9 = lo.align;
        }
        dst.push_str("((void *)&");
        self.sentinel(a9, dst);
        dst.push_str(")");
        return true;
    }

    // Resolve `(b.module, t)` through the substitution env (identity when unbound).
    fn rty(self: &Self, b: &ir::CoreBody, t: TypeId, rm: &mut ModuleId, rt: &mut TypeId) {
        if !self.mg.resolve(b.module, t, rm, rt) {
            *rm = b.module;
            *rt = t;
        }
    }

    // The resolved type of pool type `(b.module, t)`, copied.
    fn rty_y(self: &Self, b: &ir::CoreBody, t: TypeId) Ty {
        let mut rm = b.module;
        let mut rt = t;
        self.rty(b, t, &mut rm, &mut rt);
        return *self.p().module_ast_const(rm).type_at(rt);
    }

    // The element count of `(b.module, t)` when it resolves to an array (a symbolic length folded
    // under the active substitutions); -1 for any other type or a length that does not fold.
    fn arr_n(self: &Self, b: &ir::CoreBody, t: TypeId) i64 {
        let mut rm = b.module;
        let mut rt = t;
        self.rty(b, t, &mut rm, &mut rt);
        let y = *self.p().module_ast_const(rm).type_at(rt);
        if y.kind != TypeKind::TYPE_ARRAY {
            return -1;
        }
        return self.mg.arr_len(rm, &y);
    }

    // Open a drop statement: guarded (`if (_N) { `) when the rewrite's move flag rides args_start.
    fn open_drop_guard(o: &mut String, t: &ir::Terminator) {
        o.push_str("  ");
        if t.args_len == 1 {
            o.push_str("if (_");
            o.push_u64(t.args_start);
            o.push_str(") { ");
        }
    }

    // The number of return slots with a C carrier (zero-sized results have none).
    fn stored_returns(self: &mut Self, b: &ir::CoreBody) u32 {
        let mut n: u32 = 0;
        for r in 0..b.returns {
            if !self.erased(b, b.local(r).ty) {
                n += 1;
            }
        }
        return n;
    }

    // Does drop terminator `t` emit no code? A generic body is elaborated once, so a value of a type
    // parameter (or of an aggregate over one) gets its drop scheduled for every instance; the instance
    // whose concrete type owns nothing (a scalar, a reference, a plain struct) drops as pure control
    // flow. A drop of a concrete type was scheduled because that type owns, and frees something
    // unless every owning member is a zero-length array (it moves, but holds no element). An explicit
    // `.free()` through a pointer frees the pointee: never a no-op.
    fn drop_emits_nothing(self: &mut Self, b: &ir::CoreBody, t: &ir::Terminator) bool {
        let pl = b.place(t.a);
        let a = self.p().module_ast_const(b.module);
        let uk = a.type_at(pl.ty).kind;
        if uk == TypeKind::TYPE_POINTER || uk == TypeKind::TYPE_REFERENCE {
            return false;
        }
        if a.type_concrete(pl.ty) {
            return !self.is_destructible(b.module, pl.ty);
        }
        let mut rm = b.module;
        let mut rt = pl.ty;
        self.rty(b, pl.ty, &mut rm, &mut rt);
        let rk = self.p().module_ast_const(rm).type_at(rt).kind;
        if rk == TypeKind::TYPE_POINTER || rk == TypeKind::TYPE_REFERENCE {
            return true;
        }
        return !self.is_destructible(rm, rt);
    }

    const fn agg_module_res(self: &Self, rm: ModuleId, rt: TypeId) ModuleId {
        let a = self.p().module_ast_const(rm);
        let y = *a.type_at(rt);
        if y.kind == TypeKind::TYPE_INSTANCE {
            return a.instance(y.as_data.inst).module;
        }
        return y.module;
    }
    const fn agg_decl_res(self: &Self, rm: ModuleId, rt: TypeId) NodeId {
        let a = self.p().module_ast_const(rm);
        let y = *a.type_at(rt);
        if y.kind == TypeKind::TYPE_INSTANCE {
            return a.instance(y.as_data.inst).decl;
        }
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            return y.as_data.decl;
        }
        return NODE_NONE;
    }

    // The module whose ast declares the aggregate behind pool type `(b.module, t)` (instances
    // answer their owner), which spells member and variant names.
    fn agg_module(self: &Self, b: &ir::CoreBody, t: TypeId) ModuleId {
        let mut rm = b.module;
        let mut rt = t;
        self.rty(b, t, &mut rm, &mut rt);
        return self.agg_module_res(rm, rt);
    }

    // The aggregate DECL node behind pool type `(b.module, t)` (instances answer the generic decl).
    fn agg_decl(self: &Self, b: &ir::CoreBody, t: TypeId) NodeId {
        let mut rm = b.module;
        let mut rt = t;
        self.rty(b, t, &mut rm, &mut rt);
        return self.agg_decl_res(rm, rt);
    }

    /// Emit `b` as one C function named `name` into the shared buffer. False (with `err`) when the
    /// body leaves the portable subset; the buffer then holds no partial function.
    pub(package) fn emit_fn(self: &mut Self, b: &ir::CoreBody, name: str) bool {
        self.err = "";
        if self.inst_depth() > INST_DEPTH_MAX {
            self.noret = false;
            self.err = inst_depth_why();
            self.refuse(b);
            return false;
        }
        if !self.spells(b.module) {
            // No C: the LIR alone, which chooses among the feature copies at run time (`disp`).
            self.disp.clear();
            self.disp_k.clear();
            self.dispatch_prologue(b, name, false, false, "", false);
            let nr = self.noret;
            self.noret = false;
            if self.lir_on(b.module) {
                self.lir_body(b, name, 0, NODE_NONE, nr);
            }
            self.disp.clear();
            self.disp_k.clear();
            self.pr.count(prb::C_BODIES, 1);
            return true;
        }
        let mark = self.out.len();
        let pm = self.pr.start();
        let d0 = self.pr.ns[prb::P_DECL];
        let a0 = self.pr.an[prb::P_DECL];
        let b0 = self.pr.ab[prb::P_DECL];
        let nr = self.noret;
        let ok = self.emit_fn_inner(b, name);
        self.pr.stop_less(prb::P_RENDER, pm, prb::P_DECL, d0, a0, b0);
        self.noret = false;
        if ok && self.lir_on(b.module) {
            self.lir_body(b, name, 0, NODE_NONE, nr);
        }
        if ok && self.ct_only(b) {
            self.lir_body(b, name, 0, NODE_NONE, nr);
            self.declare_only(mark);
        }
        return self.close_body(b, mark, ok);
    }

    /// Whether module `m`'s bodies render to C (`backends_of`).
    pub(package) const fn renders(self: &Self, m: ModuleId) bool {
        return (self.backends[m as usize] & BK_C) != 0;
    }

    /// Whether this emitter writes C text for module `m`: its bodies render, or every body does
    /// (`render_all`).
    pub(package) const fn spells(self: &Self, m: ModuleId) bool {
        return self.render_all || self.renders(m);
    }

    // Whether LIR lowers what module `m` emits (a `@emit_macro` template is C text only).
    const fn lir_on(self: &Self, m: ModuleId) bool {
        return self.lir.is_some() && !self.mg.macro_on && (self.backends[m as usize] & BK_LIR) != 0;
    }

    // The function the output holds from `mark` on, as its prototype alone (`ct_only`).
    fn declare_only(self: &mut Self, mark: usize) {
        let mut d = String::new();
        proto_of(self.out.as_str().slice(mark, self.out.len()), &mut d);
        self.out.truncate(mark);
        self.out.push_string(&d);
    }

    // Whether body `b` is constant-time (its function's `@constant_time`, a closure's too) and its module
    // lowers only those (BK_CT): LIR lowers it, and its C is its declaration alone.
    fn ct_only(self: &Self, b: &ir::CoreBody) bool {
        return self.ct_def(b.module, b.owner);
    }

    // Whether function `d`, emitted in module `m`, is constant-time and the module lowers only those
    // (`ct_only`): its object entry has the declaration's ABI alone, with no `__r` split (`split_abi`).
    fn ct_def(self: &Self, m: ModuleId, d: DefId) bool {
        if self.lir.is_none() || self.mg.macro_on || (self.backends[m as usize] & (BK_CT | BK_LIR)) != BK_CT || d.node == NODE_NONE {
            return false;
        }
        return self.p().module_ast_const(d.module).attr_of(d.node, AttrKind::ATTR_CONSTANT_TIME) != null;
    }

    // Lower body `b` (symbol `name`; a closure's when `cnode` names it) to LIR with the bindings the
    // rendering used.
    fn lir_body(self: &mut Self, b: &ir::CoreBody, name: str, cm: ModuleId, cnode: NodeId, noret: bool) {
        let mut l = replace(&mut self.lir, Option::<Box<lw::Lower>>::None).unwrap();
        let _ = l.deref_mut().body(self, b, name, cm, cnode, noret);
        self.lir_put(l);
    }

    /// The LIR of a user `free`'s wrapper `sym` for the type `ty` of module `m`: it calls the user body `fb`,
    /// then frees the members `fields` that body leaves.
    pub(package) fn lir_free_wrapper(self: &mut Self, m: ModuleId, ty: TypeId, sym: str, fb: str, fields: []NodeId) {
        if !self.lir_on(m) {
            return;
        }
        let mut l = replace(&mut self.lir, Option::<Box<lw::Lower>>::None).unwrap();
        let _ = l.deref_mut().glue(self, m, ty, sym, fb, fields);
        self.lir_put(l);
    }

    /// The LIR of a test's wrapper (`emit_test_wrapper`).
    pub(package) fn lir_test_wrapper(
        self: &mut Self,
        tm: ModuleId,
        func: NodeId,
        wants: u8,
        fx_init: NodeId,
        fx_free: NodeId,
    ) {
        if !self.lir_on(tm) {
            return;
        }
        let mut l = replace(&mut self.lir, Option::<Box<lw::Lower>>::None).unwrap();
        let _ = l.deref_mut().test_wrapper(self, tm, func, wants, fx_init, fx_free);
        self.lir_put(l);
    }

    /// The LIR of the global test env hooks (`emit_test_genv`).
    pub(package) fn lir_test_genv(self: &mut Self, gm: ModuleId, ginit: NodeId, gfree: NodeId) {
        if !self.lir_on(gm) {
            return;
        }
        let mut l = replace(&mut self.lir, Option::<Box<lw::Lower>>::None).unwrap();
        let _ = l.deref_mut().test_genv(self, gm, ginit, gfree);
        self.lir_put(l);
    }

    /// The LIR of the C entry `main` of main module `m`.
    pub(package) fn lir_main_wrapper(self: &mut Self, m: ModuleId, argv: bool) {
        if !self.lir_on(m) {
            return;
        }
        let mut l = replace(&mut self.lir, Option::<Box<lw::Lower>>::None).unwrap();
        let _ = l.deref_mut().main_wrapper(self, m, argv);
        self.lir_put(l);
    }

    /// The chunk `what` just rendered landed in a TU of module `unit`: the bodies LIR lowered for it are
    /// its, `own` when the chunk is of the module's own items (its TU, not its instance TU).
    pub(package) fn lir_claim(self: &mut Self, unit: u32, what: str, own: bool) {
        if let Some(l) = &mut self.lir {
            l.claim(unit, what, own);
        }
    }

    /// Whether a body lowered since the last claim needs what no object defines (`Lower::take_pend_c`).
    pub(package) const fn lir_take_pend_c(self: &mut Self) bool {
        if let Some(l) = &mut self.lir {
            return l.take_pend_c();
        }
        return false;
    }

    /// Exchange this emitter's lowering caches with set `cc` (`lw::LCaches`); none without a lowering.
    pub(package) fn swap_caches(self: &mut Self, cc: &mut lw::LCaches) {
        if self.lir.is_none() {
            return;
        }
        let mut l = replace(&mut self.lir, Option::<Box<lw::Lower>>::None).unwrap();
        l.deref_mut().swap_caches(cc);
        self.lir = Some(l);
    }

    /// The bodies of this emitter's LIR (0 without a lowering).
    pub(package) const fn lir_bodies(self: &Self) usize {
        if let Some(l) = &self.lir {
            return l.pkg.bodies.len();
        }
        return 0;
    }

    /// Room in this emitter's LIR for at least `n` more bodies, the `lir_bodies` of the shards it absorbs:
    /// geometric growth (`reserve`) avoids reallocating the whole body vector on every drain wave.
    pub(package) fn lir_reserve(self: &mut Self, n: usize) {
        if let Some(l) = &mut self.lir {
            l.pkg.bodies.reserve(n);
        }
    }

    /// Move `other`'s LIR into this emitter's.
    pub(package) fn lir_absorb(self: &mut Self, other: &mut CEmit) {
        if self.lir.is_none() || other.lir.is_none() {
            return;
        }
        let mut a = replace(&mut self.lir, Option::<Box<lw::Lower>>::None).unwrap();
        let mut o = replace(&mut other.lir, Option::<Box<lw::Lower>>::None).unwrap();
        a.deref_mut().absorb(o.deref_mut());
        self.lir = Some(a);
        other.lir = Some(o);
    }

    // Keep a rendered body (counted) or drop its partial output and report the refusal.
    fn close_body(self: &mut Self, b: &ir::CoreBody, mark: usize, ok: bool) bool {
        if !ok {
            self.out.truncate(mark);
            self.refuse(b);
            return false;
        }
        self.pr.count(prb::C_BODIES, 1);
        self.pr.count(prb::C_OUT_BYTES, (self.out.len() - mark) as u64);
        return true;
    }

    // The number of nested instantiations the active substitution chain holds: the binds of one
    // level share one `lim`, the chain length before that level.
    const fn inst_depth(self: &Self) u32 {
        let mut n: u32 = 0;
        for i in 0..self.mg.subs.len() {
            if i == 0 || self.mg.subs.at(i).lim != self.mg.subs.at(i - 1).lim {
                n += 1;
            }
        }
        return n;
    }

    fn refuse(self: &mut Self, b: &ir::CoreBody) {
        let mut m = b.module;
        let mut sp = if b.locals_len() != 0 {
            b.local(0).span
        } else {
            b.block(b.entry).term.span
        };
        if self.err == inst_depth_why() && self.is_std(m) {
            // A growing chain refused inside std is the user's error: report it at the outermost
            // generic parameter the user's code declares in the chain.
            for i in 0..self.mg.subs.len() {
                let sb = *self.mg.subs.at(i);
                if !self.is_std(sb.pm) {
                    m = sb.pm;
                    sp = self.p().module_ast_const(m).at_const(sb.pnode).span;
                    break;
                }
            }
        }
        self.refused.push(Refusal { m: m, start: sp.start, end: sp.end, why: self.err });
    }

    // Whether module `m` belongs to the standard library.
    const fn is_std(self: &Self, m: ModuleId) bool {
        let md = self.p().modules.at(m as usize);
        return md.prelude || md.path.as_str().starts_with("std::");
    }

    /// Finish a function declarator in `o`: the result type `(m, t)` spelled `o[mark..decl]` (then one
    /// space) precedes the declarator `o[decl..]`, unless C spells that type around the name (a
    /// pointer to an array or to a function: `T (*f(void))[N]`); it is then spelled again, around
    /// the declarator.
    fn fn_decl(self: &mut Self, m: ModuleId, t: TypeId, mark: usize, decl: usize, o: &mut String) bool {
        let rs = o.as_str().slice(mark, decl - 1);
        if !rs.ends_with(")") && !rs.ends_with("]") {
            return true;
        }
        let mut d = self.sget();
        d.push_str(o.as_str().slice(decl, o.len()));
        o.truncate(mark);
        let ok = self.mg.ctype(m, t, &d, o);
        self.sput(d);
        return ok;
    }

    // Close the `<name>_ret` typedef in `aux` (owned by module `m`) and open the signature
    // `<name>_ret <fname>(`.
    fn emit_ret_pack_typedef(self: &mut Self, m: ModuleId, tys: &Vector<TypeId>, name: str, fname: str) bool {
        let mut pk = self.sget();
        if !self.mg.ret_pack(m, tys, &mut pk) {
            self.sput(pk);
            return self.fail("ctype");
        }
        self.aux.push_str("typedef struct ");
        self.aux.push_string(&pk);
        self.hdr_dep(m, &pk);
        self.sput(pk);
        self.close_ret_typedef(m, name, fname);
        self.mret.truncate(0);
        self.mret.push_str(name);
        self.mret.push_str("_ret");
        return true;
    }

    fn close_ret_typedef(self: &mut Self, m: ModuleId, name: str, fname: str) {
        self.aux.push_str(" ");
        self.aux.push_str(name);
        self.aux.push_str("_ret;\n");
        self.aux_mark(0, m);
        self.out.push_str(name);
        self.out.push_str("_ret ");
        self.out.push_str(fname);
        self.out.push_str("(");
    }

    fn emit_fn_inner(self: &mut Self, b: &ir::CoreBody, name: str) bool {
        self.arr_ret = false;
        self.cur_tail_call = b.owner.node != NODE_NONE && self.p().module_ast_const(b.owner.module).attr_of(
            b.owner.node,
            AttrKind::ATTR_TAIL_CALL,
        ) != null;
        // A plain function has no captured locals.
        self.cap_on = false;
        let dm = self.pr.start();
        self.setup_locals(b);
        self.pr.stop(prb::P_DECL, dm);
        let mut ok0 = true;
        // The single result's spelling spans `hmark..hdecl` of `out`; `fn_decl` wraps it around the
        // finished declarator when C needs that.
        let mut hmark: usize = 0;
        let mut hdecl: usize = 0;
        let mut hty = TYPE_NONE;
        // A `[]mut T` parameter passes as a `restrict` pointer and a length to `<name>__r`; `<name>`
        // keeps the struct ABI for every caller that does not split (see `split_abi`).
        let split = self.split_abi(b);
        let mut fname = String::new();
        if split {
            fname.push_str(name);
            fname.push_str("__r");
        } else {
            self.decl_name(b, name, &mut fname);
        }
        let mut ret_void = false;
        let hstart = self.out.len();
        if self.fn_attrs.len() != 0 {
            self.out.push_string(&self.fn_attrs);
        }
        let hhead = self.out.len();
        if b.returns > 1 {
            // multi-return: `typedef struct { <t> _0; ... } <name>_ret;` + struct-returning sig.
            // Zero-sized results take no member (their semantic `_N` names survive on the stored
            // ones); a pack with NO stored member returns C void.
            let rmat = self.stored_returns(b);
            if rmat == 0 {
                ret_void = true;
                self.out.push_str("void ");
                self.out.push_str(&fname);
                self.out.push_str("(");
            } else {
                // `<name>_ret` names the result pack every function and function pointer with
                // these results returns (`Mangler::ret_pack`); the prototype header includes its
                // definition, which callers need complete.
                let mut tys = Vector::<TypeId>::new();
                for r in 0..b.returns {
                    tys.push(b.local(r).ty);
                }
                if !self.emit_ret_pack_typedef(b.module, &tys, name, &fname) {
                    return false;
                }
            }
        } else {
            let mut rty = TYPE_NONE;
            if b.returns == 1 {
                rty = b.local(0).ty;
            }
            // A fixed array returned by value returns in its carrier (C cannot return arrays),
            // named `<name>_ret` here (`Mangler::ret_pack`).
            if rty != TYPE_NONE {
                self.arr_ret = self.arr_n(b, rty) > 0;
            }
            if self.arr_ret {
                let mut tys = Vector::<TypeId>::new();
                tys.push(rty);
                if !self.emit_ret_pack_typedef(b.module, &tys, name, &fname) {
                    return false;
                }
            } else {
                if self.noret {
                    self.out.push_str("_Noreturn ");
                }
                if rty != TYPE_NONE && self.erased(b, rty) {
                    // Zero-sized results have no C carrier.
                    rty = TYPE_NONE;
                }
                ret_void = rty == TYPE_NONE;
                hmark = self.out.len();
                let mut out = replace(&mut self.out, String::new());
                ok0 = self.ret_c(b.module, rty, "", &mut out);
                self.out = out;
                self.out.push_str(" ");
                hdecl = self.out.len();
                self.out.push_str(&fname);
                self.out.push_str("(");
                hty = rty;
            }
        }
        if !ok0 {
            return false;
        }
        let mut arrcp = Vector::<u32>::new();
        let mut views = Vector::<u32>::new();
        let mut np9: u32 = 0;
        // The C parameter names, for the dispatch prologue's forwarding call.
        let mut pnames = String::new();
        // A body that copies an array parameter on entry reads the caller's array through a plain
        // pointer: a `restrict` pointer of the same call that writes those bytes would make the
        // copy undefined (C11 6.7.3.1), so such a function declares none.
        let mut has_arr = false;
        for i in 0..b.args {
            let t = b.local(b.returns + i).ty;
            has_arr = has_arr || !self.erased(b, t) && self.arr_n(b, t) > 0;
        }
        for i in 0..b.args {
            let l = (b.returns + i) as usize;
            if self.erased(b, b.local(l as u32).ty) {
                // Zero-sized by-value params take no C parameter.
                continue;
            }
            if np9 != 0 {
                self.out.push_str(", ");
                pnames.push_str(", ");
            }
            np9 += 1;
            if split && self.is_view_mut(b, b.local(l as u32).ty) {
                pnames.format_into("__sc_sp{}, __sc_sn{}", l, l);
                views.push(l as u32);
                let mut out = replace(&mut self.out, String::new());
                let ok = self.split_view_param(b, b.local(l as u32).ty, l as u32, !has_arr, &mut out);
                self.out = out;
                if !ok {
                    return false;
                }
                continue;
            }
            let mut nm = self.sget();
            if !has_arr && self.restrict_param(b, l as u32) {
                nm.push_str("restrict ");
            }
            self.lspell(l as u32, &mut nm);
            // A fixed-array VALUE param: C hands a pointer to the caller's array, so the body
            // works on an entry copy. A write by the body must not reach the caller, and a write
            // to the caller's array during the call (through `&mut self` of the same value, a
            // static) must not reach the body. A 128-bit integer arrives as C's `__int128`: the body
            // reads its limbs.
            if self.arr_n(b, b.local(l as u32).ty) > 0 || self.c128_of(b, b.local(l as u32).ty) != 0 {
                nm.clear();
                ap_name(l as u32, &mut nm);
                arrcp.push(l as u32);
            }
            pnames.push_str(nm.as_str().slice(pick(nm.as_str().starts_with("restrict "), 9usize, 0), nm.len()));
            let mut out = replace(&mut self.out, String::new());
            let ok = self.param_c(b.module, b.local(l as u32).ty, &nm, &mut out);
            self.out = out;
            self.sput(nm);
            if !ok {
                return false;
            }
        }
        if np9 == 0 {
            self.out.push_str("void");
        }
        {
            // A DEFINED variadic keeps its `...` tail (va_start in a fixed-args fn is a C error).
            let on9 = self.p().module_ast_const(b.owner.module).at_const(b.owner.node);
            if on9.kind == NodeKind::NODE_FUNCTION && self.p().module_ast_const(b.owner.module).ext(b.owner.node).function.is_variadic() && np9 != 0 {
                self.out.push_str(", ...");
            }
        }
        self.out.push_str(")");
        if hdecl != 0 {
            let mut out = replace(&mut self.out, String::new());
            let okd = self.fn_decl(b.module, hty, hmark, hdecl, &mut out);
            self.out = out;
            if !okd {
                return false;
            }
        }
        if split && !self.split_entry(b, name, &fname, ret_void, hstart, hhead) {
            return false;
        }
        self.out.push_str(" {\n");
        if (self.p().module_ast_const(b.owner.module).unsafe_claims(b.owner.node) & UNSAFE_NAKED) != 0 {
            return self.emit_naked_body(b, &fname, hstart, hhead);
        }
        self.dispatch_prologue(b, name, split, ret_void, &pnames, true);
        for k in 0..views.len() {
            // The body reads the view through its usual local.
            let l = views[k];
            let mut nm3 = self.sget();
            self.lspell(l, &mut nm3);
            self.out.push_str("  ");
            let mut out = replace(&mut self.out, String::new());
            let ok = self.ty_c(b.module, b.local(l).ty, &nm3, &mut out);
            self.out = out;
            self.sput(nm3);
            if !ok {
                return false;
            }
            self.out.push_str(" = { .ptr = __sc_sp");
            self.out.push_u64(l);
            self.out.push_str(", .len = __sc_sn");
            self.out.push_u64(l);
            self.out.push_str(" };\n");
        }
        if !self.arr_param_copies(b, &arrcp) {
            return false;
        }
        return self.emit_body_core(b);
    }

    // The entry copies of the fixed-array value params `arrcp`: each `__sc_ap<local>` C parameter (a
    // pointer to the caller's array) is copied into the local the body reads; a 128-bit integer's (C's
    // `__int128`) is converted into its limbs.
    fn arr_param_copies(self: &mut Self, b: &ir::CoreBody, arrcp: &Vector<u32>) bool {
        for k in 0..arrcp.len() {
            let l = arrcp[k];
            let mut nm2 = String::new();
            self.lspell(l, &mut nm2);
            let mut ts2 = String::new();
            if !self.ty_c(b.module, b.local(l).ty, &nm2, &mut ts2) {
                return false;
            }
            self.out.push_str("  ");
            self.out.push_string(&ts2);
            if self.c128_of(b, b.local(l).ty) != 0 {
                self.out.push_str(" = SC_C128_OUT(");
                ts2.clear();
                if !self.ty_c(b.module, b.local(l).ty, "", &mut ts2) {
                    return false;
                }
                self.out.push_string(&ts2);
                self.out.push_str(", ");
                ap_name(l, &mut self.out);
                self.out.push_str(");\n");
                continue;
            }
            self.out.push_str(";\n  memcpy(&");
            self.out.push_string(&nm2);
            self.out.push_str(", ");
            let mut ap = String::new();
            ap_name(l, &mut ap);
            self.out.push_string(&ap);
            self.out.push_str(", sizeof(");
            self.out.push_string(&nm2);
            self.out.push_str("));\n");
        }
        return true;
    }

    // The context operation (`lir::ir::SYS_CTXSWAP`, `SYS_CTXENTRY`) naked function `b` calls, or NONE16
    // (`tc_check_naked`): read from its Core IR, as its syntax is released.
    fn ctx_prim_of(self: &Self, b: &ir::CoreBody) u16 {
        for bi in 0..b.blocks_len() {
            let t = b.block(bi as u32).term;
            if t.kind != ir::TM_CALL || t.callee.node == NODE_NONE {
                continue;
            }
            let fa = self.p().module_ast_const(t.callee.module);
            let cn = fa.at_const(t.callee.node);
            if cn.kind != NodeKind::NODE_FUNCTION {
                continue;
            }
            let sp = fa.at_const(fa.ext(t.callee.node).function.name).as_data.name.text;
            let nm = self.p().modules.at(t.callee.module as usize).source.as_str().slice(
                sp.start as usize,
                sp.end as usize,
            );
            if nm == "sc_sys_ctx_swap" {
                return lir_ir::SYS_CTXSWAP;
            }
            if nm == "sc_sys_ctx_entry" {
                return lir_ir::SYS_CTXENTRY;
            }
        }
        return NONE16;
    }

    // The body of naked function `b`: its `asm` statements alone, as basic assembly (`tc_check_naked`),
    // then a guard that stops a C compiler without naked functions, which would add a prologue.
    fn emit_naked_body(self: &mut Self, b: &ir::CoreBody, fname: str, hstart: usize, hhead: usize) bool {
        let src = self.p().modules.at(b.owner.module as usize).source.as_str();
        let op = self.ctx_prim_of(b);
        if op != NONE16 {
            // A context primitive: no C definition, but the declaration (the signature at `hhead`, without
            // the attributes at `hstart` and the ` {` that opened the body), then file-scope assembly of
            // `fname` per object format (`target::ctxswitch`), what the native backend assembles.
            let head = String::from_str(self.out.as_str().slice(hhead, self.out.len() - 3));
            self.out.truncate(hstart);
            self.out.push_string(&head);
            self.out.push_str(";\n");
            let mut text = String::new();
            for k in 0..3u8 {
                self.out.push_str(
                    if k == 0 {
                        "#if defined(__APPLE__)\n"
                    } else if k == 1 {
                        "#elif defined(_WIN32)\n"
                    } else {
                        "#else\n"
                    },
                );
                text.truncate(0);
                ctxs::text(
                    op,
                    self.p().arch,
                    if k == 0 {
                        asmr::FMT_MACHO
                    } else if k == 1 {
                        asmr::FMT_COFF
                    } else {
                        asmr::FMT_ELF
                    },
                    fname,
                    &mut text,
                );
                self.out.push_str("__asm__(");
                push_c_asm_str(&text, &mut self.out);
                self.out.push_str(");\n");
            }
            self.out.push_str("#endif\n");
            return true;
        }
        for i in 0..b.asms.len() {
            let t = b.asms.at(i).template;
            self.out.push_str("  __asm__ volatile (");
            push_c_asm_str(src.slice(t.start as usize, t.end as usize), &mut self.out);
            self.out.push_str(");\n");
        }
        self.out.push_str(
            "}\n#if !defined(__clang__) && !(defined(__GNUC__) && __GNUC__ >= 8 && defined(__x86_64__))\n#error \"'@unsafe(naked)' needs Clang, or GCC 8 or later on x86-64\"\n#endif\n",
        );
        return true;
    }

    // Whether `(b.module, t)` resolves to the prelude `[]mut T` view (`SliceMut<T>`).
    fn is_view_mut(self: &Self, b: &ir::CoreBody, t: TypeId) bool {
        if t == TYPE_NONE {
            return false;
        }
        let mut rm = b.module;
        let mut rt = t;
        self.rty(b, t, &mut rm, &mut rt);
        let y = *self.p().module_ast_const(rm).type_at(rt);
        if y.kind != TypeKind::TYPE_INSTANCE {
            return false;
        }
        let it = *self.p().module_ast_const(rm).instance(y.as_data.inst);
        return self.is_prelude(it.module, it.decl, "SliceMut");
    }

    // Does body `b` take a `[]mut T` by value? Its definition `<name>__r` then receives each one as a
    // `restrict` element pointer and a length: the view is exclusive for the call, as a `&mut T` is,
    // and C may keep its elements in registers across stores through other pointers. Not for an
    // extern or variadic definition, a vector-backend entry or a macro template, whose C signatures
    // other code spells.
    fn split_abi(self: &mut Self, b: &ir::CoreBody) bool {
        if self.no_split || self.mg.macro_on || self.ct_only(b) {
            return false;
        }
        let fnn = self.p().module_ast_const(b.owner.module).at_const(b.owner.node);
        if fnn.kind != NodeKind::NODE_FUNCTION || self.p().module_ast_const(b.owner.module).ext(b.owner.node).function.is_extern() || self.p().module_ast_const(
            b.owner.module,
        ).ext(b.owner.node).function.is_variadic() {
            return false;
        }
        for i in 0..b.args {
            let ty = b.local(b.returns + i).ty;
            if !self.erased(b, ty) && self.is_view_mut(b, ty) {
                return true;
            }
        }
        return false;
    }

    // Does a direct call of `callee` reach a definition `split_abi` splits once it passes a view? A
    // function with a body, not extern, variadic, `@blocking` (its wrapper keeps the struct ABI) or a
    // vector-backend entry. Otherwise the call keeps the struct ABI, which every definition provides.
    fn split_callee(self: &mut Self, callee: DefId) bool {
        if self.no_split || self.mg.macro_on || callee.node == NODE_NONE || self.blocking_callee(callee) {
            return false;
        }
        let mut c = callee;
        if self.mg.in_interface(callee.module, callee.node) != NODE_NONE && self.mg.last_method_def.node != NODE_NONE {
            c = self.mg.last_method_def;
        }
        let ca = self.p().module_ast_const(c.module);
        let fnn = ca.at_const(c.node);
        if fnn.kind != NodeKind::NODE_FUNCTION || ca.ext(c.node).function.is_extern() || ca.ext(c.node).function.is_variadic() || ca.ext(
            c.node,
        ).function.body == NODE_NONE || self.ct_def(c.module, c) {
            return false;
        }
        return ca.attr_of(c.node, AttrKind::ATTR_SIMD_IMPL) == null;
    }

    // Does argument `i` (operand `opid`) of a direct call of `callee0` pass a `[]mut T` by value, the
    // parameter `split_abi` splits? Mirrors `emit_call_arg`: a reference or pointer parameter takes
    // the argument's address instead.
    fn split_arg(self: &mut Self, b: &ir::CoreBody, callee0: DefId, i: u32, opid: ir::OperandId) bool {
        if !self.is_view_mut(b, b.operand(opid).ty) {
            return false;
        }
        let mut callee = callee0;
        if self.mg.in_interface(callee0.module, callee0.node) != NODE_NONE && self.mg.last_method_def.node != NODE_NONE {
            callee = self.mg.last_method_def;
        }
        return self.param_by_value(callee, i, false);
    }

    // Whether parameter local `l` is a `&mut T` (non-ZST `T`) the body does not write, which C spells
    // `restrict` unless the function has a fixed-array value parameter (`emit_fn_inner`): a `&mut T` is
    // exclusive for the whole call, so C may keep its referent's fields in registers across stores through
    // other pointers. A parameter the body writes (a `mut` one, or one a tail call to itself stores into)
    // is not: C leaves a store of one `restrict` parameter's value into another undefined. Zero-sized
    // referents are excluded: two ZST fields or sentinels share one address, violating C's `restrict`.
    fn restrict_param(self: &mut Self, b: &ir::CoreBody, l: u32) bool {
        if l < b.returns || l >= b.returns + b.args {
            return false;
        }
        let mut rm = b.module;
        let mut rt = b.local(l).ty;
        self.rty(b, rt, &mut rm, &mut rt);
        let py = *self.p().module_ast_const(rm).type_at(rt);
        return py.kind == TypeKind::TYPE_REFERENCE && py.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 && !b.local(l).is_mutable && !self.mg.is_zst(
            rm,
            py.as_data.elem,
        );
    }

    // Spell `[]mut T` parameter local `l` of type `(b.module, t)` as the two C parameters it passes
    // in: `<T> *restrict __sc_sp<l>, size_t __sc_sn<l>` (the `ptr` field's type under the instance). A
    // function with a fixed-array value parameter passes `restrict_ok` false: no `restrict` (`has_arr`
    // in `emit_fn_inner`).
    fn split_view_param(self: &mut Self, b: &ir::CoreBody, t: TypeId, l: u32, restrict_ok: bool, o: &mut String) bool {
        let mut rm = b.module;
        let mut rt = t;
        self.rty(b, t, &mut rm, &mut rt);
        let y = *self.p().module_ast_const(rm).type_at(rt);
        let it = *self.p().module_ast_const(rm).instance(y.as_data.inst);
        let da = self.p().module_ast_const(it.module);
        let f0 = da.list(da.ext(it.decl).aggregate.members)[0];
        let fty = da.type_of(da.at_const(f0).as_data.field.ty);
        let nb = self.mg.push_generics(it.module, da.ext(it.decl).aggregate.generics, rm, &it);
        let elem = da.type_at(fty).as_data.elem;
        let mut d = self.sget();
        d.push_str(mbe::if_s(restrict_ok && !self.mg.is_zst(it.module, elem), "restrict ", ""));
        d.push_str("__sc_sp");
        d.push_u64(l);
        let ok = self.mg.ctype(it.module, fty, &d, o);
        self.sput(d);
        self.mg.pop_subs(nb);
        o.push_str(", size_t __sc_sn");
        o.push_u64(l);
        return ok;
    }

    // Ahead of the split definition whose finished declarator is `out[hhead..]` (its attributes start
    // at `hstart`), write the prototype of `fname` and the struct-ABI entry `name`, which every other
    // caller reaches (function values, vtables, `@export`, unsplit calls): `<decl of name>(<the
    // struct parameters>) { return fname(a.ptr, a.len, ..); }`, both on the chunk's first line, which
    // `proto_of` turns into the chunk's prototype line. The entry takes no attributes: a prototype
    // must not carry them.
    fn split_entry(
        self: &mut Self,
        b: &ir::CoreBody,
        name: str,
        fname: str,
        ret_void: bool,
        hstart: usize,
        hhead: usize,
    ) bool {
        let mut hdr = self.sget();
        hdr.push_str(self.out.as_str().slice(hhead, self.out.len()));
        let mut pre = self.sget();
        pre.push_string(&hdr);
        // One line: the driver pairs a chunk with its first line's prototypes.
        pre.push_str("; ");
        // The declarator `fname(..)` in the header: its parameter list closes at the matching paren.
        let mut fk = String::from_str(fname);
        fk.push_str("(");
        let mut i0 = 0 as usize;
        while i0 + fk.len() <= hdr.len() && hdr.as_str().slice(i0, i0 + fk.len()) != fk.as_str() {
            i0 += 1;
        }
        if i0 + fk.len() > hdr.len() {
            self.sput(hdr);
            self.sput(pre);
            return self.fail("split-entry");
        }
        let mut i1 = i0 + fk.len();
        let mut depth: u32 = 1;
        while i1 < hdr.len() && depth != 0 {
            let c = hdr.as_str().byte_at(i1);
            if c == 40 {
                depth += 1;
            } else if c == 41 {
                depth -= 1;
            }
            i1 += 1;
        }
        pre.push_str(hdr.as_str().slice(0, i0));
        self.decl_name(b, name, &mut pre);
        pre.push_str("(");
        let mut args = self.sget();
        let mut np: u32 = 0;
        for i in 0..b.args {
            let l = (b.returns + i) as usize;
            let ty = b.local(l as u32).ty;
            if self.erased(b, ty) {
                continue;
            }
            if np != 0 {
                pre.push_str(", ");
                args.push_str(", ");
            }
            let mut an = self.sget();
            an.push_str("__sc_a");
            an.push_u64(np);
            np += 1;
            if !self.param_c(b.module, ty, &an, &mut pre) {
                self.sput(an);
                self.sput(args);
                self.sput(hdr);
                self.sput(pre);
                return false;
            }
            args.push_string(&an);
            if self.is_view_mut(b, ty) {
                args.push_str(".ptr, ");
                args.push_string(&an);
                args.push_str(".len");
            }
            self.sput(an);
        }
        if np == 0 {
            pre.push_str("void");
        }
        pre.push_str(")");
        pre.push_str(hdr.as_str().slice(i1, hdr.len()));
        pre.push_str(" {\n  ");
        if !ret_void {
            pre.push_str("return ");
        }
        pre.push_str(fname);
        pre.push_str("(");
        pre.push_string(&args);
        pre.push_str(");\n}\n");
        self.out.insert_str(hstart, &pre);
        self.sput(args);
        self.sput(hdr);
        self.sput(pre);
        return true;
    }

    // The declarator name of body `b`'s C symbol `name` into `o`. An `@export` symbol is parenthesized:
    // it may be a function-like macro of an included header, which must not expand in the definition or
    // its prototype.
    fn decl_name(self: &Self, b: &ir::CoreBody, name: str, o: &mut String) {
        let pinned = self.p().module_ast_const(b.owner.module).attr_of(b.owner.node, AttrKind::ATTR_EXPORT) != null;
        if pinned {
            o.push_str("(");
        }
        o.push_str(name);
        if pinned {
            o.push_str(")");
        }
    }

    // A name the generated C owns: one with `__` (item, glue, vtable, environment and runtime symbols
    // join their parts with it), `_` and an uppercase letter (C reserves it, as for `_WIN32`), or a
    // type name the body spells without a local of that type (`str`, `size_t`, `uint8_t`, ..).
    const fn generated_spelling(s: str) bool {
        if s.len() > 1 && s.byte_at(0) == 95 && (s.byte_at(1) == 95 || s.byte_at(1) >= 65 && s.byte_at(1) <= 90) {
            return true;
        }
        if s.contains("__") {
            return true;
        }
        return s == "str" || s.ends_with("_t") && (s.starts_with("int") || s.starts_with("uint") || s == "size_t" || s == "ptrdiff_t");
    }

    // A name that would collide with the `_N` temp spelling: `_` followed by only digits.
    const fn templike(s: str) bool {
        if s.len() < 2 || s.byte_at(0) != 95 {
            return false;
        }
        for i in 1..s.len() {
            let c = s.byte_at(i);
            if c < 48 || c > 57 {
                return false;
            }
        }
        return true;
    }

    // Count one reference to place `pid`'s base into refs (and a definition into defs when it is a
    // whole-local assignment target).
    const fn count_place(
        self: &Self,
        b: &ir::CoreBody,
        pid: ir::PlaceId,
        is_def: bool,
        refs: &mut Vector<u32>,
        defs: &mut Vector<u32>,
    ) {
        let pl = b.place(pid);
        refs.set(pl.base as usize, *refs.at(pl.base as usize) + 1);
        if is_def && pl.proj_len == 0 {
            defs.set(pl.base as usize, *defs.at(pl.base as usize) + 1);
        }
    }

    // A rvalue with no side effect: its store can be dropped when the destination is never read.
    const fn pure_rvalue(k: u8) bool {
        return k == ir::RV_USE || k == ir::RV_UNARY || k == ir::RV_BINARY || k == ir::RV_REF || k == ir::RV_ADDR || k == ir::RV_LEN || k == ir::RV_DISCRIMINANT || k == ir::RV_REPEAT || k == ir::RV_AGGREGATE;
    }

    // One pass over the body for every per-local counter: reference/definition counts (never
    // under-counting a use, so a coalesce guarded by `refs[src] == 1` is safe), the operand counts
    // (`sx_uses`, `sx_bare`, `sx_deref`), read counts (a taken address counts; over-counting only
    // keeps more locals live), the hard-write flag (a whole-local write whose value must land: a call
    // destination or a side-effecting rvalue), and the drops that emit code (`sx_drop`). A local with
    // no reads and no hard write is dead.
    fn count_all(
        self: &mut Self,
        b: &ir::CoreBody,
        refs: &mut Vector<u32>,
        defs: &mut Vector<u32>,
        reads: &mut Vector<u32>,
        hardw: &mut Vector<bool>,
    ) {
        let n = b.locals_len();
        self.sx_uses.clear();
        self.sx_bare.clear();
        self.sx_deref.clear();
        self.sx_uses.resize_default(n);
        self.sx_bare.resize_default(n);
        self.sx_deref.resize_default(n);
        for o in 0..b.operands_len() {
            let op = b.operand(o as u32);
            if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
                let pl = b.place(op.data);
                let base = pl.base as usize;
                refs.set(base, refs[base] + 1);
                self.sx_uses.set(base, self.sx_uses[base] + 1);
                reads.set(base, reads[base] + 1);
                if pl.proj_len == 0 {
                    self.sx_bare.set(base, self.sx_bare[base] + 1);
                } else if pl.proj_len == 1 && b.proj(pl.proj_start).kind == ir::PJ_DEREF {
                    self.sx_deref.set(base, self.sx_deref[base] + 1);
                }
            }
        }
        for si in 0..b.stmts_len() {
            let s = b.stmt(si as u32);
            if s.kind == ir::ST_ASSIGN {
                self.count_place(b, s.place, true, refs, defs);
                let pl = b.place(s.place);
                let rv = b.rvalue(s.rvalue);
                if pl.proj_len != 0 {
                    reads.set(pl.base as usize, *reads.at(pl.base as usize) + 1);
                } else if !CEmit::pure_rvalue(rv.kind) {
                    hardw.set(pl.base as usize, true);
                }
                if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR || rv.kind == ir::RV_LEN || rv.kind == ir::RV_DISCRIMINANT || rv.kind == ir::RV_SLICE {
                    self.count_place(b, rv.a, false, refs, defs);
                    let rb = b.place(rv.a).base as usize;
                    reads.set(rb, *reads.at(rb) + 1);
                }
            }
        }
        self.sx_drop.clear();
        for bi in 0..b.blocks_len() {
            let t = b.block(bi as u32).term;
            let drop = t.kind == ir::TM_DROP && !self.drop_emits_nothing(b, &t);
            self.sx_drop.push(drop);
            if drop {
                self.count_place(b, t.a, false, refs, defs);
                reads.set(b.place(t.a).base as usize, *reads.at(b.place(t.a).base as usize) + 1);
                if t.args_len == 1 {
                    // A guarded drop reads its move flag (a local carried on args_start, not a place).
                    reads.set(t.args_start as usize, *reads.at(t.args_start as usize) + 1);
                }
            } else if t.kind == ir::TM_GOTO && t.a != ir::IR_NONE && b.operand(t.a).kind != ir::OP_CONST {
                // A bounds check `bce` folded keeps its condition operand for re-proof; no C reads
                // it, so the condition's store is dead unless something else reads it.
                let pl = b.place(b.operand(t.a).data);
                let base = pl.base as usize;
                refs.set(base, refs[base] - 1);
                self.sx_uses.set(base, self.sx_uses[base] - 1);
                reads.set(base, reads[base] - 1);
                if pl.proj_len == 0 {
                    self.sx_bare.set(base, self.sx_bare[base] - 1);
                } else if pl.proj_len == 1 && b.proj(pl.proj_start).kind == ir::PJ_DEREF {
                    self.sx_deref.set(base, self.sx_deref[base] - 1);
                }
            } else if t.kind == ir::TM_CALL {
                for d in 0..t.dests_len {
                    self.count_place(b, b.dest_arg((t.dests_start + d) as usize), true, refs, defs);
                    let pl = b.place(b.dest_arg((t.dests_start + d) as usize));
                    if pl.proj_len != 0 {
                        reads.set(pl.base as usize, *reads.at(pl.base as usize) + 1);
                    } else {
                        hardw.set(pl.base as usize, true);
                    }
                }
            }
        }
    }

    // Reserve the source name of item `node` (a referenced function/const/type/variant): a local
    // reusing it would hide the global.
    fn reserve_item(self: &mut Self, m: ModuleId, node: NodeId) {
        if node == NODE_NONE {
            return;
        }
        let a = self.p().module_ast_const(m);
        let nd = a.at_const(node);
        let mut nn = NODE_NONE;
        if nd.kind == NodeKind::NODE_FUNCTION {
            nn = a.ext_name(node);
        } else if nd.kind == NodeKind::NODE_CONST {
            nn = nd.as_data.const_def.name;
        } else if nd.kind == NodeKind::NODE_STRUCT || nd.kind == NodeKind::NODE_ENUM {
            nn = a.ext_name(node);
        } else if nd.kind == NodeKind::NODE_VARIANT {
            nn = nd.as_data.variant.name;
        }
        if nn == NODE_NONE {
            return;
        }
        let sp = a.at_const(nn).as_data.name.text;
        let mut s = self.sget();
        self.mg.ident(m, sp, &mut s);
        self.sx_reserved.insert(fnv(&s), 1);
        self.sput(s);
    }

    fn same_resolved_elem(self: &Self, am: ModuleId, ae: TypeId, cm: ModuleId, ce: TypeId) bool {
        let mut aem = am;
        let mut aet = ae;
        let _ = self.mg.resolve(am, ae, &mut aem, &mut aet);
        let mut cem = cm;
        let mut cet = ce;
        let _ = self.mg.resolve(cm, ce, &mut cem, &mut cet);
        return aem == cem && aet == cet;
    }

    fn same_type_as(self: &Self, b: &ir::CoreBody, a: TypeId, c: TypeId, ptr_mode: bool) bool {
        if ptr_mode && (a == TYPE_NONE || c == TYPE_NONE) {
            return false;
        }
        let mut am = b.module;
        let mut at = a;
        self.rty(b, a, &mut am, &mut at);
        let mut cm = b.module;
        let mut ct = c;
        self.rty(b, c, &mut cm, &mut ct);
        if am == cm && at == ct {
            return true;
        }
        let ay = *self.p().module_ast_const(am).type_at(at);
        let cy = *self.p().module_ast_const(cm).type_at(ct);
        if ptr_mode {
            let aptr = ay.kind == TypeKind::TYPE_POINTER || ay.kind == TypeKind::TYPE_REFERENCE;
            let cptr = cy.kind == TypeKind::TYPE_POINTER || cy.kind == TypeKind::TYPE_REFERENCE;
            let mutq = TypeQualifier::TYPE_QUAL_MUT as u8;
            if !aptr || !cptr || ay.qualifier == mutq != (cy.qualifier == mutq) {
                return false;
            }
        } else if ay.kind != TypeKind::TYPE_ARRAY || cy.kind != TypeKind::TYPE_ARRAY || self.mg.arr_len(am, &ay) != self.mg.arr_len(
            cm,
            &cy,
        ) {
            return false;
        }
        return self.same_resolved_elem(am, ay.as_data.elem, cm, cy.as_data.elem);
    }

    fn same_local_type(self: &Self, b: &ir::CoreBody, a: TypeId, c: TypeId) bool {
        return self.same_type_as(b, a, c, false);
    }

    // Whether types `a` and `c` spell one C type: the same type, or pointers or references to one type
    // with one mutability (`&mut T` and `*mut T` are both `T *`, `&T` and `*const T` both `const T *`).
    fn same_c_type(self: &Self, b: &ir::CoreBody, a: TypeId, c: TypeId) bool {
        return self.same_type_as(b, a, c, true);
    }

    // Whether `rv` is a cast that changes nothing in C (`same_c_type`): it spells as its operand and
    // copies it.
    fn same_c_cast(self: &Self, b: &ir::CoreBody, rv: &ir::Rvalue) bool {
        return rv.kind == ir::RV_CAST && rv.b == ir::CAST_NUMERIC && b.operand(rv.a).kind != ir::OP_CONST && self.same_c_type(
            b,
            b.operand(rv.a).ty,
            rv.target,
        );
    }

    fn coal_type_compatible(self: &Self, b: &ir::CoreBody, dst: TypeId, src: TypeId, slocal: u32) bool {
        if self.same_local_type(b, dst, src) || self.same_c_type(b, dst, src) {
            return true;
        }
        let mut dm = b.module;
        let mut dt = dst;
        self.rty(b, dst, &mut dm, &mut dt);
        let mut sm = b.module;
        let mut st = src;
        self.rty(b, src, &mut sm, &mut st);
        let dy = *self.p().module_ast_const(dm).type_at(dt);
        let sy = *self.p().module_ast_const(sm).type_at(st);
        if dy.kind != TypeKind::TYPE_ARRAY || sy.kind != TypeKind::TYPE_ARRAY || self.mg.arr_len(dm, &dy) <= 0 || self.filled_len(
            b,
            slocal,
        ) > self.mg.arr_len(dm, &dy) as u64 {
            return false;
        }
        return self.same_resolved_elem(dm, dy.as_data.elem, sm, sy.as_data.elem);
    }

    // The source is defined immediately before this copy, apart from storage markers. `start` is
    // the first statement of the copy's block (ir::IR_NONE when no block holds it).
    const fn adjacent_copy_source(self: &Self, b: &ir::CoreBody, copy: usize, start: u32, source: u32) bool {
        if start == ir::IR_NONE {
            return false;
        }
        let mut i = copy;
        while i > start as usize {
            i -= 1;
            let s = b.stmt(i as u32);
            if s.kind == ir::ST_STORAGE_LIVE || s.kind == ir::ST_STORAGE_DEAD {
                continue;
            }
            if s.kind != ir::ST_ASSIGN {
                return false;
            }
            let pl = b.place(s.place);
            return pl.base == source && pl.proj_len == 0;
        }
        return false;
    }

    // Rebuild the per-body local spelling: transparent-move coalescing, then preserved user names.
    // `_dst = move _src` where the source is used nowhere else and the destination is defined only
    // there shares one C variable (`_dst` never declares, its assignment never emits). Named user
    // parameters and locals keep their source spelling, C keywords and collisions disambiguated;
    // temporaries and return slots stay `_N`.
    fn setup_locals(self: &mut Self, b: &ir::CoreBody) {
        let n = b.locals_len();
        self.ml_ch.clear();
        self.ml_chunks.clear();
        self.ml_alias.clear();
        self.ml_cnt.clear();
        self.ml_def.clear();
        self.ml_use.clear();
        self.ml_lf.clear();
        self.wx_on = false;
        self.pv_on = false;
        self.sx_coal.clear();
        self.sx_nm_pool.clear();
        self.sx_nm_off.clear();
        self.sx_nm_len.clear();
        for l in 0..n {
            self.sx_coal.push(l as u32);
        }
        let mut refs = self.uget();
        let mut defs = self.uget();
        let mut coal_root = self.bget();
        let mut reads = self.uget();
        let mut hardw = self.bget();
        refs.resize_default(n);
        defs.resize_default(n);
        coal_root.resize_default(n);
        reads.resize_default(n);
        hardw.resize_default(n);
        self.count_all(b, &mut refs, &mut defs, &mut reads, &mut hardw);
        // First statement of each statement's block, built on the first mutable binding copy.
        let mut stmt_block = Vector::<u32>::new();
        for si in 0..b.stmts_len() {
            let s = b.stmt(si as u32);
            if s.kind != ir::ST_ASSIGN {
                continue;
            }
            let pl = b.place(s.place);
            if pl.proj_len != 0 || pl.base as usize < b.returns as usize {
                continue;
            }
            let dstore = b.local(pl.base).storage;
            // A spliced callee's parameter or binding (LS_INL) merges like a temporary.
            if dstore != ir::LS_USER && dstore != ir::LS_TEMP && dstore != ir::LS_INL {
                continue;
            }
            let rv = b.rvalue(s.rvalue);
            if rv.kind != ir::RV_USE && !self.same_c_cast(b, &rv) {
                continue;
            }
            let op = b.operand(rv.a);
            if op.kind != ir::OP_MOVE && op.kind != ir::OP_COPY {
                continue;
            }
            let sp = b.place(op.data);
            if sp.proj_len != 0 || sp.base == pl.base {
                continue;
            }
            let ss = b.local(sp.base).storage;
            let tempish = sp.base as usize >= b.returns as usize && ss != ir::LS_ARG && ss != ir::LS_STATIC_REF && b.local(
                sp.base,
            ).decl == NODE_NONE;
            let user_source = ss == ir::LS_USER && b.local(sp.base).decl != NODE_NONE && !b.local(sp.base).is_mutable && dstore == ir::LS_TEMP;
            let mut binding_source = false;
            if ss == ir::LS_USER && dstore == ir::LS_USER && b.local(pl.base).is_mutable {
                if stmt_block.len() == 0 {
                    for _k in 0..b.stmts_len() {
                        stmt_block.push(ir::IR_NONE);
                    }
                    for bi in 0..b.blocks_len() {
                        let blk = b.block(bi as u32);
                        for k in 0..blk.stmt_len {
                            stmt_block.set((blk.stmt_start + k) as usize, blk.stmt_start);
                        }
                    }
                }
                binding_source = self.adjacent_copy_source(b, si, *stmt_block.at(si), sp.base);
            }
            let inline_pattern_dest = dstore == ir::LS_USER && b.local(pl.base).dkind == ir::LK_PATTERN && *defs.at(
                pl.base as usize,
            ) == 1 && *self.sx_uses.at(pl.base as usize) == 1;
            // A closure capture is an argument too, but it spells `__env->name`, not a plain local;
            // aliasing a local onto it would lose that env indirection.
            if self.cap_on && ss == ir::LS_ARG && sp.base >= self.cap_base {
                continue;
            }
            // A vector result that the next statement copies into a local assigned again (a loop's
            // accumulator) writes that local itself: no temporary, no copy.
            if tempish && dstore == ir::LS_USER && *defs.at(sp.base as usize) == 1 && *self.sx_uses.at(sp.base as usize) == 1 && self.vec_forward(
                b,
                si,
                sp.base,
                pl.base,
            ) {
                self.sx_coal.set(sp.base as usize, pl.base);
                coal_root.set(pl.base as usize, true);
                continue;
            }
            if !binding_source && *defs.at(pl.base as usize) != 1 {
                continue;
            }
            if ss == ir::LS_ARG && *refs.at(sp.base as usize) != 1 {
                continue;
            }
            // A temporary is counted once at its definition and once at this sole read.
            if tempish && (*defs.at(sp.base as usize) != 1 || *self.sx_uses.at(sp.base as usize) != 1) {
                continue;
            }
            if user_source && (*defs.at(sp.base as usize) != 1 || *self.sx_uses.at(sp.base as usize) != 1) {
                continue;
            }
            if binding_source && (*defs.at(sp.base as usize) != 1 || *self.sx_uses.at(sp.base as usize) != 1 || *refs.at(
                sp.base as usize,
            ) != 2) {
                continue;
            }
            if ss != ir::LS_ARG && !tempish && !user_source && !binding_source {
                continue;
            }
            let dty = b.local(pl.base).ty;
            let sty = b.local(sp.base).ty;
            let mut types_ok = dty != TYPE_NONE && (sty == TYPE_NONE || self.coal_type_compatible(b, dty, sty, sp.base));
            if dty == TYPE_NONE && sty == TYPE_NONE {
                let mut ds = self.sget();
                let mut ssym = self.sget();
                types_ok = self.untyped_ret_struct(b, pl.base, &mut ds) && self.untyped_ret_struct(
                    b,
                    sp.base,
                    &mut ssym,
                ) && ds.as_str() == ssym.as_str();
                self.sput(ssym);
                self.sput(ds);
            }
            if !types_ok {
                continue;
            }
            if dty != TYPE_NONE && self.erased(b, dty) {
                continue;
            }
            if rv.kind != ir::RV_USE && tempish && dstore == ir::LS_TEMP && *self.sx_uses.at(pl.base as usize) == 1 {
                // A retyped temporary read once (a reference made a raw pointer for an argument): both
                // fold into the read (`compute_inline`), which a merged destination could not.
                continue;
            }
            if binding_source {
                self.sx_coal.set(sp.base as usize, pl.base);
                coal_root.set(pl.base as usize, true);
            } else if ss == ir::LS_ARG {
                self.sx_coal.set(pl.base as usize, sp.base);
            } else if user_source {
                self.sx_coal.set(pl.base as usize, sp.base);
                coal_root.set(sp.base as usize, true);
            } else if tempish && !inline_pattern_dest && *refs.at(pl.base as usize) > *defs.at(pl.base as usize) {
                self.sx_coal.set(sp.base as usize, pl.base);
                coal_root.set(pl.base as usize, true);
            }
        }
        for l in 0..n {
            let mut r = l as u32;
            let mut g: usize = 0;
            while *self.sx_coal.at(r as usize) != r && g <= n {
                r = *self.sx_coal.at(r as usize);
                g += 1;
            }
            self.sx_coal.set(l, r);
        }
        self.name_locals(b);

        // Liveness for declaration + dead-store removal: a local needs a declaration when it is read
        // (a taken address counts) or written by something that must land in it (a call result or a
        // side-effecting rvalue). Neither -> dead: no declaration, and its pure stores are dropped.
        self.sx_used.clear();
        for l in 0..n {
            self.sx_used.push(*reads.at(l) != 0 || *hardw.at(l));
        }
        self.sx_addr.clear();
        self.sx_addr.resize_default(n);
        // The statements of the blocks: a skipped contract's stay in the pool, in no block (`ir::skip_site`).
        for bi in 0..b.blocks_len() {
            let blk = b.block(bi as u32);
            for i in blk.stmt_start..blk.stmt_start + blk.stmt_len {
                let st = b.stmt(i);
                if st.kind == ir::ST_ASSIGN {
                    let rv = b.rvalue(st.rvalue);
                    if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR {
                        self.sx_addr.set(b.place(rv.a).base as usize, true);
                    }
                }
            }
        }

        self.compute_inline(b, &coal_root);
        self.uput(refs);
        self.uput(defs);
        self.uput(reads);
        self.bput(coal_root);
        self.bput(hardw);
    }

    // The C names of `b`'s locals after coalescing (`lspell`).
    fn name_locals(self: &mut Self, b: &ir::CoreBody) {
        let n = b.locals_len();
        // Every C ordinary-namespace identifier the body references is reserved: a local that reused
        // one would hide it and silently change what a later use means. Collected: the typedef names
        // of every local type, every enum-variant constant the body constructs, and the source names
        // of every function/const/static/type item it names. Over-approximation is safe (it only
        // suffixes more names); the set is a hash set, so collection and lookup are near-linear.
        self.sx_reserved.clear();
        {
            // Bodies repeat a handful of local types; one replay per distinct type is enough
            // (reserve_local_ty only inserts into sx_reserved, which is idempotent).
            self.sx_seen_ty.clear();
            for l in 0..n {
                let ty = b.local(l as u32).ty;
                if ty != TYPE_NONE && !self.sx_seen_ty.contains_key(&(ty as u64)) {
                    self.sx_seen_ty.insert(ty, 1);
                    self.reserve_local_ty(b.module, ty);
                }
                if b.local(l as u32).storage == ir::LS_STATIC_REF {
                    let it = b.local(l as u32).item;
                    self.reserve_item(it.module, it.node);
                }
            }
        }
        for ri in 0..b.rvalues_len() {
            let rv = b.rvalue(ri as u32);
            if rv.kind == ir::RV_AGGREGATE && rv.c == ir::AGG_VARIANT {
                let edecl = self.agg_decl(b, rv.target);
                if edecl != NODE_NONE {
                    let am = self.agg_module(b, rv.target);
                    let mut tag = self.sget();
                    self.mg.enum_tag(am, edecl, rv.item.node, &mut tag);
                    self.sx_reserved.insert(fnv(&tag), 1);
                    self.sput(tag);
                }
            }
        }
        for ci in 0..b.consts_len() {
            let c = b.constant(ci as u32);
            if c.kind == ir::CK_ITEM {
                self.reserve_item(c.item.module, c.item.node);
            }
        }
        // A body that renders no C names its locals for its signature alone, where a parameter that
        // shares a callee's name hides nothing.
        let calls = self.render_all || self.renders(b.module);
        for bi in 0..b.blocks_len() {
            let t = b.block(bi as u32).term;
            if calls && t.kind == ir::TM_CALL && t.callee.node != NODE_NONE {
                // Reserve the EXACT emitted call symbol: the mangled name a generic/method/interface
                // /cross-module call spells (e.g. `id__i32`), which a source name alone misses.
                let mh = if t.targs_len == 0 {
                    self.sym_memo_hash(t.callee)
                } else {
                    0u64
                };
                if mh != 0 {
                    self.sx_reserved.insert(mh, 1);
                    continue;
                }
                let mut sym = self.sget();
                let saved = self.collect_demand;
                // A probe: a call with no symbol (a dyn dispatch) reserves nothing, and the call
                // site reports its own failures.
                let err0 = self.err;
                self.collect_demand = false;
                let ok = self.term_callee_sym(b, &t, true, &mut sym);
                self.collect_demand = saved;
                self.err = err0;
                if ok {
                    self.sx_reserved.insert(fnv(&sym), 1);
                }
                self.sput(sym);
            }
        }
        // Names: preserve user identifiers, disambiguating keywords, type names, and collisions; the
        // `_<id>` fallback is always free because only local `id` itself ever spells `_<id>`. Already-
        // assigned names live in a hash set, so the whole pass is near-linear.
        self.sx_assigned.clear();
        for l in 0..n {
            let start = self.sx_nm_pool.len();
            if *self.sx_coal.at(l) == l as u32 && l >= b.returns as usize {
                let st = b.local(l as u32).storage;
                if st != ir::LS_TEMP && st != ir::LS_STATIC_REF {
                    let decl = b.local(l as u32).decl;
                    if decl != NODE_NONE {
                        let sp = b.local(l as u32).name();
                        if sp.end > sp.start {
                            self.mg.ident(b.module, sp, &mut self.sx_nm_pool);
                            let nm0 = self.sx_nm_pool.as_str().slice(start, self.sx_nm_pool.len());
                            if CEmit::generated_spelling(nm0) {
                                // A spelling the compiler or C owns: a binding never takes it.
                                self.sx_nm_pool.truncate(start);
                                self.sx_nm_pool.push_str("_");
                                self.sx_nm_pool.push_u64(l as u64);
                            } else if CEmit::templike(nm0) || ident_in(nm0, &self.sx_reserved) || self.sx_assigned.contains_key(
                                &fnv(nm0),
                            ) {
                                self.sx_nm_pool.push_str("_");
                                self.sx_nm_pool.push_u64(l as u64);
                                // The suffixed name must clear BOTH sets: `<name>_<id>` can itself be
                                // a reserved symbol or an earlier local's name.
                                let nm1 = self.sx_nm_pool.as_str().slice(start, self.sx_nm_pool.len());
                                if ident_in(nm1, &self.sx_reserved) || self.sx_assigned.contains_key(&fnv(nm1)) {
                                    self.sx_nm_pool.truncate(start);
                                }
                            }
                            if self.sx_nm_pool.len() != start {
                                let nm2 = self.sx_nm_pool.as_str().slice(start, self.sx_nm_pool.len());
                                self.sx_assigned.insert(fnv(nm2), 1);
                            }
                        }
                    }
                }
            }
            self.sx_nm_off.push(start as u32);
            self.sx_nm_len.push((self.sx_nm_pool.len() - start) as u32);
        }
    }

    /// Append the C spelling of local `l` for the body most recently emitted through `emit_fn`: its
    /// coalesce target's preserved name, or `_<id>`. A driver synthesizing a wrapper reads the
    /// receiver name here instead of parsing emitted text.
    pub(package) fn lspell(self: &Self, l: u32, dst: &mut String) {
        let c = (*self.sx_coal.at(l as usize)) as usize;
        let ln = self.sx_nm_len[c] as usize;
        if ln != 0 {
            let off = self.sx_nm_off[c] as usize;
            dst.push_str(self.sx_nm_pool.as_str().slice(off, off + ln));
        } else {
            dst.push_str("_");
            dst.push_u64(c as u64);
        }
    }

    // Whether this assignment became a no-op self-copy after coalescing (its declaration and store
    // are both elided).
    const fn is_coalesced_store(self: &Self, b: &ir::CoreBody, s: &ir::Statement) bool {
        if s.kind != ir::ST_ASSIGN {
            return false;
        }
        let pl = b.place(s.place);
        if pl.proj_len != 0 {
            return false;
        }
        let rv = b.rvalue(s.rvalue);
        if rv.kind != ir::RV_USE && rv.kind != ir::RV_CAST {
            return false;
        }
        let op = b.operand(rv.a);
        if op.kind != ir::OP_MOVE && op.kind != ir::OP_COPY {
            return false;
        }
        let sp = b.place(op.data);
        if sp.proj_len != 0 || *self.sx_coal.at(pl.base as usize) != *self.sx_coal.at(sp.base as usize) {
            return false;
        }
        return rv.kind == ir::RV_USE || self.same_c_cast(b, &rv);
    }

    // A store to a dead local (never read, no declaration): its pure rvalue has no side effect, so
    // the whole statement is dropped. Whole-local writes only; the local's liveness (sx_used) already
    // accounts for reads and hard writes, so `!sx_used` here guarantees the rvalue is pure.
    const fn is_dead_store(self: &Self, b: &ir::CoreBody, s: &ir::Statement) bool {
        if s.kind != ir::ST_ASSIGN {
            return false;
        }
        let pl = b.place(s.place);
        if pl.proj_len != 0 || pl.base as usize < b.returns as usize {
            return false;
        }
        let st = b.local(pl.base).storage;
        if st == ir::LS_ARG || st == ir::LS_STATIC_REF {
            return false;
        }
        if *self.sx_coal.at(pl.base as usize) != pl.base {
            // Coalesced: handled by is_coalesced_store.
            return false;
        }
        return !*self.sx_used.at(pl.base as usize);
    }

    // Two places name the same storage: identical base and identical projection sequence. A dynamic
    // index compares by its operand id (a conservative match: distinct ids that happen to hold the
    // same value read as different, which only forgoes a rewrite).
    const fn places_equal(self: &Self, b: &ir::CoreBody, a: u32, c: u32) bool {
        let pa = b.place(a);
        let pc = b.place(c);
        if pa.base != pc.base || pa.proj_len != pc.proj_len {
            return false;
        }
        for i in 0..pa.proj_len {
            let ja = b.proj(pa.proj_start + i);
            let jc = b.proj(pc.proj_start + i);
            if ja.kind != jc.kind || ja.data != jc.data || ja.sub != jc.sub {
                return false;
            }
        }
        return true;
    }

    // The C compound-assignment spelling for a binary operator token, or "" when the operator has no
    // `op=` form (comparisons, logical, equality).
    const fn compound_op(t: tt::TokenType) str<'static> {
        return switch t {
            Plus => "+=",
            Minus => "-=",
            Star => "*=",
            Slash => "/=",
            Percent => "%=",
            Ampersand => "&=",
            Pipe => "|=",
            Caret => "^=",
            LeftShift => "<<=",
            RightShift => ">>=",
            _ => "",
        };
    }

    // The C operator for a binary token: a compound token spells its base operator, and `&&`/`||`
    // spell `&`/`|` (both operands are already evaluated). "" for any other token.
    const fn c_binop(t: tt::TokenType) str<'static> {
        return switch t {
            Plus | PlusEqual => "+",
            Minus | MinusEqual => "-",
            Star | StarEqual => "*",
            Slash | SlashEqual => "/",
            Percent | PercentEqual => "%",
            Ampersand | AmpersandAmpersand | AmpersandEqual => "&",
            Pipe | PipePipe | PipeEqual => "|",
            Caret | CaretEqual => "^",
            LeftShift | LeftShiftEqual => "<<",
            RightShift | RightShiftEqual => ">>",
            EqualEqual => "==",
            BangEqual => "!=",
            LessThan => "<",
            LessThanEqual => "<=",
            GreaterThan => ">",
            GreaterThanEqual => ">=",
            _ => "",
        };
    }

    // `x = x op y` reads better as `x op= y`, and evaluates the destination once. Applies only to the
    // scalar C-operator path (aggregates dispatch through a method) when the binary's left operand is
    // the destination place itself. Returns whether it emitted the statement.
    fn try_compound_assign(self: &mut Self, o: &mut String, b: &ir::CoreBody, s: &ir::Statement) bool {
        if s.kind != ir::ST_ASSIGN {
            return false;
        }
        let pl = b.place(s.place);
        // See through a store of an inlined temporary (`x = _t` where `_t = x op y`): the binary
        // reaches the store directly, so the compound form still applies.
        let mut rvid = s.rvalue;
        let rv0 = b.rvalue(rvid);
        if rv0.kind == ir::RV_USE {
            let op = b.operand(rv0.a);
            if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
                let p = b.place(op.data);
                if p.proj_len == 0 && *self.sx_inline.at(p.base as usize) != ir::IR_NONE {
                    rvid = *self.sx_inline.at(p.base as usize);
                }
            }
        }
        let rv = b.rvalue(rvid);
        if rv.kind != ir::RV_BINARY || !self.is_scalar(b, pl.ty) {
            return false;
        }
        let opstr = CEmit::compound_op(rv.c as tt::TokenType);
        let mut abt = BuiltinType::BT_VOID;
        if opstr.len() == 0 || self.arith_fn(b, &rv, &mut abt).len() != 0 {
            return false;
        }
        let la = b.operand(rv.a);
        if la.kind != ir::OP_COPY && la.kind != ir::OP_MOVE {
            return false;
        }
        if !self.places_equal(b, s.place, la.data) {
            return false;
        }
        // C scales `p += n` by the complete element type, which a zero-sized element has none of: the
        // general path spells `p +- n` as `p`.
        let mut am = b.module;
        let mut at = TYPE_NONE;
        let _ = self.bin_op_ty(b, rv.a, &mut am, &mut at);
        if at != TYPE_NONE {
            let ay = *self.p().module_ast_const(am).type_at(at);
            if ay.kind == TypeKind::TYPE_POINTER {
                let mut em = am;
                let mut et = ay.as_data.elem;
                if !self.mg.resolve(am, ay.as_data.elem, &mut em, &mut et) {
                    em = am;
                    et = ay.as_data.elem;
                }
                self.mg.need_ty(em, et);
                if self.mg.is_zst(em, et) {
                    return false;
                }
            }
        }
        // Committed: a later failure sets self.err rather than returning false, so the caller does not
        // re-run the general path and double emit_place's collection side effects.
        let mut bm = b.module;
        let mut bt = TYPE_NONE;
        let bref = self.bin_op_ty(b, rv.b, &mut bm, &mut bt);
        o.push_str("  ");
        if self.emit_place(b, s.place, o) {
            o.push_str(" ");
            o.push_str(opstr);
            o.push_str(" ");
            let _ = self.emit_op_d(b, rv.b, bref, o);
        }
        o.push_str(";\n");
        return true;
    }

    // The whole-local definition of an inlined temporary: its statement is skipped, the rvalue
    // reappears at the single read (emit_operand). Whole-local writes only.
    const fn is_inlined_store(self: &Self, b: &ir::CoreBody, s: &ir::Statement) bool {
        if s.kind != ir::ST_ASSIGN {
            return false;
        }
        let pl = b.place(s.place);
        return pl.proj_len == 0 && *self.sx_inline.at(pl.base as usize) != ir::IR_NONE;
    }

    // A scalar type: builtin (int/bool/float), pointer, or reference. Only scalar temporaries
    // inline: an aggregate operand is taken by address in the equality/ordering/overload dispatch
    // paths, and C forbids the address of a materialized rvalue. Scalars are never address-taken in
    // a statement right-hand side or switch discriminant, so folding them is always spellable.
    fn is_scalar(self: &Self, b: &ir::CoreBody, t: TypeId) bool {
        if t == TYPE_NONE {
            return false;
        }
        let y = self.rty_y(b, t);
        if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE {
            return true;
        }
        return y.kind == TypeKind::TYPE_BUILTIN && y.builtin() != BuiltinType::BT_VOID;
    }

    // Pure, scalar rvalue kinds whose result is a self-contained C expression (parenthesized or
    // atomic), so folding one into its single use never reorders evaluation or breaks precedence.
    const fn inlinable_def_kind(k: u8) bool {
        return k == ir::RV_USE || k == ir::RV_UNARY || k == ir::RV_BINARY || k == ir::RV_CAST || k == ir::RV_REF || k == ir::RV_ADDR || k == ir::RV_LEN || k == ir::RV_DISCRIMINANT;
    }

    // `IN_LIKELY(x)` and `IN_UNLIKELY(x)`: pure, one operand, spelled as one call expression. They must
    // fold into the branch that tests them: clang drops a `__builtin_expect` whose result passes
    // through a variable.
    const fn is_likely(rv: &ir::Rvalue) bool {
        return rv.kind == ir::RV_INTRINSIC && (rv.c == ir::IN_LIKELY || rv.c == ir::IN_UNLIKELY);
    }

    // A pointer local whose one definition is the address of a place that stays where it is, and
    // whose every use dereferences it (`*p`, `p->f`): each use spells that place itself
    // (`emit_place_lim`), and the local is neither declared nor stored (`sx_inline`). The place stays
    // where it is when its path indexes by no operand and dereferences at most its base, a local never
    // written whole. One pass over the statements, the operands and the terminators.
    fn fold_addresses(self: &mut Self, b: &ir::CoreBody) {
        let n = b.locals_len();
        let mut writes = self.uget(); // whole-local writes, per coalesced root
        let mut defrv = self.uget(); // the root's last whole definition (its one when writes == 1)
        let mut defl = self.uget(); // the local that definition names (the root or one merged into it)
        let mut bad = self.bget(); // a projected use that is no leading dereference
        let mut bare = self.uget(); // whole-local reads
        let mut merged = self.uget(); // of those, the reads of the copies merged away (they emit nothing)
        writes.resize_default(n);
        bad.resize_default(n);
        bare.resize_default(n);
        merged.resize_default(n);
        for _l in 0..n {
            defrv.push(ir::IR_NONE);
            defl.push(ir::IR_NONE);
        }
        for si in 0..b.stmts_len() {
            let st = b.stmt(si as u32);
            if st.kind == ir::ST_STORAGE_LIVE || st.kind == ir::ST_STORAGE_DEAD {
                continue;
            }
            if st.kind != ir::ST_ASSIGN {
                if st.place != ir::IR_NONE {
                    self.addr_use(b, st.place, &mut bad);
                }
                continue;
            }
            if self.is_coalesced_store(b, &st) {
                // Its whole-local read is no read: the copy emits nothing.
                let src = b.operand(b.rvalue(st.rvalue).a).data;
                let r = (*self.sx_coal.at(b.place(src).base as usize)) as usize;
                merged.set(r, merged[r] + 1);
                continue;
            }
            let pl = b.place(st.place);
            if pl.proj_len == 0 {
                let r = (*self.sx_coal.at(pl.base as usize)) as usize;
                writes.set(r, writes[r] + 1);
                defrv.set(r, st.rvalue);
                defl.set(r, pl.base);
            } else {
                self.addr_use(b, st.place, &mut bad);
            }
            let rv = b.rvalue(st.rvalue);
            if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR || rv.kind == ir::RV_LEN || rv.kind == ir::RV_DISCRIMINANT || rv.kind == ir::RV_SLICE {
                self.addr_use(b, rv.a, &mut bad);
            }
        }
        for o in 0..b.operands_len() {
            let op = b.operand(o as u32);
            if (op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE) && b.place(op.data).proj_len == 0 {
                let r = (*self.sx_coal.at(b.place(op.data).base as usize)) as usize;
                bare.set(r, bare[r] + 1);
            } else if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
                self.addr_use(b, op.data, &mut bad);
            }
        }
        for bi in 0..b.blocks_len() {
            let t = b.block(bi as u32).term;
            if t.kind == ir::TM_DROP {
                self.addr_use(b, t.a, &mut bad);
            } else if t.kind == ir::TM_CALL {
                for d in 0..t.dests_len {
                    let dp = b.dest_arg((t.dests_start + d) as usize);
                    let r = (*self.sx_coal.at(b.place(dp).base as usize)) as usize;
                    if b.place(dp).proj_len == 0 {
                        writes.set(r, writes[r] + 2); // a call's result: no address definition
                    } else {
                        self.addr_use(b, dp, &mut bad);
                    }
                }
            }
        }
        for l in 0..n {
            let st = b.local(l as u32).storage;
            if *self.sx_coal.at(l) != l as u32 || l < b.returns as usize || bad[l] || bare[l] != merged[l] || writes[l] != 1 {
                continue;
            }
            if st != ir::LS_TEMP && st != ir::LS_INL && !(st == ir::LS_USER && !b.local(l as u32).is_mutable) {
                continue;
            }
            if self.cap_on && l as u32 >= self.cap_base && l as u32 < b.returns + b.args {
                continue;
            }
            let rv = b.rvalue(defrv[l]);
            if rv.kind != ir::RV_REF && rv.kind != ir::RV_ADDR {
                continue;
            }
            // An address that needs a cast (a mutable one of a `const` path, another pointee type, an
            // array's wrapper) changes how its dereference reads: it stays.
            if self.ref_cast_needed(b, rv.target, rv.a) {
                continue;
            }
            let ap = b.place(rv.a);
            let ab = (*self.sx_coal.at(ap.base as usize)) as usize;
            let mut stays = ab != l && *self.sx_inline.at(ab) == ir::IR_NONE;
            let mut prev = b.local(ap.base).ty;
            for i in 0..ap.proj_len {
                let pj = b.proj(ap.proj_start + i);
                // An operand index stays only into an array held in place (an index through a pointer
                // reads the pointer again where the use spells it).
                if pj.kind == ir::PJ_INDEX_OP && (prev == TYPE_NONE || self.rty_y(b, prev).kind != TypeKind::TYPE_ARRAY || !self.fixed_index(
                    b,
                    pj.data,
                    &writes,
                    &bad,
                )) || pj.kind == ir::PJ_DEREF && (i != 0 || writes[ab] != 0) {
                    stays = false;
                }
                prev = pj.ty;
            }
            if stays {
                self.sx_inline.set(l, defrv[l]);
                self.sx_inline.set(defl[l] as usize, defrv[l]);
            }
        }
        self.uput(writes);
        self.uput(defrv);
        self.uput(defl);
        self.uput(bare);
        self.uput(merged);
        self.bput(bad);
    }

    // `fold_addresses`: does index operand `opid` keep its value wherever the folded place is spelled?
    // A constant, a temporary written once or an argument never written, whose address is never taken.
    const fn fixed_index(self: &Self, b: &ir::CoreBody, opid: u32, writes: &Vector<u32>, bad: &Vector<bool>) bool {
        let op = b.operand(opid);
        if op.kind == ir::OP_CONST {
            return true;
        }
        let pl = b.place(op.data);
        if pl.proj_len != 0 {
            return false;
        }
        let st = b.local(pl.base).storage;
        let r = (*self.sx_coal.at(pl.base as usize)) as usize;
        let most = pick(st == ir::LS_ARG, 0u32, 1u32);
        return (st == ir::LS_TEMP || st == ir::LS_INL || st == ir::LS_ARG) && writes[r] <= most && !bad[r];
    }

    // `fold_addresses`: a use of place `p` disqualifies its root unless it dereferences it first.
    const fn addr_use(self: &Self, b: &ir::CoreBody, p: u32, bad: &mut Vector<bool>) {
        let pl = b.place(p);
        if pl.proj_len == 0 || b.proj(pl.proj_start).kind != ir::PJ_DEREF {
            bad.set((*self.sx_coal.at(pl.base as usize)) as usize, true);
        }
    }

    // The place whose address local `base` folds (`fold_addresses`), or IR_NONE.
    const fn folded_address(self: &Self, b: &ir::CoreBody, base: u32) ir::PlaceId {
        let r = *self.sx_coal.at(base as usize);
        let d = *self.sx_inline.at(r as usize);
        if d == ir::IR_NONE {
            return ir::IR_NONE;
        }
        let rv = b.rvalue(d);
        if rv.kind != ir::RV_REF && rv.kind != ir::RV_ADDR {
            return ir::IR_NONE;
        }
        return rv.a;
    }

    // `sizeof(T)` or `_Alignof(T)`: a constant expression with no operand and no effect.
    const fn is_size_query(rv: &ir::Rvalue) bool {
        return rv.kind == ir::RV_INTRINSIC && (rv.c == ir::IN_SIZEOF || rv.c == ir::IN_ALIGNOF);
    }

    // Whether operand `opid` reads local `l` through no projection (a whole-local copy/move).
    const fn op_is_bare_local(self: &Self, b: &ir::CoreBody, opid: u32, l: u32) bool {
        if opid == ir::IR_NONE || opid as usize >= b.operands_len() {
            return false;
        }
        let op = b.operand(opid);
        if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE {
            return false;
        }
        let pl = b.place(op.data);
        return pl.proj_len == 0 && pl.base == l;
    }

    // A call returning a pointer/reference can also fold through one direct dereference: `_p = f();
    // x = *_p` becomes `x = *f()`. No field/index chain is accepted here.
    const fn op_is_deref_local(self: &Self, b: &ir::CoreBody, opid: u32, l: u32) bool {
        if opid == ir::IR_NONE || opid as usize >= b.operands_len() {
            return false;
        }
        let op = b.operand(opid);
        if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE {
            return false;
        }
        let pl = b.place(op.data);
        return pl.base == l && pl.proj_len == 1 && b.proj(pl.proj_start).kind == ir::PJ_DEREF;
    }

    const fn op_is_call_use(self: &Self, b: &ir::CoreBody, opid: u32, l: u32) bool {
        return self.op_is_bare_local(b, opid, l) || self.op_is_deref_local(b, opid, l);
    }

    // Whether rvalue `rid` reads local `l` as a bare operand: the adjacency probe for the one
    // statement that immediately follows an inline candidate's definition.
    const fn rvalue_reads_local_bare(self: &Self, b: &ir::CoreBody, rid: u32, l: u32) bool {
        let rv = b.rvalue(rid);
        if rv.kind == ir::RV_USE || rv.kind == ir::RV_UNARY || rv.kind == ir::RV_CAST || rv.kind == ir::RV_REPEAT || rv.kind == ir::RV_DYN {
            return self.op_is_bare_local(b, rv.a, l);
        }
        if rv.kind == ir::RV_BINARY {
            return self.op_is_bare_local(b, rv.a, l) || self.op_is_bare_local(b, rv.b, l);
        }
        if CEmit::is_likely(&rv) {
            return self.op_is_bare_local(b, b.oper_arg(rv.a as usize), l);
        }
        if rv.kind == ir::RV_AGGREGATE || rv.kind == ir::RV_CLOSURE || rv.kind == ir::RV_SIMD {
            // B is a genuine operand count here (RV_INTRINSIC overloads b as a TypeId, so it is
            // excluded; a temp used only inside an intrinsic stays declared, which is safe).
            for i in 0..rv.b {
                if self.op_is_bare_local(b, b.oper_arg((rv.a + i) as usize), l) {
                    return true;
                }
            }
            return false;
        }
        return false;
    }

    const fn rvalue_reads_call_use(self: &Self, b: &ir::CoreBody, rid: u32, l: u32) bool {
        let rv = b.rvalue(rid);
        if rv.kind == ir::RV_USE || rv.kind == ir::RV_UNARY || rv.kind == ir::RV_CAST || rv.kind == ir::RV_REPEAT || rv.kind == ir::RV_DYN {
            return self.op_is_call_use(b, rv.a, l);
        }
        if rv.kind == ir::RV_BINARY {
            return self.op_is_call_use(b, rv.a, l) || self.op_is_call_use(b, rv.b, l);
        }
        return false;
    }

    // Whether an operand reads through a projection (dereference, field, or index), so it reads
    // memory rather than a whole local value.
    const fn op_is_projected(self: &Self, b: &ir::CoreBody, opid: u32) bool {
        if opid == ir::IR_NONE || opid as usize >= b.operands_len() {
            return false;
        }
        let op = b.operand(opid);
        if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE {
            return false;
        }
        return b.place(op.data).proj_len > 0;
    }

    // Whether an inlinable-kind rvalue reads memory (any projected operand or projected place-read).
    // A memory-reading definition cannot be folded across a store that might alias that memory.
    const fn rvalue_reads_mem(self: &Self, b: &ir::CoreBody, rid: u32) bool {
        let rv = b.rvalue(rid);
        if rv.kind == ir::RV_USE || rv.kind == ir::RV_UNARY || rv.kind == ir::RV_CAST {
            return self.op_is_projected(b, rv.a);
        }
        if rv.kind == ir::RV_BINARY {
            return self.op_is_projected(b, rv.a) || self.op_is_projected(b, rv.b);
        }
        if CEmit::is_likely(&rv) {
            return self.op_is_projected(b, b.oper_arg(rv.a as usize));
        }
        if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR || rv.kind == ir::RV_LEN || rv.kind == ir::RV_DISCRIMINANT {
            return b.place(rv.a).proj_len > 0;
        }
        if rv.kind == ir::RV_AGGREGATE {
            for i in 0..rv.b {
                if self.op_is_projected(b, b.oper_arg((rv.a + i) as usize)) {
                    return true;
                }
            }
            return false;
        }
        return false;
    }

    // Whether operand `opid` is a bare whole-local read of a mem-tainted local. An untainted local
    // after the reader `l` gets `fwd[x] = pass` (`rvalue_reads_tainted`).
    const fn op_taints(
        self: &Self,
        b: &ir::CoreBody,
        opid: u32,
        taint: &Vector<bool>,
        l: u32,
        fwd: &mut Vector<u32>,
        pass: u32,
    ) bool {
        if opid == ir::IR_NONE || opid as usize >= b.operands_len() {
            return false;
        }
        let op = b.operand(opid);
        if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE {
            return false;
        }
        let pl = b.place(op.data);
        if pl.proj_len != 0 {
            return false;
        }
        if taint[pl.base as usize] {
            return true;
        }
        if pl.base > l {
            fwd.set(pl.base as usize, pass);
        }
        return false;
    }

    // Whether an inlinable-kind rvalue (the definition of local `l`) reads a mem-tainted local through
    // a bare operand (the one link shape whose fold relays the operand's spelled expression). Each
    // untainted operand local after `l` gets `fwd[x] = pass`: when this pass taints it later, the next
    // pass checks `l` again.
    const fn rvalue_reads_tainted(
        self: &Self,
        b: &ir::CoreBody,
        rid: u32,
        taint: &Vector<bool>,
        l: u32,
        fwd: &mut Vector<u32>,
        pass: u32,
    ) bool {
        let rv = b.rvalue(rid);
        if rv.kind == ir::RV_USE || rv.kind == ir::RV_UNARY || rv.kind == ir::RV_CAST {
            return self.op_taints(b, rv.a, taint, l, fwd, pass);
        }
        if rv.kind == ir::RV_BINARY {
            return self.op_taints(b, rv.a, taint, l, fwd, pass) || self.op_taints(b, rv.b, taint, l, fwd, pass);
        }
        if CEmit::is_likely(&rv) {
            return self.op_taints(b, b.oper_arg(rv.a as usize), taint, l, fwd, pass);
        }
        if rv.kind == ir::RV_AGGREGATE {
            for i in 0..rv.b {
                if self.op_taints(b, b.oper_arg((rv.a + i) as usize), taint, l, fwd, pass) {
                    return true;
                }
            }
        }
        return false;
    }

    // Whether statement `s`, sitting between a single-use temp's definition (which reads memory iff
    // `reads_mem`, and the locals `rset[x] == stamp` marks, or any local when `rall`: `fold_reads`)
    // and its read, leaves that definition's value unchanged, so the definition may fold past it.
    // Safe when: a marker, or a pure whole/projected store that neither writes an input the
    // definition reads nor writes memory the definition depends on. Any effecting statement (asm,
    // allocation) blocks it.
    fn inline_safe_between(
        self: &mut Self,
        b: &ir::CoreBody,
        s: &ir::Statement,
        reads_mem: bool,
        rset: &Vector<u32>,
        stamp: u32,
        rall: bool,
        traps: bool,
    ) bool {
        if s.kind == ir::ST_STORAGE_LIVE || s.kind == ir::ST_STORAGE_DEAD {
            return true;
        }
        if s.kind != ir::ST_ASSIGN {
            return false;
        }
        let srv = b.rvalue(s.rvalue);
        if srv.kind == ir::RV_INTRINSIC && !CEmit::is_size_query(&srv) || srv.kind == ir::RV_SIMD {
            // Asm/new/safepoint and a vector store carry an effect, a vector load reads memory.
            return false;
        }
        let pl = b.place(s.place);
        if rall || rset[pl.base as usize] == stamp {
            // Writes a local the definition reads, or one a definition folded into it reads.
            return false;
        }
        if pl.proj_len != 0 && reads_mem {
            // A projected store may alias the definition's memory.
            return false;
        }
        // Two operations that can panic keep their order: the first one in source order reports.
        return !traps || !self.rv_traps(b, s.rvalue);
    }

    // Mark (`rset[x] = stamp`) every local the spelling of rvalue `rid` (candidate `cand`'s
    // definition) may read once the definitions it reads fold into it: the bases of its places and
    // operands, their index operands, and through each whole-local operand that folds, that
    // operand's definition. An operand before `cand` folds when `sx_inline` says so; a later one may
    // still be chosen, so it counts when it has one foldable definition (`ndef`, `blocked`, `def_rvs`
    // as `compute_inline` builds them). False when the walk passes FOLD_READS_MAX definitions: the
    // set is then incomplete.
    fn ensure_fold_reads(
        self: &mut Self,
        b: &ir::CoreBody,
        drv: u32,
        cand: u32,
        ndef: &Vector<u32>,
        blocked: &Vector<bool>,
        def_rv: &Vector<u32>,
        rset: &mut Vector<u32>,
        traps: &mut bool,
        rall: &mut bool,
        rs_on: &mut bool,
    ) {
        *rall = !self.fold_reads(b, drv, cand, ndef, blocked, def_rv, rset, cand + 1, traps);
        *rs_on = true;
    }

    fn fold_reads(
        self: &mut Self,
        b: &ir::CoreBody,
        rid: u32,
        cand: u32,
        ndef: &Vector<u32>,
        blocked: &Vector<bool>,
        def_rvs: &Vector<u32>,
        rset: &mut Vector<u32>,
        stamp: u32,
        traps: &mut bool,
    ) bool {
        let mut work = self.uget();
        let mut ops = self.uget();
        work.push(rid);
        *traps = false;
        let mut seen: u32 = 0;
        let mut ok = true;
        while work.len() != 0 {
            let r = work[work.len() - 1];
            work.truncate(work.len() - 1);
            seen += 1;
            if seen > FOLD_READS_MAX {
                ok = false;
                break;
            }
            // The rvalue's operands and places, then each one's reads.
            ops.truncate(0);
            let rv = b.rvalue(r);
            *traps = *traps || self.rv_traps(b, r);
            if rv.kind == ir::RV_USE || rv.kind == ir::RV_UNARY || rv.kind == ir::RV_CAST {
                ops.push(rv.a);
            } else if rv.kind == ir::RV_BINARY {
                ops.push(rv.a);
                ops.push(rv.b);
            } else if CEmit::is_likely(&rv) {
                ops.push(b.oper_arg(rv.a as usize));
            } else if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR || rv.kind == ir::RV_LEN || rv.kind == ir::RV_DISCRIMINANT {
                CEmit::read_place(b, rv.a, rset, stamp, &mut ops);
            } else if rv.kind == ir::RV_AGGREGATE {
                for i in 0..rv.b {
                    ops.push(b.oper_arg((rv.a + i) as usize));
                }
            }
            let mut k: usize = 0;
            while k < ops.len() {
                let o = ops[k];
                k += 1;
                if o == ir::IR_NONE || b.operand(o).kind == ir::OP_CONST {
                    continue;
                }
                let p = b.operand(o).data;
                CEmit::read_place(b, p, rset, stamp, &mut ops);
                let pl = b.place(p);
                let x = pl.base as usize;
                let folds = if x < cand as usize {
                    *self.sx_inline.at(x) != ir::IR_NONE
                } else {
                    !blocked[x] && ndef[x] == 1
                };
                if pl.proj_len == 0 && folds && def_rvs[x] != ir::IR_NONE {
                    work.push(def_rvs[x]);
                }
            }
        }
        self.uput(ops);
        self.uput(work);
        *traps = *traps || !ok;
        return ok;
    }

    // C evaluates the operands of an operation, the members of a literal and the slots of a
    // multi-return carrier in no fixed order, so two folded definitions that can panic (`rv_traps`,
    // through their own folded operands) never meet in one: the reader keeps only its last such
    // operand folded, and each earlier one panics at its definition, in source order. A definition
    // precedes its reads in its block, so one pass in statement order sees each operand first. Only a
    // statement two definitions fold into can change: `rd` counts the folds into each (see
    // `compute_inline`), and `all` checks every statement, as a vector fold is not counted there.
    fn one_panic_per_reader(self: &mut Self, b: &ir::CoreBody, def_idx: &Vector<u32>, rd: &Vector<u32>, all: bool) {
        let n = b.locals_len();
        // Per local: whether its folded spelling can panic, 0 not yet asked, 1 no, 2 yes.
        let mut tr = self.uget();
        tr.resize_default(n);
        let mut locs = self.uget();
        for bi in 0..b.blocks_len() {
            let blk = b.block(bi as u32);
            for si in 0..blk.stmt_len {
                let rs = (blk.stmt_start + si) as usize;
                if (all || (rd[rs] & ~RD_NEW) >= 2) && b.stmt(rs as u32).kind == ir::ST_ASSIGN {
                    locs.truncate(0);
                    CEmit::rvalue_fold_locs(b, b.stmt(rs as u32).rvalue, &mut locs);
                    self.keep_last_panic(b, &locs, &mut tr, def_idx);
                }
            }
            if blk.term.kind == ir::TM_RETURN && b.returns > 1 {
                locs.truncate(0);
                for r in 0..b.returns {
                    locs.push(r);
                }
                self.keep_last_panic(b, &locs, &mut tr, def_idx);
            }
        }
        self.uput(locs);
        self.uput(tr);
    }

    // The locals rvalue `rid` reads that a fold may spell in place (`fold_locs`).
    fn rvalue_fold_locs(b: &ir::CoreBody, rid: u32, locs: &mut Vector<u32>) {
        let rv = b.rvalue(rid);
        if rv.kind == ir::RV_USE || rv.kind == ir::RV_UNARY || rv.kind == ir::RV_CAST || rv.kind == ir::RV_DYN {
            CEmit::fold_locs(b, rv.a, locs);
        } else if rv.kind == ir::RV_BINARY || rv.kind == ir::RV_REPEAT {
            CEmit::fold_locs(b, rv.a, locs);
            CEmit::fold_locs(b, rv.b, locs);
        } else if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR || rv.kind == ir::RV_LEN || rv.kind == ir::RV_DISCRIMINANT {
            CEmit::fold_place_locs(b, rv.a, locs);
        } else if ir::has_op_range(&rv) {
            for i in 0..rv.b {
                CEmit::fold_locs(b, b.oper_arg((rv.a + i) as usize), locs);
            }
        }
    }

    // Whether the folded spelling of local `x` can panic: its definition's operation, or a folded
    // operand of it (`tr` memoizes). Past INLINE_CHAIN_MAX links the answer is yes.
    fn fold_traps(self: &mut Self, b: &ir::CoreBody, x: u32, tr: &mut Vector<u32>, depth: u32) bool {
        let d = *self.sx_inline.at(x as usize);
        if d == ir::IR_NONE {
            return false;
        }
        if tr[x as usize] != 0 {
            return tr[x as usize] == 2;
        }
        if depth == INLINE_CHAIN_MAX {
            return true;
        }
        let mut t = self.rv_traps(b, d);
        if !t {
            let mut locs = self.uget();
            CEmit::rvalue_fold_locs(b, d, &mut locs);
            for i in 0..locs.len() {
                if !t && self.fold_traps(b, locs[i], tr, depth + 1) {
                    t = true;
                }
            }
            self.uput(locs);
        }
        tr.set(x as usize, pick(t, 2u32, 1u32));
        return t;
    }

    // Unfold every local of `locs` that folds and can panic (`fold_traps`) but the one defined last
    // (`def_idx`, within the reader's block).
    fn keep_last_panic(
        self: &mut Self,
        b: &ir::CoreBody,
        locs: &Vector<u32>,
        tr: &mut Vector<u32>,
        def_idx: &Vector<u32>,
    ) {
        let mut folded: usize = 0;
        for i in 0..locs.len() {
            if *self.sx_inline.at(locs[i] as usize) != ir::IR_NONE {
                folded += 1;
            }
        }
        if folded < 2 {
            return;
        }
        let mut last = ir::IR_NONE;
        for i in 0..locs.len() {
            let x = locs[i];
            if self.fold_traps(b, x, tr, 0) && (last == ir::IR_NONE || def_idx[x as usize] > def_idx[last as usize]) {
                last = x;
            }
        }
        for i in 0..locs.len() {
            let x = locs[i];
            if x != last && self.fold_traps(b, x, tr, 0) {
                self.sx_inline.set(x as usize, ir::IR_NONE);
            }
        }
    }

    // The locals operand `opid` reads that a fold may spell in place: a whole local, a place's
    // index operands.
    fn fold_locs(b: &ir::CoreBody, opid: u32, locs: &mut Vector<u32>) {
        if opid == ir::IR_NONE || b.operand(opid).kind == ir::OP_CONST {
            return;
        }
        let p = b.operand(opid).data;
        if b.place(p).proj_len == 0 {
            locs.push(b.place(p).base);
        } else {
            CEmit::fold_place_locs(b, p, locs);
        }
    }

    fn fold_place_locs(b: &ir::CoreBody, p: u32, locs: &mut Vector<u32>) {
        let pl = b.place(p);
        for i in 0..pl.proj_len {
            let pj = b.proj(pl.proj_start + i);
            if pj.kind == ir::PJ_INDEX_OP {
                CEmit::fold_locs(b, pj.data, locs);
            }
        }
    }

    // Whether rvalue `rid`'s own operation can panic: an integer helper that checks (`arith_fn`), or
    // a signed negation. Its folded operands are not considered.
    fn rv_traps(self: &mut Self, b: &ir::CoreBody, rid: u32) bool {
        let k = self.sx_rtrap[rid as usize];
        if k != 0 {
            return k == 2;
        }
        let rv = b.rvalue(rid);
        let mut t = false;
        if rv.kind == ir::RV_BINARY {
            let mut bt = BuiltinType::BT_VOID;
            let f = self.arith_fn(b, &rv, &mut bt);
            t = f.len() != 0 && f != "fmod" && f != "fmodf";
        } else if rv.kind == ir::RV_UNARY && (rv.b as u8) as tt::TokenType == tt::TokenType::Minus {
            t = int_signed(self.int_builtin(b, b.operand(rv.a).ty));
        }
        self.sx_rtrap.set(rid as usize, pick(t, 2u8, 1u8));
        return t;
    }

    // `fold_reads` of place `p`: its base, and its index operands into `ops`.
    fn read_place(b: &ir::CoreBody, p: u32, rset: &mut Vector<u32>, stamp: u32, ops: &mut Vector<u32>) {
        let pl = b.place(p);
        rset.set(pl.base as usize, stamp);
        for i in 0..pl.proj_len {
            let pj = b.proj(pl.proj_start + i);
            if pj.kind == ir::PJ_INDEX_OP {
                ops.push(pj.data);
            }
        }
    }

    // Whether place `p` indexes by a bare read of local `l`.
    const fn place_indexes_by(self: &Self, b: &ir::CoreBody, p: u32, l: u32) bool {
        let pl = b.place(p);
        for i in 0..pl.proj_len {
            let pj = b.proj(pl.proj_start + i);
            if pj.kind == ir::PJ_INDEX_OP && self.op_is_bare_local(b, pj.data, l) {
                return true;
            }
        }
        return false;
    }

    const fn op_indexes_by(self: &Self, b: &ir::CoreBody, opid: u32, l: u32) bool {
        return opid != ir::IR_NONE && b.operand(opid).kind != ir::OP_CONST && self.place_indexes_by(
            b,
            b.operand(opid).data,
            l,
        );
    }

    // Whether intrinsic `c` spells its operand `i` exactly once: a check's operands, where a proven
    // check spells only the value it returns, and a chunk's end.
    const fn spells_operand(c: u8, i: u32) bool {
        if c == ir::IN_BOUNDS {
            return i < 2;
        }
        if c == ir::IN_BOUNDS_GROUP || c == ir::IN_RANGE_BOUNDS || c == ir::IN_GROUP_FITS {
            return i < 3;
        }
        if c == ir::IN_BOUNDS_PROVEN || c == ir::IN_BOUNDS_GROUP_PROVEN {
            return i == 0;
        }
        return (c == ir::IN_RANGE_BOUNDS_PROVEN || c == ir::IN_CHUNK) && i == 1;
    }

    // Whether statement `s` reads local `l` once where a folded definition spells as written: an
    // operand an intrinsic spells once (`spells_operand`), or the index of a place its rvalue reads.
    // A store's own place is no such position: C evaluates it unordered with its value, which may
    // be a forwarded call.
    const fn stmt_new_read(self: &Self, b: &ir::CoreBody, s: &ir::Statement, l: u32) bool {
        let rv = b.rvalue(s.rvalue);
        if rv.kind == ir::RV_INTRINSIC && ir::has_op_range(&rv) {
            for i in 0..rv.b {
                if self.op_is_bare_local(b, b.oper_arg((rv.a + i) as usize), l) {
                    return CEmit::spells_operand(rv.c, i);
                }
            }
            return false;
        }
        if rv.kind == ir::RV_USE || rv.kind == ir::RV_UNARY || rv.kind == ir::RV_CAST {
            return self.op_indexes_by(b, rv.a, l);
        }
        if rv.kind == ir::RV_BINARY {
            return self.op_indexes_by(b, rv.a, l) || self.op_indexes_by(b, rv.b, l);
        }
        if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR || rv.kind == ir::RV_LEN || rv.kind == ir::RV_DISCRIMINANT {
            return self.place_indexes_by(b, rv.a, l);
        }
        if rv.kind == ir::RV_AGGREGATE {
            for i in 0..rv.b {
                if self.op_indexes_by(b, b.oper_arg((rv.a + i) as usize), l) {
                    return true;
                }
            }
        }
        return false;
    }

    // Whether call `t` reads local `l` once where a folded definition spells as written: an argument
    // that is no receiver (a receiver may take an implicit `&` or spell twice through a `dyn`
    // table), or the index of such an argument's place. Only a direct call of a function whose first
    // parameter is not `self` has no receiver. A destination is no such position: C evaluates it
    // unordered with the call.
    fn call_new_read(self: &Self, b: &ir::CoreBody, t: &ir::Terminator, l: u32) bool {
        let first: u32 = if t.callee.node != NODE_NONE && self.p().module_ast_const(t.callee.module).at_const(
            t.callee.node,
        ).kind == NodeKind::NODE_FUNCTION && !self.self_first(t.callee) {
            0
        } else {
            1
        };
        for i in first..t.args_len {
            let o = b.oper_arg((t.args_start + i) as usize);
            if self.op_is_bare_local(b, o, l) || self.op_indexes_by(b, o, l) {
                return true;
            }
        }
        return false;
    }

    // Select single-use pure temporaries whose one read is adjacent to their definition (nothing
    // executes between them) so the definition can be dropped and its rvalue spelled at the read.
    // Conservative by construction: any projected use, taken address, extra write, non-pure producer,
    // or non-adjacent read leaves the local as an ordinary declared temporary. Near-linear: one
    // operand pass, one statement/terminator pass, then a per-candidate look-ahead of at most
    // INLINE_LOOKAHEAD statements (a read farther away leaves the temporary declared).
    fn compute_inline(self: &mut Self, b: &ir::CoreBody, coal_root: &Vector<bool>) {
        let n = b.locals_len();
        self.sx_rtrap.clear();
        self.sx_rtrap.resize_default(b.rvalues_len());
        self.sx_inline.assign_fill(n, ir::IR_NONE);
        let mut ndef = self.uget();
        let mut blocked = self.bget();
        let mut def_rv = self.uget();
        let mut def_blk = self.uget();
        let mut def_idx = self.uget();
        ndef.resize_default(n);
        blocked.resize_default(n);
        def_idx.resize_default(n);
        def_rv.assign_fill(n, ir::IR_NONE);
        def_blk.assign_fill(n, ir::IR_NONE);
        // A local read in part never folds.
        for l in 0..n {
            blocked.set(l, self.sx_uses[l] != self.sx_bare[l]);
        }
        // Whether a statement stores a vector rvalue or a vector-array cast: else `vec_literals` and
        // `vec_fusion` find nothing.
        let mut vecs = false;
        for bi in 0..b.blocks_len() {
            let blk = b.block(bi as u32);
            for si in 0..blk.stmt_len {
                let s = b.stmt(blk.stmt_start + si);
                if s.kind == ir::ST_ASSIGN {
                    let pl = b.place(s.place);
                    let rv = b.rvalue(s.rvalue);
                    // A vector-array cast is a `memcpy` statement (`emit_vec_cast_store`), no expression.
                    let vcast = rv.kind == ir::RV_CAST && rv.b == ir::CAST_SIMD_ARRAY;
                    vecs = vecs || vcast;
                    if pl.proj_len == 0 {
                        // A non-array struct/tuple/variant literal folds too (spelled as one compound
                        // literal at its read); array-bearing aggregates keep their element-wise store.
                        let agg_ok = rv.kind == ir::RV_AGGREGATE && (rv.c == ir::AGG_STRUCT || rv.c == ir::AGG_TUPLE || rv.c == ir::AGG_VARIANT) && !self.agg_has_array_field(
                            b,
                            &rv,
                        );
                        let vrv = rv.kind == ir::RV_SIMD || CEmit::inlinable_def_kind(rv.kind) && !vcast && self.vec_rv(
                            b,
                            &rv,
                        );
                        vecs = vecs || vrv;
                        if CEmit::inlinable_def_kind(rv.kind) && !vcast && !vrv || agg_ok || CEmit::is_likely(&rv) || CEmit::is_size_query(
                            &rv,
                        ) {
                            ndef.set(pl.base as usize, *ndef.at(pl.base as usize) + 1);
                            def_rv.set(pl.base as usize, s.rvalue);
                            def_blk.set(pl.base as usize, bi as u32);
                            def_idx.set(pl.base as usize, si);
                        } else {
                            blocked.set(pl.base as usize, true);
                        }
                    } else {
                        blocked.set(pl.base as usize, true);
                    }
                    if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR || rv.kind == ir::RV_LEN || rv.kind == ir::RV_DISCRIMINANT || rv.kind == ir::RV_SLICE {
                        blocked.set(b.place(rv.a).base as usize, true);
                    }
                }
            }
            let t = blk.term;
            if *self.sx_drop.at(bi) {
                blocked.set(b.place(t.a).base as usize, true);
                if t.args_len == 1 {
                    blocked.set(t.args_start as usize, true);
                }
            } else if t.kind == ir::TM_CALL {
                for d in 0..t.dests_len {
                    blocked.set(b.place(b.dest_arg((t.dests_start + d) as usize)).base as usize, true);
                }
            }
        }
        // Transitive memory-read taint. Folding is recursive at the SPELL site: a folded local's
        // use spells its definition, which spells ITS folded operands, so a leaf memory read can
        // relocate to the final use across every span only the intermediate links were checked
        // against. Taint every single-def foldable local whose spelled expression may contain a
        // memory read once substitution bottoms out, and use that as the local's reads_mem below.
        // Over-approximates (assumes every eligible link folds): only blocks a fold, never admits.
        let mut mem_taint = self.bget();
        let mut any = false;
        for l in 0..n {
            let single = !*blocked.at(l) && *ndef.at(l) == 1 && *def_rv.at(l) != ir::IR_NONE;
            let t = single && self.rvalue_reads_mem(b, *def_rv.at(l));
            any = any || t;
            mem_taint.push(t);
        }
        {
            // A pass taints more only when the one before tainted a local that an untainted local
            // before it reads (`fwd`); without one, the fixpoint holds and the pass is skipped.
            let mut fwd = self.uget();
            fwd.resize_default(n);
            let mut pass: u32 = 0;
            let mut changed = any;
            while changed && pass < 8 {
                changed = false;
                pass += 1;
                let mut again = false;
                for l in 0..n {
                    if *mem_taint.at(l) || *blocked.at(l) || *ndef.at(l) != 1 || *def_rv.at(l) == ir::IR_NONE {
                        continue;
                    }
                    if self.rvalue_reads_tainted(b, *def_rv.at(l), &mem_taint, l as u32, &mut fwd, pass) {
                        mem_taint.set(l, true);
                        changed = true;
                        again = again || fwd[l] == pass;
                    }
                }
                changed = changed && (again || pass == 8);
            }
            self.uput(fwd);
            if changed {
                // Deeper chains than the pass bound: give up precision, keep soundness.
                for l in 0..n {
                    if !*blocked.at(l) && *ndef.at(l) == 1 && *def_rv.at(l) != ir::IR_NONE {
                        mem_taint.set(l, true);
                    }
                }
            }
        }
        // Per reader (a statement, then a block's terminator): the definitions folded into it, and
        // RD_NEW once one of them sits in a call argument, an intrinsic operand or an index. C leaves
        // the order of a call's arguments and of an operator's operands unspecified, so such a
        // reader takes one fold only: two folded expressions that may trap never race.
        let mut rd = self.uget();
        rd.resize_default(b.stmts_len() + b.blocks_len());
        // Whether two definitions fold into one statement (`one_panic_per_reader`).
        let mut multi = false;
        // Per local: the candidate whose folded spelling reads it (`fold_reads`, stamp = candidate + 1).
        let mut rset = self.uget();
        rset.resize_default(n);
        for l in 0..n {
            let ls = b.local(l as u32).storage;
            let pattern = b.local(l as u32).dkind == ir::LK_PATTERN;
            // A spliced callee's parameter or binding (LS_INL) folds like a temporary.
            if ls != ir::LS_TEMP && ls != ir::LS_INL && !(ls == ir::LS_USER && (!b.local(l as u32).is_mutable || pattern)) {
                continue;
            }
            if *self.sx_coal.at(l) != l as u32 || l < b.returns as usize {
                continue;
            }
            if *coal_root.at(l) {
                continue;
            }
            if *blocked.at(l) || *ndef.at(l) != 1 || self.sx_bare[l] != 1 {
                continue;
            }
            // a closure capture spells `__env->name`, never a plain local; never fold it. Captures
            // are the trailing arguments [cap_base, returns+args); temporaries come after and DO fold.
            if self.cap_on && l as u32 >= self.cap_base && l as u32 < b.returns + b.args {
                continue;
            }
            // An aggregate operand is taken by address in the equality/ordering/overload dispatch and
            // by-reference call paths, and C forbids the address of a materialized rvalue, so an
            // aggregate temporary folds only into a whole-value copy (`x = _agg`, including a return
            // slot store), never into a comparison, a discriminant test, or a call argument. Scalars
            // are never address-taken in those spots and fold anywhere.
            let scalar = self.is_scalar(b, b.local(l as u32).ty);
            let bd = *def_blk.at(l);
            let di = *def_idx.at(l);
            let blk = b.block(bd);
            let drv = *def_rv.at(l);
            let reads_mem = *mem_taint.at(l);
            // The read set (`fold_reads`), built when the first statement between needs it.
            let mut traps = false;
            let mut rall = false;
            let mut rs_on = false;
            // Fold the definition forward to its single read, stepping over statements that provably
            // leave the definition's value intact (they neither write an input nor alias its memory).
            // The read is a later statement's operand or the block's switch discriminant; any statement
            // that could change the definition halts the search and the temp stays declared.
            let mut ok = true;
            let mut inlined = false;
            let mut sk = di + 1;
            while sk < blk.stmt_len {
                if sk - di > INLINE_LOOKAHEAD {
                    ok = false;
                    break;
                }
                let rs = (blk.stmt_start + sk) as usize;
                let s2 = b.stmt(rs as u32);
                if s2.kind == ir::ST_ASSIGN && self.rvalue_reads_local_bare(b, s2.rvalue, l as u32) {
                    // An array copy is a `memcpy` from the temp's storage: it needs the temp itself.
                    if (scalar || b.rvalue(s2.rvalue).kind == ir::RV_USE && self.arr_n(b, b.local(l as u32).ty) < 0) && (rd[rs] & RD_NEW) == 0 {
                        self.sx_inline.set(l, drv);
                        multi = multi || rd[rs] != 0;
                        rd.set(rs, rd[rs] + 1);
                    }
                    // The sole read; stop whether or not it was a foldable position.
                    inlined = true;
                    break;
                }
                if s2.kind == ir::ST_ASSIGN && scalar && self.stmt_new_read(b, &s2, l as u32) {
                    if rd[rs] == 0 {
                        self.sx_inline.set(l, drv);
                        rd.set(rs, RD_NEW | 1);
                    }
                    inlined = true;
                    break;
                }
                if !rs_on && s2.kind == ir::ST_ASSIGN {
                    self.ensure_fold_reads(
                        b,
                        drv,
                        l as u32,
                        &ndef,
                        &blocked,
                        &def_rv,
                        &mut rset,
                        &mut traps,
                        &mut rall,
                        &mut rs_on,
                    );
                }
                if !self.inline_safe_between(b, &s2, reads_mem, &rset, l as u32 + 1, rall, traps) {
                    ok = false;
                    break;
                }
                sk += 1;
            }
            if !inlined && ok && scalar && (blk.term.kind == ir::TM_SWITCH || blk.term.kind == ir::TM_ASSERT) && self.op_is_bare_local(
                b,
                blk.term.a,
                l as u32,
            ) {
                self.sx_inline.set(l, drv);
            }
            let rt = b.stmts_len() + bd as usize;
            if !inlined && ok && scalar && blk.term.kind == ir::TM_CALL && self.call_new_read(b, &blk.term, l as u32) {
                // A folded argument that cannot panic is safe in any argument order: only the ones
                // that can are limited to one per call. The chain is walked for a second fold only.
                if !rs_on && rd[rt] != 0 {
                    self.ensure_fold_reads(
                        b,
                        drv,
                        l as u32,
                        &ndef,
                        &blocked,
                        &def_rv,
                        &mut rset,
                        &mut traps,
                        &mut rall,
                        &mut rs_on,
                    );
                }
                let dr = b.rvalue(drv);
                let calm = CEmit::is_size_query(&dr) || rs_on && !rall && !traps;
                if calm || rd[rt] == 0 {
                    self.sx_inline.set(l, drv);
                    if !calm {
                        rd.set(rt, RD_NEW | 1);
                    }
                }
            }
        }
        // Multi-return slots (locals 0..returns) are read only by the synthesized carrier
        // `(name_ret){ ._0 = _0, .. }`, never as an operand, so the loop above skips them. A slot with
        // one pure definition and no operand reads folds into that carrier field, provided its
        // definition reaches the return with nothing overwriting its inputs. Single-return `_0` is
        // left alone (return-slot forwarding owns it).
        if b.returns > 1 {
            for l in 0..b.returns as usize {
                // An array slot is copied into its carrier member, never spelled as an initializer.
                if *blocked.at(l) || *ndef.at(l) != 1 || self.sx_bare[l] != 0 || self.arr_n(b, b.local(l as u32).ty) >= 0 {
                    continue;
                }
                let bd = *def_blk.at(l);
                if bd == ir::IR_NONE || b.block(bd).term.kind != ir::TM_RETURN {
                    continue;
                }
                let drv = *def_rv.at(l);
                let reads_mem = *mem_taint.at(l);
                let mut traps = false;
                let mut rall = false;
                let mut rs_on = false;
                let blk = b.block(bd);
                let mut ok = true;
                let mut sk = *def_idx.at(l) + 1;
                while sk < blk.stmt_len {
                    let s = b.stmt(blk.stmt_start + sk);
                    if !rs_on && s.kind == ir::ST_ASSIGN {
                        self.ensure_fold_reads(
                            b,
                            drv,
                            l as u32,
                            &ndef,
                            &blocked,
                            &def_rv,
                            &mut rset,
                            &mut traps,
                            &mut rall,
                            &mut rs_on,
                        );
                    }
                    if !self.inline_safe_between(b, &s, reads_mem, &rset, l as u32 + 1, rall, traps) {
                        ok = false;
                        break;
                    }
                    sk += 1;
                }
                if ok {
                    self.sx_inline.set(l, drv);
                }
            }
        }
        self.uput(rset);
        // A repeat spells its element at every lane or element: an element that computes binds once.
        for i in 0..b.rvalues_len() {
            let rv = b.rvalue(i as u32);
            if rv.kind != ir::RV_REPEAT || b.operand(rv.a).kind == ir::OP_CONST {
                continue;
            }
            let x = b.place(b.operand(rv.a).data);
            let d = *self.sx_inline.at(x.base as usize);
            if x.proj_len == 0 && d != ir::IR_NONE && b.rvalue(d).kind != ir::RV_USE {
                self.sx_inline.set(x.base as usize, ir::IR_NONE);
            }
        }
        if vecs {
            // A vector made from an array literal or repeat that only the next statement's cast reads:
            // the cast spells the vector's compound literal (`emit_vec_cast_store`), no array.
            self.vec_literals(b);
            // A load or lane-wise operation that only the next lane loop reads: that loop computes its
            // lanes.
            self.vec_fusion(b);
        }
        if multi || vecs || b.returns > 1 {
            self.one_panic_per_reader(b, &def_idx, &rd, vecs);
        }
        self.uput(rd);
        // A fold chain spells nested inside its final read: one renderer level and one C bracket
        // level per link. Every link past INLINE_CHAIN_MAX stays a declared temporary and starts a
        // new chain, so an expression of any length renders within RENDER_NEST_MAX. A definition
        // precedes its read in the same block, so one pass in statement order sees each operand's
        // chain length before its reader.
        let mut chain = self.uget();
        chain.resize_default(n);
        for bi in 0..b.blocks_len() {
            let blk = b.block(bi as u32);
            for si in 0..blk.stmt_len {
                let s = b.stmt(blk.stmt_start + si);
                if !self.is_inlined_store(b, &s) {
                    continue;
                }
                let d = 1 + self.rvalue_chain(b, s.rvalue, &chain);
                let l = b.place(s.place).base as usize;
                if d > INLINE_CHAIN_MAX {
                    self.sx_inline.set(l, ir::IR_NONE);
                } else {
                    chain.set(l, d);
                }
            }
        }
        self.uput(chain);
        // `fold_addresses` only where an address definition's local is read through a projection.
        let mut addr_cand = false;
        for l in 0..n {
            let d = *def_rv.at(l);
            if *ndef.at(l) == 1 && d != ir::IR_NONE && *blocked.at((*self.sx_coal.at(l)) as usize) {
                let k = b.rvalue(d).kind;
                addr_cand = addr_cand || k == ir::RV_REF || k == ir::RV_ADDR;
            }
        }
        if addr_cand {
            self.fold_addresses(b);
        }
        self.uput(ndef);
        self.uput(def_rv);
        self.uput(def_blk);
        self.uput(def_idx);
        self.bput(blocked);
        self.bput(mem_taint);
    }

    // Without backend entries, mark (`sx_inline`) each temporary vector that a slice load or a lane-wise
    // operation that cannot trap defines and only a later lane loop of its block reads, when no
    // statement between them writes memory, a local whose address is taken, or a local the definition
    // reads: the reader's loop computes its lanes (`fused_lanes`), in a chain to the last reader.
    fn vec_fusion(self: &mut Self, b: &ir::CoreBody) {
        if self.simd_on {
            return;
        }
        let n = b.locals_len();
        let mut defs = self.uget();
        defs.resize_default(n);
        for i in 0..b.stmts_len() {
            let st = b.stmt(i as u32);
            if st.kind == ir::ST_ASSIGN {
                let k = b.place(st.place).base as usize;
                defs.set(k, defs[k] + 1);
            }
        }
        for i in 0..b.blocks_len() {
            let t = &b.block(i as u32).term;
            if t.kind == ir::TM_CALL {
                for j in 0..t.dests_len {
                    let k = b.place(b.dest_arg((t.dests_start + j) as usize)).base as usize;
                    defs.set(k, defs[k] + 1);
                }
            }
        }
        // Per merged local: the statement whose loop computes its lanes.
        let mut at = self.uget();
        at.resize_default(n);
        for bi in 0..b.blocks_len() {
            let blk = b.block(bi as u32);
            let end = (blk.stmt_start + blk.stmt_len) as usize;
            let mut k = end;
            while k > blk.stmt_start as usize {
                k -= 1;
                let s = b.stmt(k as u32);
                if s.kind != ir::ST_ASSIGN || b.place(s.place).proj_len != 0 {
                    continue;
                }
                let p0 = b.place(s.place).base;
                let rv = b.rvalue(s.rvalue);
                let cmp = rv.kind == ir::RV_SIMD && rv.c >= ir::SIMD_CMP_EQ && rv.c <= ir::SIMD_CMP_GE;
                // A result coalesced into the local it is copied to (`let m = a < b;`): that local.
                let p = *self.sx_coal.at(p0 as usize);
                let st = b.local(p).storage;
                if self.sx_uses[p as usize] != 1 || defs[p as usize] != 1 || p != p0 && (self.sx_uses[p0 as usize] != 1 || defs[p0 as usize] != 1) || st != ir::LS_TEMP && st != ir::LS_USER || *self.sx_addr.at(
                    p as usize,
                ) || *self.sx_inline.at(p as usize) != ir::IR_NONE || !cmp && !self.lane_value(b, &rv, true) {
                    continue;
                }
                // The reader, later in the block (thirty-two statements at most).
                let mut r = end;
                for j in k + 1..end {
                    if j > k + 32 {
                        break;
                    }
                    let sj = b.stmt(j as u32);
                    if sj.kind == ir::ST_ASSIGN {
                        let rj = b.rvalue(sj.rvalue);
                        if CEmit::rv_reads(b, &rj, p) {
                            r = j;
                            break;
                        }
                    }
                }
                if r == end {
                    continue;
                }
                let rr = b.rvalue(b.stmt(r as u32).rvalue);
                // A slice store merges the vector it stores.
                let store = rr.kind == ir::RV_SIMD && rr.c == ir::SIMD_STORE && b.operand(
                    b.oper_arg((rr.a + 2) as usize),
                ).kind != ir::OP_CONST && b.place(b.operand(b.oper_arg((rr.a + 2) as usize)).data).base == p;
                if !store && !self.lane_value(b, &rr, false) {
                    continue;
                }
                // A comparison merges into the `choose` it gives the lanes of (its mask operand).
                if cmp && !(rr.kind == ir::RV_SIMD && rr.c == ir::SIMD_CHOOSE && b.operand(b.oper_arg(rr.a as usize)).kind != ir::OP_CONST && b.place(
                    b.operand(b.oper_arg(rr.a as usize)).data,
                ).base == p) {
                    continue;
                }
                // The loop that computes the lanes: the reader's, or its own reader's when it merges too.
                let q = b.place(b.stmt(r as u32).place).base;
                let e = pick(
                    b.place(b.stmt(r as u32).place).proj_len == 0 && at[q as usize] != 0,
                    at[q as usize],
                    r as u32,
                );
                // A load from the slice a loop stores to stays out of it: a lane would read memory an
                // earlier lane wrote, where the vector reads every lane first. A load from another
                // slice (borrowed apart, so not overlapping) merges only on wasm: elsewhere the C
                // compiler, unable to tell the two apart, keeps the merged loop scalar.
                let ev = b.rvalue(b.stmt(e).rvalue);
                if rv.kind == ir::RV_SIMD && rv.c == ir::SIMD_LOAD && ev.kind == ir::RV_SIMD && ev.c == ir::SIMD_STORE && (!self.isa().merge_apart || CEmit::rv_reads(
                    b,
                    &rv,
                    b.place(b.operand(b.oper_arg(ev.a as usize)).data).base,
                )) {
                    continue;
                }
                let mut quiet = true;
                for m in k + 1..e as usize {
                    if self.assign_clobbers_rv(b, b.stmt(m as u32), &rv) {
                        quiet = false;
                    }
                }
                if quiet {
                    self.sx_inline.set(p as usize, s.rvalue);
                    self.sx_inline.set(p0 as usize, s.rvalue);
                    at.set(p as usize, e);
                    at.set(p0 as usize, e);
                }
            }
        }
        self.uput(at);
        self.uput(defs);
    }

    const fn assign_clobbers_rv(self: &Self, b: &ir::CoreBody, sm: ir::Statement, rv: &ir::Rvalue) bool {
        if sm.kind != ir::ST_ASSIGN {
            return false;
        }
        let pm = b.place(sm.place);
        let rm = b.rvalue(sm.rvalue);
        let stores = rm.kind == ir::RV_SIMD && (ir::simd_op(rm.c).rule == ir::SR_STORE || ir::simd_op(rm.c).rule == ir::SR_MSTORE);
        let writes = rm.kind == ir::RV_INTRINSIC && !ir::is_check(rm.c);
        return pm.proj_len != 0 || stores || writes || *self.sx_addr.at(pm.base as usize) || CEmit::rv_reads(
            b,
            rv,
            pm.base,
        );
    }

    // For each gather (`simd.gather`, `simd.gather_unchecked`), the slice load that defined its index vector, through
    // whole copies, at most 32 statements before it on its straight path: its block, then each block whose goto,
    // constant switch or assertion alone reaches the one before (an inlined body's blocks; a call may write memory and
    // ends the path). When no statement between writes memory, a projection, an address-taken local or a local the load
    // reads, and no address-taken local's storage ends, the slice still holds the indexes, and the lane loop reads
    // `s.ptr[start + i]`: a C compiler that keeps the loaded vector in registers otherwise extracts each lane and
    // widens it (Clang 18 on aarch64: 1.6 to 1.9 times a scalar index read). A scatter writes in its loop, so its
    // indexes stay in the vector.
    fn gather_loads(self: &mut Self, b: &ir::CoreBody, cf: &cfl::CFlow) {
        self.sx_gload.clear();
        for _ in 0..b.rvalues_len() {
            self.sx_gload.push(ir::IR_NONE);
        }
        let mut path = self.uget(); // the statements walked, latest first
        for bi in 0..b.blocks_len() {
            if !*cf.reach.at(bi) {
                continue;
            }
            let blk = b.block(bi as u32);
            for k in 0..blk.stmt_len {
                let sk = b.stmt(blk.stmt_start + k);
                if sk.kind != ir::ST_ASSIGN {
                    continue;
                }
                let rv = b.rvalue(sk.rvalue);
                if rv.kind != ir::RV_SIMD || rv.c != ir::SIMD_GATHER && rv.c != ir::SIMD_GATHER_UNCHECKED {
                    continue;
                }
                let x = b.operand(b.oper_arg((rv.a + 1) as usize));
                if x.kind == ir::OP_CONST || b.place(x.data).proj_len != 0 {
                    continue;
                }
                let mut cur = b.place(x.data).base;
                let mut load = ir::IR_NONE;
                let mut stop = false;
                path.truncate(0);
                let mut cb = bi as u32; // the block walked
                let mut j = k; // statements of `cb` before `j` remain
                while !stop && load == ir::IR_NONE && path.len() < 32 {
                    if j == 0 {
                        // The one reachable predecessor, when it ends in a goto to this block.
                        if *cf.preds.at(cb as usize) != 1 {
                            break;
                        }
                        let pb = *cf.pred_list.at((*cf.pred_start.at(cb as usize)) as usize);
                        let tk = b.block(pb).term.kind;
                        if tk != ir::TM_GOTO && tk != ir::TM_ASSERT && ir::const_switch_edge(b, pb) == ir::IR_NONE {
                            break;
                        }
                        cb = pb;
                        j = b.block(pb).stmt_len;
                        continue;
                    }
                    j -= 1;
                    let at = b.block(cb).stmt_start + j;
                    let sj = b.stmt(at);
                    if sj.kind != ir::ST_ASSIGN || b.place(sj.place).base != cur {
                        path.push(at);
                        continue;
                    }
                    if b.place(sj.place).proj_len != 0 {
                        stop = true;
                        continue;
                    }
                    let dr = b.rvalue(sj.rvalue);
                    if dr.kind == ir::RV_SIMD && dr.c == ir::SIMD_LOAD {
                        load = sj.rvalue;
                    } else if dr.kind == ir::RV_USE && b.operand(dr.a).kind != ir::OP_CONST && b.place(
                        b.operand(dr.a).data,
                    ).proj_len == 0 {
                        cur = b.place(b.operand(dr.a).data).base;
                        path.push(at);
                    } else {
                        stop = true;
                    }
                }
                if load == ir::IR_NONE {
                    continue;
                }
                let lr = b.rvalue(load);
                let mut quiet = true;
                for q in 0..path.len() {
                    let sm = b.stmt(path[q]);
                    // Only an address-taken local can hold the elements a slice views.
                    if sm.kind == ir::ST_STORAGE_DEAD && *self.sx_addr.at(sm.a as usize) || self.assign_clobbers_rv(
                        b,
                        sm,
                        &lr,
                    ) {
                        quiet = false;
                    }
                }
                if quiet {
                    self.sx_gload.set(sk.rvalue as usize, load);
                }
            }
        }
        self.uput(path);
    }

    // The index of lane `__sc_i` of gather `r` read from the slice its load named (`gather_loads`):
    // `s.ptr[start + __sc_i]`, or empty (the index vector's lane) when there is none or an operand of the
    // load spells more than a name or an integer literal, which the loop would evaluate once per lane.
    fn gather_index_lane(self: &mut Self, b: &ir::CoreBody, r: u32) String {
        let mut out = String::new();
        let load = *self.sx_gload.at(r as usize);
        if load == ir::IR_NONE {
            return out;
        }
        let lr = b.rvalue(load);
        let mut sl = String::new();
        let mut st = String::new();
        if self.emit_operand(b, b.oper_arg(lr.a as usize), &mut sl) && self.emit_operand(
            b,
            b.oper_arg((lr.a + 1) as usize),
            &mut st,
        ) && plain_spelling(&sl) && (plain_spelling(&st) || int_literal(&st)) {
            out.format_into("{}.ptr[{} + __sc_i]", sl.as_str(), st.as_str());
        }
        return out;
    }

    // Whether `rv` computes a vector lane by lane in a lane loop: a lane-wise operator, conversion or
    // operation (as the reader: also a comparison); as a merged definition (`def`): also a slice
    // load, and no operation that can trap or gives a mask.
    fn lane_value(self: &Self, b: &ir::CoreBody, rv: &ir::Rvalue, def: bool) bool {
        if !self.vec_rv(b, rv) {
            return false;
        }
        if rv.kind != ir::RV_SIMD {
            let mut n: i64 = 0;
            let mut bt = BuiltinType::BT_VOID;
            let mut rbt = BuiltinType::BT_VOID;
            let _ = self.vec_ty(b, b.operand(rv.a).ty, &mut n, &mut bt);
            let _ = self.vec_ty(b, rv.target, &mut n, &mut rbt);
            let t = if rv.kind == ir::RV_CAST {
                vec_cast_tpl(bt, rbt)
            } else {
                vec_op_tpl(rv.kind == ir::RV_UNARY, pick(rv.kind == ir::RV_UNARY, rv.b as u8, rv.c), bt)
            };
            return t.len() != 0 && !(def && t.contains("__sc_f"));
        }
        if def && rv.c == ir::SIMD_LOAD {
            return true;
        }
        let r = ir::simd_op(rv.c).rule;
        if r != ir::SR_VEC && r != ir::SR_LANES && r != ir::SR_CHOOSE && !(!def && r == ir::SR_MASK) || rv.c == ir::SIMD_IOTA {
            return false;
        }
        let mut n: i64 = 0;
        let mut bt = BuiltinType::BT_VOID;
        let mut rbt = BuiltinType::BT_VOID;
        let vi = pick(rv.c == ir::SIMD_CHOOSE, 1u32, 0u32);
        let _ = self.vec_ty(b, b.operand(b.oper_arg((rv.a + vi) as usize)).ty, &mut n, &mut bt);
        let _ = self.vec_ty(b, rv.target, &mut n, &mut rbt);
        let t = vec_simd_tpl(rv.c, bt, rbt);
        return t.len() != 0 && !(def && t.contains("__sc_f"));
    }

    // Whether rvalue `rv` reads local `l` whole or in part.
    const fn rv_reads(b: &ir::CoreBody, rv: &ir::Rvalue, l: u32) bool {
        let (st, len) = if ir::has_op_range(rv) {
            (rv.a, rv.b)
        } else if rv.kind == ir::RV_INTRINSIC {
            return false; // a type or nothing, not operands
        } else if rv.kind == ir::RV_BINARY {
            (0u32, 2u32)
        } else if rv.kind == ir::RV_USE || rv.kind == ir::RV_UNARY || rv.kind == ir::RV_CAST || rv.kind == ir::RV_REPEAT {
            (0u32, 1u32)
        } else {
            return rv.kind != ir::RV_LEN && rv.kind != ir::RV_DISCRIMINANT && rv.kind != ir::RV_REF && rv.kind != ir::RV_ADDR && rv.kind != ir::RV_SLICE || b.place(
                rv.a,
            ).base == l;
        };
        for i in 0..len {
            let o = if rv.kind == ir::RV_BINARY {
                pick(i == 0, rv.a, rv.b)
            } else if ir::has_op_range(rv) {
                b.oper_arg((st + i) as usize)
            } else {
                rv.a
            };
            let x = b.operand(o);
            if x.kind != ir::OP_CONST && b.place(x.data).base == l {
                return true;
            }
        }
        return false;
    }

    // The merged vector local (`vec_fusion`) operand `opid` reads, or IR_NONE.
    fn fused_local(self: &Self, b: &ir::CoreBody, opid: u32) u32 {
        let x = b.operand(opid);
        if self.simd_on || x.kind == ir::OP_CONST || b.place(x.data).proj_len != 0 {
            return ir::IR_NONE;
        }
        let l = b.place(x.data).base;
        let k = self.rty_y(b, b.local(l).ty).kind;
        return pick(
            *self.sx_inline.at(l as usize) != ir::IR_NONE && (k == TypeKind::TYPE_SIMD || k == TypeKind::TYPE_MASK),
            l,
            ir::IR_NONE,
        );
    }

    // Append to `pre` the lane `__sc_v<p>` of merged vector local `p` inside a lane loop, after those of
    // the merged locals it reads: its load or its operation's template over their lanes.
    fn fused_lanes(self: &mut Self, b: &ir::CoreBody, p: u32, pre: &mut String) bool {
        let rv = b.rvalue(*self.sx_inline.at(p as usize));
        let nops = if rv.kind == ir::RV_SIMD {
            rv.b
        } else if rv.kind == ir::RV_BINARY {
            2u32
        } else {
            1u32
        };
        let mut ok = true;
        let mut a: [String; 3] = [String::new(), String::new(), String::new()];
        let mut n: i64 = 0;
        let mut bt = BuiltinType::BT_VOID;
        let mut rbt = BuiltinType::BT_VOID;
        let _ = self.vec_ty(b, rv.target, &mut n, &mut rbt);
        for i in 0..nops {
            let opid = if rv.kind == ir::RV_SIMD {
                b.oper_arg((rv.a + i) as usize)
            } else {
                pick(i == 0, rv.a, rv.b)
            };
            let q = self.fused_local(b, opid);
            let mut on: i64 = 0;
            let mut obt = BuiltinType::BT_VOID;
            let vec = self.vec_ty(b, b.operand(opid).ty, &mut on, &mut obt) && obt != BuiltinType::BT_VOID;
            if vec && bt == BuiltinType::BT_VOID {
                bt = obt;
            }
            if q != ir::IR_NONE {
                ok = ok && self.fused_lanes(b, q, pre);
                a[i as usize].format_into("__sc_v{}", q);
            } else {
                ok = ok && self.emit_operand(b, opid, &mut a[i as usize]);
                if vec {
                    a[i as usize].push_str(".l[__sc_i]");
                }
            }
        }
        if rv.kind == ir::RV_SIMD && rv.c == ir::SIMD_LOAD {
            pre.format_into("{} __sc_v{} = {}.ptr[{} + __sc_i]; ", lane_c(rbt), p, a[0].as_str(), a[1].as_str());
            return ok;
        }
        if rv.kind == ir::RV_SIMD && rv.c >= ir::SIMD_CMP_EQ && rv.c <= ir::SIMD_CMP_GE {
            // The lane's truth, not its bit: `__sc_m |= (uint64_t)(X) << __sc_i;` gives `X`.
            let t = vec_simd_tpl(rv.c, bt, bt);
            pre.format_into("bool __sc_v{} = ", p);
            self.tpl_expand(pre, t.slice(20, t.len() - 11), "", &a, bt, bt);
            pre.push_str("; ");
            return ok;
        }
        if rv.kind == ir::RV_SIMD && rv.c == ir::SIMD_CHOOSE {
            let mut cn: i64 = 0;
            let _ = self.vec_ty(b, b.operand(b.oper_arg((rv.a + 1) as usize)).ty, &mut cn, &mut bt);
        }
        let t = if rv.kind == ir::RV_SIMD && rv.c == ir::SIMD_CHOOSE && self.fused_local(b, b.oper_arg(rv.a as usize)) != ir::IR_NONE {
            "$d = $a ? $b : $c;" // a merged comparison gives the lane's truth, not its bit
        } else if rv.kind == ir::RV_SIMD {
            vec_simd_tpl(rv.c, bt, rbt)
        } else if rv.kind == ir::RV_CAST {
            vec_cast_tpl(bt, rbt)
        } else {
            vec_op_tpl(rv.kind == ir::RV_UNARY, pick(rv.kind == ir::RV_UNARY, rv.b as u8, rv.c), bt)
        };
        // A template that only assigns `$d` declares the lane at its value.
        let one = t.starts_with("$d = ") && t.find(";") == t.len() as isize - 1;
        let dx = format("__sc_v{}", p);
        pre.format_into("{} ", lane_c(rbt));
        if one {
            pre.push_string(&dx);
        } else {
            pre.format_into("{}; ", dx.as_str());
        }
        self.tpl_expand(pre, pick(one, t.slice(2, t.len()), t), &dx, &a, bt, rbt);
        pre.push_byte(b' ');
        return ok;
    }

    // Mark (`sx_inline`) each temporary array that a repeat or array literal defines and that only
    // the next statement in its block reads, a cast to a vector of its lanes.
    fn vec_literals(self: &mut Self, b: &ir::CoreBody) {
        for bi in 0..b.blocks_len() {
            let blk = b.block(bi as u32);
            for k in 1..blk.stmt_len {
                let s = b.stmt(blk.stmt_start + k);
                let d = b.stmt(blk.stmt_start + k - 1);
                if s.kind != ir::ST_ASSIGN || d.kind != ir::ST_ASSIGN || b.place(d.place).proj_len != 0 {
                    continue;
                }
                let rv = b.rvalue(s.rvalue);
                let dv = b.rvalue(d.rvalue);
                if rv.kind != ir::RV_CAST || rv.b != ir::CAST_SIMD_ARRAY {
                    continue;
                }
                let a = b.place(d.place).base;
                let x = b.operand(rv.a);
                let lit = dv.kind == ir::RV_REPEAT && b.operand(dv.b).kind == ir::OP_CONST || dv.kind == ir::RV_AGGREGATE && dv.c == ir::AGG_ARRAY;
                if lit && x.kind != ir::OP_CONST && b.place(x.data).proj_len == 0 && b.place(x.data).base == a && self.sx_uses[a as usize] == 1 && b.local(
                    a,
                ).storage == ir::LS_TEMP && *self.sx_coal.at(a as usize) == a && self.rty_y(b, rv.target).kind == TypeKind::TYPE_SIMD {
                    self.sx_inline.set(a as usize, d.rvalue);
                }
            }
        }
    }

    // The longest fold chain among rvalue `rid`'s whole-local operands (`chain` is 0 for a local
    // that does not fold).
    const fn rvalue_chain(self: &Self, b: &ir::CoreBody, rid: u32, chain: &Vector<u32>) u32 {
        let rv = b.rvalue(rid);
        if rv.kind == ir::RV_USE || rv.kind == ir::RV_UNARY || rv.kind == ir::RV_CAST {
            return CEmit::op_chain(b, rv.a, chain);
        }
        if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR || rv.kind == ir::RV_LEN || rv.kind == ir::RV_DISCRIMINANT {
            return CEmit::place_chain(b, rv.a, chain);
        }
        let mut d: u32 = 0;
        if rv.kind == ir::RV_BINARY {
            d = CEmit::op_chain(b, rv.a, chain);
            let d2 = CEmit::op_chain(b, rv.b, chain);
            if d2 > d {
                d = d2;
            }
        } else if rv.kind == ir::RV_AGGREGATE {
            for i in 0..rv.b {
                let d2 = CEmit::op_chain(b, b.oper_arg((rv.a + i) as usize), chain);
                if d2 > d {
                    d = d2;
                }
            }
        }
        return d;
    }

    const fn op_chain(b: &ir::CoreBody, opid: u32, chain: &Vector<u32>) u32 {
        if opid == ir::IR_NONE {
            return 0;
        }
        let op = b.operand(opid);
        if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE {
            return 0;
        }
        let pl = b.place(op.data);
        if pl.proj_len != 0 {
            return CEmit::place_chain(b, op.data, chain);
        }
        return chain[pl.base as usize];
    }

    // The longest fold chain among place `p`'s index operands.
    const fn place_chain(b: &ir::CoreBody, p: u32, chain: &Vector<u32>) u32 {
        let pl = b.place(p);
        let mut d: u32 = 0;
        for i in 0..pl.proj_len {
            let pj = b.proj(pl.proj_start + i);
            if pj.kind == ir::PJ_INDEX_OP && b.operand(pj.data).kind != ir::OP_CONST {
                let ip = b.place(b.operand(pj.data).data);
                if ip.proj_len == 0 && chain[ip.base as usize] > d {
                    d = chain[ip.base as usize];
                }
            }
        }
        return d;
    }

    // Build the current body's write index (see `wx_on`) unless it is built: a counting pass and a
    // fill pass over the statements and blocks.
    fn wx_build(self: &mut Self, b: &ir::CoreBody) {
        if self.wx_on {
            return;
        }
        self.wx_on = true;
        let n = b.locals_len();
        self.wx_woff.clear();
        self.wx_coff.clear();
        self.wx_wst.clear();
        self.wx_cblk.clear();
        self.wx_sblk.clear();
        self.wx_woff.resize_default(n);
        self.wx_coff.resize_default(n);
        self.wx_woff.push(0);
        self.wx_coff.push(0);
        // Counts at [base + 1], then prefix sums: [l] is local l's first slot.
        for si in 0..b.stmts_len() {
            let s = b.stmt(si as u32);
            self.wx_sblk.push(ir::IR_NONE);
            if s.kind == ir::ST_ASSIGN && s.place != ir::IR_NONE {
                let base = b.place(s.place).base as usize + 1;
                self.wx_woff.set(base, self.wx_woff[base] + 1);
            }
        }
        for bi in 0..b.blocks_len() {
            let blk = b.block(bi as u32);
            for si in 0..blk.stmt_len {
                self.wx_sblk.set((blk.stmt_start + si) as usize, bi as u32);
            }
            if blk.term.kind == ir::TM_CALL && blk.term.dests_len == 1 {
                let base = b.place(b.dest_arg(blk.term.dests_start as usize)).base as usize + 1;
                self.wx_coff.set(base, self.wx_coff[base] + 1);
            }
        }
        for l in 0..n {
            self.wx_woff.set(l + 1, self.wx_woff[l + 1] + self.wx_woff[l]);
            self.wx_coff.set(l + 1, self.wx_coff[l + 1] + self.wx_coff[l]);
        }
        let mut cur = self.uget();
        for l in 0..n {
            cur.push(self.wx_woff[l]);
        }
        self.wx_wst.resize_default(self.wx_woff[n] as usize);
        for si in 0..b.stmts_len() {
            let s = b.stmt(si as u32);
            if s.kind == ir::ST_ASSIGN && s.place != ir::IR_NONE {
                let base = b.place(s.place).base as usize;
                self.wx_wst.set(cur[base] as usize, si as u32);
                cur.set(base, cur[base] + 1);
            }
        }
        cur.clear();
        for l in 0..n {
            cur.push(self.wx_coff[l]);
        }
        self.wx_cblk.resize_default(self.wx_coff[n] as usize);
        for bi in 0..b.blocks_len() {
            let t = b.block(bi as u32).term;
            if t.kind == ir::TM_CALL && t.dests_len == 1 {
                let base = b.place(b.dest_arg(t.dests_start as usize)).base as usize;
                self.wx_cblk.set(cur[base] as usize, bi as u32);
                cur.set(base, cur[base] + 1);
            }
        }
        self.uput(cur);
    }

    // Inline a single-use slice/array length into a loop comparison when its source is not written
    // in that loop. Re-evaluating `value.len` is then equivalent and removes the bound temporary.
    fn compute_loop_inline(self: &mut Self, b: &ir::CoreBody, cf: &cfl::CFlow) {
        for h in 0..b.blocks_len() {
            if !*cf.is_header.at(h) {
                continue;
            }
            let t = b.block(h as u32).term;
            if t.kind != ir::TM_SWITCH {
                continue;
            }
            let cop = b.operand(t.a);
            if cop.kind != ir::OP_COPY && cop.kind != ir::OP_MOVE {
                continue;
            }
            let cp = b.place(cop.data);
            if cp.proj_len != 0 || *self.sx_inline.at(cp.base as usize) == ir::IR_NONE {
                continue;
            }
            let crv = b.rvalue(*self.sx_inline.at(cp.base as usize));
            if crv.kind != ir::RV_BINARY {
                continue;
            }
            let ro = b.operand(crv.b);
            if ro.kind != ir::OP_COPY && ro.kind != ir::OP_MOVE {
                continue;
            }
            let rp = b.place(ro.data);
            let bound = rp.base as usize;
            if rp.proj_len != 0 || bound < b.returns as usize || *self.sx_inline.at(bound) != ir::IR_NONE {
                continue;
            }
            if self.sx_uses[bound] != 1 {
                continue;
            }
            self.wx_build(b);
            // The bound's one whole write held by a block must be a length.
            let mut def = ir::IR_NONE;
            let mut def_block = cfl::NONE;
            let mut source = ir::IR_NONE;
            let mut nwhole: u32 = 0;
            for k in self.wx_woff[bound]..self.wx_woff[bound + 1] {
                let si = self.wx_wst[k as usize];
                let s = b.stmt(si);
                if self.wx_sblk[si as usize] == ir::IR_NONE || b.place(s.place).proj_len != 0 {
                    continue;
                }
                nwhole += 1;
                let rv = b.rvalue(s.rvalue);
                if rv.kind == ir::RV_LEN {
                    def = s.rvalue;
                    def_block = self.wx_sblk[si as usize];
                    source = b.place(rv.a).base;
                }
            }
            if nwhole != 1 || def == ir::IR_NONE || !cf.dominates(def_block, h as u32) {
                continue;
            }
            let mut changed = false;
            for k in self.wx_woff[source as usize]..self.wx_woff[source as usize + 1] {
                let bi = self.wx_sblk[self.wx_wst[k as usize] as usize];
                if bi != ir::IR_NONE && *cf.loop_of.at(bi as usize) == h as u32 {
                    changed = true;
                }
            }
            if !changed {
                self.sx_inline.set(bound, def);
            }
        }
    }

    // A type with an ordinary single-declarator C spelling, so `T name = init;` is well-formed:
    // excludes arrays (special extent syntax, and C forbids array assignment), the unit/void and
    // never placeholders, and untyped temps (their type recovers at declaration).
    fn simple_decl_type(self: &Self, b: &ir::CoreBody, t: TypeId) bool {
        if t == TYPE_NONE {
            return false;
        }
        let y = self.rty_y(b, t);
        if y.kind == TypeKind::TYPE_NEVER || y.kind == TypeKind::TYPE_ARRAY && self.arr_n(b, t) <= 0 {
            return false;
        }
        return !(y.kind == TypeKind::TYPE_BUILTIN && y.builtin() == BuiltinType::BT_VOID);
    }

    // Whether statement `si` (`dst = src`, both vectors) runs right after the one definition of
    // `src`, and that definition may write `dst` itself: it computes each lane from the same lane of
    // its operands (a lane-wise operation, a choice, a conversion), or it reads no `dst`.
    fn vec_forward(self: &Self, b: &ir::CoreBody, si: usize, src: u32, dst: u32) bool {
        let mut n: i64 = 0;
        let mut bt = BuiltinType::BT_VOID;
        if !self.vec_ty(b, b.local(dst).ty, &mut n, &mut bt) || bt == BuiltinType::BT_VOID {
            return false;
        }
        let mut blk = ir::IR_NONE;
        for i in 0..b.blocks_len() {
            let bk = b.block(i as u32);
            if si >= bk.stmt_start as usize && si < (bk.stmt_start + bk.stmt_len) as usize {
                blk = i as u32;
            }
        }
        if blk == ir::IR_NONE {
            return false;
        }
        // Back to the definition: past storage markers, and into a block's one predecessor when that one
        // jumps to it (sixteen steps at most).
        let mut k = si - b.block(blk).stmt_start as usize;
        let mut rv = b.rvalue(b.stmt(si as u32).rvalue);
        let mut found = false;
        for _ in 0..16 {
            if k == 0 {
                blk = CEmit::sole_goto_pred(b, blk);
                if blk == ir::IR_NONE {
                    return false;
                }
                k = b.block(blk).stmt_len as usize;
                continue;
            }
            k -= 1;
            let d = b.stmt((b.block(blk).stmt_start as usize + k) as u32);
            if d.kind == ir::ST_STORAGE_LIVE || d.kind == ir::ST_STORAGE_DEAD {
                continue;
            }
            if d.kind != ir::ST_ASSIGN || b.place(d.place).base != src || b.place(d.place).proj_len != 0 {
                return false;
            }
            rv = b.rvalue(d.rvalue);
            found = true;
            break;
        }
        if found && rv.kind == ir::RV_USE {
            // A copy of another vector writes `dst` as well.
            let o = b.operand(rv.a);
            return o.kind == ir::OP_CONST || b.place(o.data).base != dst;
        }
        if !found || !self.vec_rv(b, &rv) && !(rv.kind == ir::RV_CAST && rv.b == ir::CAST_SIMD_ARRAY) {
            return false;
        }
        if rv.kind != ir::RV_SIMD {
            return true; // `+`, `-`, a conversion, an array's lanes
        }
        let r = ir::simd_op(rv.c).rule;
        if r == ir::SR_VEC || r == ir::SR_LANES || r == ir::SR_CHOOSE {
            return true;
        }
        for i in 0..rv.b {
            let y = b.operand(b.oper_arg((rv.a + i) as usize));
            if y.kind != ir::OP_CONST && b.place(y.data).base == dst {
                return false;
            }
        }
        return true;
    }

    // The one predecessor of block `cur` when it reaches `cur` by a jump and nothing else does;
    // IR_NONE otherwise.
    const fn sole_goto_pred(b: &ir::CoreBody, cur: u32) u32 {
        let mut pred = ir::IR_NONE;
        let mut ins: u32 = 0;
        for i in 0..b.blocks_len() {
            let t = &b.block(i as u32).term;
            if t.kind != ir::TM_RETURN && t.kind != ir::TM_UNREACHABLE && t.t0 == cur {
                ins += 1;
                pred = pick(t.kind == ir::TM_GOTO, i as u32, ir::IR_NONE);
            }
            for k in 0..pick(t.kind == ir::TM_SWITCH, t.sw_len, 0) {
                if (b.switch_pair((t.sw_start + k) as usize) & 0xFFFFFFFF) as u32 == cur {
                    ins += 2;
                }
            }
        }
        return pick(ins == 1, pred, ir::IR_NONE);
    }

    // An rvalue whose store emits through the general `lhs = rhs;` path as a single C initializer, so
    // its declaration can fuse. Excludes array literals, repeats, array-bearing aggregates, `new`,
    // dynamic-env construction, and other multi-statement stores.
    fn fusable_init_rvalue(self: &Self, b: &ir::CoreBody, rv: &ir::Rvalue) bool {
        let k = rv.kind;
        if k == ir::RV_CAST && rv.b == ir::CAST_SIMD_ARRAY || self.vec_rv(b, rv) {
            return false;
        }
        if k == ir::RV_USE || k == ir::RV_BINARY || k == ir::RV_UNARY || k == ir::RV_CAST || k == ir::RV_REF || k == ir::RV_ADDR || k == ir::RV_LEN || k == ir::RV_DISCRIMINANT || k == ir::RV_SLICE {
            return true;
        }
        if k == ir::RV_AGGREGATE && (rv.c == ir::AGG_STRUCT || rv.c == ir::AGG_TUPLE || rv.c == ir::AGG_VARIANT) {
            return !self.agg_has_array_field(b, rv);
        }
        if k == ir::RV_AGGREGATE && rv.c == ir::AGG_ARRAY {
            return !self.agg_has_array_field(b, rv);
        }
        // Explicit safe-access checks emit as a single call (or the bare operand when PROVEN):
        // fusing the declaration keeps one C statement without reordering anything.
        if k == ir::RV_INTRINSIC && (ir::is_check(rv.c) || rv.c == ir::IN_SIZEOF || rv.c == ir::IN_ALIGNOF) {
            return true;
        }
        if k == ir::RV_CLOSURE {
            return !self.closure_has_array_cap(b, rv);
        }
        return false;
    }

    // Domination probe over one written place: if local `p.base` is a fusion candidate whose init
    // block does not dominate the writing block `bi`, the fused declaration would not dominate that
    // write, so the candidate is withdrawn.
    const fn dom_check_place(
        self: &Self,
        b: &ir::CoreBody,
        cf: &cfl::CFlow,
        pid: u32,
        bi: u32,
        init_blk: &Vector<u32>,
        out: &mut Vector<bool>,
    ) {
        let base = (*self.sx_coal.at(b.place(pid).base as usize)) as usize;
        if *init_blk.at(base) != cfl::NONE && !cf.dominates(*init_blk.at(base), bi) {
            out.set(base, true);
        }
    }

    // Choose locals that declare at their initializing write. A candidate's first write must be a
    // whole-local store with a single-initializer rvalue, and that write's block must dominate every
    // WRITE to the local, which, with the checker's definite-init guarantee, also dominates every
    // read (a read the init did not dominate would need a write the init did not dominate). So the
    // fused declaration is in scope and has run before any use on every path. A borrow of the local
    // is read where the local is not: the block must also dominate the local's storage ends, so
    // the declaration's C scope holds every point where the borrow may be read. Two near-linear
    // passes: first write and borrows per local, then a write-domination sweep.
    // Whether a block spelled after an enclosing loop may read the range-loop index that block `init`
    // initializes: the follow of an enclosing loop is spelled after that loop, out of the scope of a
    // declaration inside it, and a follow only the range loop reaches is an exit from its body that may
    // read the index (`loop { for i in 0..n { if f(i) { return i; } } }`).
    const fn index_read_past_outer_loop(b: &ir::CoreBody, cf: &cfl::CFlow, init: u32) bool {
        let t = b.block(init).term;
        let mut h = init;
        let mut outer = *cf.loop_of.at(init as usize);
        if t.kind == ir::TM_GOTO && *cf.is_header.at((*cf.thread.at(t.t0 as usize)) as usize) {
            h = *cf.thread.at(t.t0 as usize);
            outer = *cf.loop_parent.at(h as usize);
        }
        // Bounded: each step moves to an enclosing loop.
        for _ in 0..cf.n {
            if outer == cfl::NONE {
                return false;
            }
            let f = *cf.loop_follow.at(outer as usize);
            if f != cfl::NONE && cf.dominates(h, f) {
                return true;
            }
            outer = *cf.loop_parent.at(outer as usize);
        }
        return true;
    }

    fn compute_fusion(self: &mut Self, b: &ir::CoreBody, cf: &cfl::CFlow) {
        let n = b.locals_len();
        self.sx_fuse.clear();
        self.sx_declared.clear();
        self.sx_fuse.resize_default(n);
        self.sx_declared.resize_default(n);
        let mut init_blk = self.uget();
        let mut seen = self.bget();
        let mut bad = self.bget();
        let mut nread = self.uget();
        let mut direct_array = self.bget();
        let mut borrowed = self.bget();
        seen.resize_default(n);
        bad.resize_default(n);
        nread.resize_default(n);
        direct_array.resize_default(n);
        borrowed.resize_default(n);
        for _l in 0..n {
            init_blk.push(cfl::NONE);
        }
        // Pass 1: first write per local, in emission (reverse-postorder) order.
        for oi in 0..cf.order.len() {
            let bi = *cf.order.at(oi);
            let blk = b.block(bi);
            for si in 0..blk.stmt_len {
                let s = b.stmt(blk.stmt_start + si);
                let mut wl = ir::IR_NONE;
                let mut ok_init = false;
                let mut is_array_init = false;
                if s.kind == ir::ST_ASSIGN {
                    let pl = b.place(s.place);
                    let rv0 = b.rvalue(s.rvalue);
                    wl = *self.sx_coal.at(pl.base as usize);
                    ok_init = pl.proj_len == 0 && self.fusable_init_rvalue(b, &rv0);
                    is_array_init = rv0.kind == ir::RV_AGGREGATE && rv0.c == ir::AGG_ARRAY;
                    let mut src = ir::IR_NONE;
                    if rv0.kind == ir::RV_REF || rv0.kind == ir::RV_ADDR || rv0.kind == ir::RV_SLICE {
                        src = rv0.a;
                    } else if rv0.kind == ir::RV_USE && rv0.b != 0 && b.operand(rv0.a).kind != ir::OP_CONST {
                        src = b.operand(rv0.a).data; // an array's slice view
                    }
                    if src != ir::IR_NONE && !b.place_has_deref(src) {
                        borrowed.set((*self.sx_coal.at(b.place(src).base as usize)) as usize, true);
                    }
                }
                if wl != ir::IR_NONE && !*seen.at(wl as usize) {
                    seen.set(wl as usize, true);
                    if ok_init {
                        init_blk.set(wl as usize, bi);
                        direct_array.set(wl as usize, is_array_init);
                    } else {
                        bad.set(wl as usize, true);
                    }
                }
            }
            let t = blk.term;
            if t.kind == ir::TM_CALL {
                for d in 0..t.dests_len {
                    let dp = b.dest_arg((t.dests_start + d) as usize);
                    let pl = b.place(dp);
                    let wl = *self.sx_coal.at(pl.base as usize);
                    if !*seen.at(wl as usize) {
                        seen.set(wl as usize, true);
                        let mut call_init = t.dests_len == 1 && pl.proj_len == 0;
                        if call_init && pl.ty == TYPE_NONE {
                            let mut rs = self.sget();
                            call_init = self.untyped_ret_struct(b, wl, &mut rs);
                            self.sput(rs);
                        } else if call_init {
                            call_init = self.simple_decl_type(b, pl.ty);
                        }
                        if call_init && pl.ty != TYPE_NONE {
                            call_init = self.rty_y(b, pl.ty).kind != TypeKind::TYPE_ARRAY;
                        }
                        if call_init {
                            init_blk.set(wl as usize, bi);
                        } else {
                            bad.set(wl as usize, true);
                        }
                    }
                }
            }
        }
        // Pass 2: every WRITE must be dominated by its local's init block (definite-init then extends
        // this to reads); tally reads. Writes are whole/projected assigns, discriminant/deinit stores,
        // and call destinations. A drop is checked too: a flag-guarded drop of a temporary made on
        // one side of a branch (`a && f(T::new())`) runs where the init does not dominate.
        for oi in 0..cf.order.len() {
            let bi = *cf.order.at(oi);
            let blk = b.block(bi);
            for si in 0..blk.stmt_len {
                let s = b.stmt(blk.stmt_start + si);
                if s.kind == ir::ST_ASSIGN {
                    self.dom_check_place(b, cf, s.place, bi, &init_blk, &mut bad);
                } else if s.kind == ir::ST_STORAGE_DEAD {
                    let l = (*self.sx_coal.at(s.a as usize)) as usize;
                    if *borrowed.at(l) && *init_blk.at(l) != cfl::NONE && !cf.dominates(*init_blk.at(l), bi) {
                        bad.set(l, true);
                    }
                }
            }
            let t = blk.term;
            if t.kind == ir::TM_CALL {
                for d in 0..t.dests_len {
                    self.dom_check_place(b, cf, b.dest_arg((t.dests_start + d) as usize), bi, &init_blk, &mut bad);
                }
            } else if t.kind == ir::TM_DROP {
                self.dom_check_place(b, cf, t.a, bi, &init_blk, &mut bad);
            }
        }
        for l in 0..n {
            let rb = (*self.sx_coal.at(l)) as usize;
            nread.set(rb, nread[rb] + self.sx_uses[l]);
        }
        // A guarded drop reads its move flag, a local carried on args_start, not an operand.
        for bi in 0..b.blocks_len() {
            let t = b.block(bi as u32).term;
            if t.kind == ir::TM_DROP && t.args_len == 1 {
                let fl = (*self.sx_coal.at(t.args_start as usize)) as usize;
                nread.set(fl, *nread.at(fl) + 1);
            }
        }
        for l in 0..n {
            let st = b.local(l as u32).storage;
            if st != ir::LS_USER && st != ir::LS_TEMP && st != ir::LS_INL {
                continue;
            }
            if *self.sx_coal.at(l) != l as u32 || l < b.returns as usize {
                continue;
            }
            if *self.sx_inline.at(l) != ir::IR_NONE || *bad.at(l) || *init_blk.at(l) == cfl::NONE {
                continue;
            }
            // A general initializer must sit outside every loop because C dominance does not imply
            // lexical scope across a loop exit. A range-loop index is scoped to that loop and may
            // declare at its initializer even when the loop is nested.
            if *cf.loop_of.at((*init_blk.at(l)) as usize) != cfl::NONE {
                if b.local(l as u32).dkind != ir::LK_FOR || CEmit::index_read_past_outer_loop(b, cf, *init_blk.at(l)) {
                    continue;
                }
            }
            let mut decl_ok = self.simple_decl_type(b, b.local(l as u32).ty);
            if b.local(l as u32).ty == TYPE_NONE {
                let mut rs = self.sget();
                decl_ok = self.untyped_ret_struct(b, l as u32, &mut rs);
                self.sput(rs);
            }
            // A borrowed local is read through its borrows (`&mut a.data[i]` of an indexing).
            if *nread.at(l) == 0 && !*borrowed.at(l) || !decl_ok {
                continue;
            }
            {
                if self.rty_y(b, b.local(l as u32).ty).kind == TypeKind::TYPE_ARRAY && !*direct_array.at(l) {
                    continue;
                }
            }
            if self.cap_on && l as u32 >= self.cap_base {
                continue;
            }
            self.sx_fuse.set(l, true);
        }
        self.uput(init_blk);
        self.uput(nread);
        self.bput(seen);
        self.bput(bad);
        self.bput(direct_array);
        self.bput(borrowed);
    }

    // Whether a statement produces C output (so it "runs" between a forwarded call and its use).
    fn stmt_emits(self: &mut Self, b: &ir::CoreBody, s: &ir::Statement) bool {
        if s.kind == ir::ST_STORAGE_LIVE || s.kind == ir::ST_STORAGE_DEAD {
            return false;
        }
        if self.is_dead_store(b, s) || self.is_coalesced_store(b, s) || self.is_inlined_store(b, s) {
            return false;
        }
        if s.kind == ir::ST_ASSIGN && b.rvalue(s.rvalue).kind == ir::RV_SIMD {
            return true;
        }
        if s.kind == ir::ST_ASSIGN && b.place(s.place).ty != TYPE_NONE && self.erased(b, b.place(s.place).ty) {
            return false;
        }
        return true;
    }

    // Forward a single-return call result into its one use. `_r = f(..)` (a call terminator) followed
    // by a use of `_r` in the continuation block, with nothing emitted between them, folds to spelling
    // `f(..)` at the use: `return _r;` becomes `return f(..);`, `x = _r;` becomes `x = f(..);`, and a
    // condition `_r != 5` becomes `f(..) != 5`. The call still executes at the same point (nothing runs
    // between), and the continuation's sole predecessor is this call, so no path skips it.
    fn compute_call_fwd(self: &mut Self, b: &ir::CoreBody, cf: &cfl::CFlow) {
        let n = b.locals_len();
        self.sx_call_fwd.clear();
        self.sx_cs_pool.clear();
        self.sx_cs_off.clear();
        self.sx_cs_len.clear();
        self.sx_call_fwd.resize_default(n);
        self.sx_cs_off.resize_default(n);
        self.sx_cs_len.resize_default(n);
        let mut bad = self.bget();
        let mut ncall = self.uget();
        // Locals a pointer may reach: a borrow, a slice, a call argument or a drop takes their storage.
        let mut esc = self.bget();
        bad.resize_default(n);
        ncall.resize_default(n);
        esc.resize_default(n);
        // A local read in part other than `*l` (`sx_bare`, `sx_deref`).
        for l in 0..n {
            bad.set(l, self.sx_uses[l] != self.sx_bare[l] + self.sx_deref[l]);
        }
        for si in 0..b.stmts_len() {
            let s = b.stmt(si as u32);
            if s.kind == ir::ST_ASSIGN {
                if !self.is_coalesced_store(b, &s) {
                    // Any other store defeats the single-def call dest.
                    bad.set(b.place(s.place).base as usize, true);
                }
                let rv = b.rvalue(s.rvalue);
                if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR || rv.kind == ir::RV_LEN || rv.kind == ir::RV_DISCRIMINANT || rv.kind == ir::RV_SLICE {
                    bad.set(b.place(rv.a).base as usize, true);
                }
                if (rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR || rv.kind == ir::RV_SLICE) && !b.place_has_deref(
                    rv.a,
                ) {
                    esc.set(b.place(rv.a).base as usize, true);
                } else if rv.kind == ir::RV_USE && rv.b != 0 && b.operand(rv.a).kind != ir::OP_CONST {
                    esc.set(b.place(b.operand(rv.a).data).base as usize, true);
                } else if ir::has_op_range(&rv) && rv.kind != ir::RV_AGGREGATE && rv.kind != ir::RV_SIMD {
                    // A closure takes its by-reference captures, inline assembly its outputs.
                    for i in 0..rv.b {
                        let op = b.operand(b.oper_arg((rv.a + i) as usize));
                        if op.kind != ir::OP_CONST {
                            esc.set(b.place(op.data).base as usize, true);
                        }
                    }
                }
            }
        }
        for bi in 0..b.blocks_len() {
            let t = b.block(bi as u32).term;
            if t.kind == ir::TM_DROP {
                esc.set(b.place(t.a).base as usize, true);
            } else if t.kind == ir::TM_CALL {
                for i in 0..t.args_len {
                    let op = b.operand(b.oper_arg((t.args_start + i) as usize));
                    if op.kind != ir::OP_CONST && !b.place_has_deref(op.data) {
                        esc.set(b.place(op.data).base as usize, true);
                    }
                }
                if t.callee.node == NODE_NONE && b.operand(t.a).kind != ir::OP_CONST {
                    esc.set(b.place(b.operand(t.a).data).base as usize, true);
                }
            }
            if *self.sx_drop.at(bi) {
                bad.set(b.place(t.a).base as usize, true);
            } else if t.kind == ir::TM_CALL {
                for d in 0..t.dests_len {
                    let dp = b.place(b.dest_arg((t.dests_start + d) as usize));
                    if dp.proj_len == 0 {
                        ncall.set(dp.base as usize, *ncall.at(dp.base as usize) + 1);
                    } else {
                        bad.set(dp.base as usize, true);
                    }
                }
            }
        }
        for bi in 0..b.blocks_len() {
            if !*cf.reach.at(bi) {
                continue;
            }
            let t = b.block(bi as u32).term;
            if t.kind != ir::TM_CALL || t.dests_len != 1 || t.proved == ir::CP_BOUNDS {
                continue;
            }
            let dp = b.place(b.dest_arg(t.dests_start as usize));
            let r = dp.base;
            let root = *self.sx_coal.at(r as usize);
            if dp.proj_len != 0 || r as usize < b.returns as usize {
                continue;
            }
            let cont = cf.succ(b, bi as u32, 0);
            let cblk = b.block(cont);
            let assert_use = self.assert_call_use(b, &cblk, root);
            let uses = self.sx_bare[root as usize] + self.sx_deref[root as usize];
            if *ncall.at(r as usize) != 1 || *bad.at(r as usize) || *bad.at(root as usize) || uses != 1 && !(assert_use && uses == 2) {
                continue;
            }
            if self.erased(b, b.local(root).ty) {
                continue;
            }
            // A fixed-array result stores through a `_ret` carrier + memcpy, not a plain expression.
            {
                if self.arr_n(b, b.local(root).ty) > 0 {
                    continue;
                }
            }
            // An aggregate result is taken by address in the equality/ordering/overload dispatch, and
            // C forbids the address of a call rvalue; fold it only into a whole-value copy or return.
            let scalar = self.is_scalar(b, b.local(root).ty);
            // The use must sit in the continuation with nothing emitted before it.
            let mut before = false;
            let mut used = false;
            for si in 0..cblk.stmt_len {
                let s = b.stmt(cblk.stmt_start + si);
                if s.kind == ir::ST_ASSIGN && self.rvalue_reads_call_use(b, s.rvalue, root) {
                    // A repeat spells its element at every element: the call keeps its temp and runs once.
                    if b.rvalue(s.rvalue).kind == ir::RV_REPEAT {
                        before = true;
                        break;
                    }
                    // A use that emits no statement cannot receive the forwarded call. Keep the call
                    // as its own statement so its side effect remains, then elide the unused copy.
                    if !self.stmt_emits(b, &s) {
                        if assert_use && scalar && self.is_inlined_store(b, &s) {
                            used = true;
                        } else {
                            before = true;
                        }
                        break;
                    }
                    used = (scalar || b.rvalue(s.rvalue).kind == ir::RV_USE) && self.fwd_keeps(b, &s, root, &esc);
                    // The sole read, but not a foldable position -> keep the temp.
                    before = !used;
                    break;
                }
                if self.stmt_emits(b, &s) {
                    before = true;
                    break;
                }
            }
            if !used && !before && scalar {
                let ct = cblk.term;
                if (ct.kind == ir::TM_SWITCH || ct.kind == ir::TM_ASSERT) && self.op_is_bare_local(b, ct.a, root) {
                    used = true;
                }
            }
            if used && !before {
                self.sx_call_fwd.set(r as usize, true);
                self.sx_call_fwd.set(root as usize, true);
            }
        }
        self.agg_call_fwd(b, cf, &bad, &ncall, &esc);
        self.uput(ncall);
        self.bput(bad);
        self.bput(esc);
    }

    // Forward the results of a run of calls into the aggregate store they fill. Calls `_a = f(..)`,
    // `_b = g(..)` in a chain of blocks that emit nothing else, followed by `x = [_a, _b]`, spell
    // `x[0] = f(..); x[1] = g(..);`: each call moves to its element's store, past only the calls
    // after it, so a forwarded set is a suffix of the chain in element order. A store the emitter
    // writes as one initializer (a compound literal, a fused array declaration) evaluates its
    // members unordered: one call forwards, and only when it cannot change the other members.
    fn agg_call_fwd(
        self: &mut Self,
        b: &ir::CoreBody,
        cf: &cfl::CFlow,
        bad: &Vector<bool>,
        ncall: &Vector<u32>,
        esc: &Vector<bool>,
    ) {
        let mut done = self.bget();
        let mut chain = self.uget();
        done.resize_default(b.blocks_len());
        for oi in 0..cf.order.len() {
            let head = *cf.order.at(oi);
            if *done.at(head as usize) || b.block(head).term.kind != ir::TM_CALL {
                continue;
            }
            // The chain: call blocks, each the only content of its block after the first, ending in
            // the block whose first emitted statement is the use.
            chain.clear();
            let mut c = head;
            loop {
                done.set(c as usize, true);
                chain.push(c);
                let nx = cf.succ(b, c, 0);
                if nx == cfl::NONE || *done.at(nx as usize) || b.block(nx).term.kind != ir::TM_CALL || chain.len() >= b.blocks_len() {
                    c = nx;
                    break;
                }
                let nb = b.block(nx);
                let mut emits = false;
                for si in 0..nb.stmt_len {
                    let st = b.stmt(nb.stmt_start + si);
                    emits = emits || self.stmt_emits(b, &st);
                }
                if emits {
                    c = nx;
                    break;
                }
                c = nx;
            }
            if c == cfl::NONE {
                continue;
            }
            let ublk = b.block(c);
            let mut sx = ir::IR_NONE;
            for si in 0..ublk.stmt_len {
                let st = b.stmt(ublk.stmt_start + si);
                if self.stmt_emits(b, &st) {
                    sx = ublk.stmt_start + si;
                    break;
                }
            }
            if sx == ir::IR_NONE {
                continue;
            }
            let s = b.stmt(sx);
            if s.kind != ir::ST_ASSIGN || b.rvalue(s.rvalue).kind != ir::RV_AGGREGATE {
                continue;
            }
            let rv = b.rvalue(s.rvalue);
            let pl = b.place(s.place);
            let sroot = *self.sx_coal.at(pl.base as usize);
            let elementwise = rv.c == ir::AGG_ARRAY && pl.proj_len == 0 && self.rty_y(b, b.local(sroot).ty).kind == TypeKind::TYPE_ARRAY && !*self.sx_fuse.at(
                sroot as usize,
            );
            // Walk the chain from its end: each forwarded call fills an earlier element than the
            // one after it.
            let mut next_elem = rv.b;
            let mut first = chain.len();
            let mut k = chain.len();
            while k > 0 {
                k -= 1;
                let at = self.agg_call_elem(b, chain[k], &rv, bad, ncall);
                if at >= next_elem || !elementwise && first != chain.len() {
                    break;
                }
                next_elem = at;
                first = k;
            }
            if first == chain.len() {
                continue;
            }
            if !elementwise {
                // One call in an initializer: every other member must be a value it cannot change.
                let mut kept = true;
                for i in 0..rv.b {
                    let opid = b.oper_arg((rv.a + i) as usize);
                    if i != next_elem && opid != ir::IR_NONE && !self.fwd_value_kept(b, opid, esc) {
                        kept = false;
                    }
                }
                if !kept {
                    continue;
                }
            }
            for j in first..chain.len() {
                let t = b.block(chain[j]).term;
                let r = b.place(b.dest_arg(t.dests_start as usize)).base;
                self.sx_call_fwd.set(r as usize, true);
                self.sx_call_fwd.set((*self.sx_coal.at(r as usize)) as usize, true);
            }
        }
        self.bput(done);
        self.uput(chain);
    }

    // The element of aggregate `rv` that the result of call block `bi` fills, when that result can
    // be spelled there: its only use, a single-return call into a whole fresh local that holds no
    // fixed array and no erased type. `rv.b` (no element) otherwise.
    fn agg_call_elem(
        self: &mut Self,
        b: &ir::CoreBody,
        bi: u32,
        rv: &ir::Rvalue,
        bad: &Vector<bool>,
        ncall: &Vector<u32>,
    ) u32 {
        let t = b.block(bi).term;
        if t.dests_len != 1 || t.proved == ir::CP_BOUNDS {
            return rv.b;
        }
        let dp = b.place(b.dest_arg(t.dests_start as usize));
        let r = dp.base;
        let root = *self.sx_coal.at(r as usize);
        if dp.proj_len != 0 || r < b.returns || *self.sx_call_fwd.at(root as usize) || *ncall.at(r as usize) != 1 || *bad.at(
            r as usize,
        ) || *bad.at(root as usize) || self.sx_bare[root as usize] != 1 || self.sx_deref[root as usize] != 0 {
            return rv.b;
        }
        if self.erased(b, b.local(root).ty) || self.arr_n(b, b.local(root).ty) > 0 {
            return rv.b;
        }
        for i in 0..rv.b {
            if self.op_is_bare_local(b, b.oper_arg((rv.a + i) as usize), root) {
                return i;
            }
        }
        return rv.b;
    }

    // Whether statement `s`, which reads the result `root` of the call before it, may spell that
    // call: C evaluates a call unordered with the other operand of an operator and with the address
    // of the store's place, so neither may read what the call can change. A constant, and a local no
    // pointer reaches (`esc`) read whole, are safe; so is a store's place whose address only such
    // locals give (one leading dereference, indexes by them).
    fn fwd_keeps(self: &Self, b: &ir::CoreBody, s: &ir::Statement, root: u32, esc: &Vector<bool>) bool {
        let rv = b.rvalue(s.rvalue);
        if rv.kind == ir::RV_BINARY {
            let other = pick(self.op_is_call_use(b, rv.a, root), rv.b, rv.a);
            if !self.fwd_value_kept(b, other, esc) {
                return false;
            }
        }
        let pl = b.place(s.place);
        for i in 0..pl.proj_len {
            let pj = b.proj(pl.proj_start + i);
            if pj.kind == ir::PJ_DEREF && i != 0 || pj.kind == ir::PJ_INDEX_OP && !self.fwd_value_kept(b, pj.data, esc) {
                return false;
            }
            if (pj.kind == ir::PJ_DEREF || pj.kind == ir::PJ_INDEX_OP || pj.kind == ir::PJ_INDEX_CONST) && !self.fwd_local_kept(
                b,
                pl.base,
                esc,
            ) {
                return false;
            }
        }
        return true;
    }

    // An operand a call cannot change: a constant, or a whole local `fwd_local_kept` admits that
    // spells as itself.
    fn fwd_value_kept(self: &Self, b: &ir::CoreBody, opid: u32, esc: &Vector<bool>) bool {
        let op = b.operand(opid);
        if op.kind == ir::OP_CONST {
            return true;
        }
        let pl = b.place(op.data);
        return pl.proj_len == 0 && *self.sx_inline.at(pl.base as usize) == ir::IR_NONE && !*self.sx_call_fwd.at(
            pl.base as usize,
        ) && self.fwd_local_kept(b, pl.base, esc);
    }

    // A local a call cannot change: no pointer reaches it (`esc`), and it is no item that can change
    // (a constant's value is fixed), no array argument (a pointer in C) and no closure capture
    // (environment storage).
    fn fwd_local_kept(self: &Self, b: &ir::CoreBody, l: u32, esc: &Vector<bool>) bool {
        let d = b.local(l);
        if d.storage == ir::LS_STATIC_REF {
            if d.item.node == NODE_NONE || Ast::in_body(d.item.node) {
                return false;
            }
            let n = self.p().module_ast_const(d.item.module).at_const(d.item.node);
            return n.kind == NodeKind::NODE_FUNCTION || n.kind == NodeKind::NODE_GENERIC_PARAM || n.kind == NodeKind::NODE_CONST && !n.as_const_def().is_static_mut && !n.as_const_def().is_extern;
        }
        if esc[l as usize] || self.cap_on && l >= self.cap_base && l < b.returns + b.args {
            return false;
        }
        return d.storage != ir::LS_ARG || self.rty_y(b, d.ty).kind != TypeKind::TYPE_ARRAY;
    }

    fn assert_call_use(self: &mut Self, b: &ir::CoreBody, blk: &ir::BasicBlock, l: u32) bool {
        let t = blk.term;
        if t.kind != ir::TM_ASSERT || t.args_len != 4 {
            return false;
        }
        let mut diag: u32 = 0;
        for i in 0..2 {
            if self.op_is_call_use(b, b.oper_arg((t.args_start + i as u32) as usize), l) {
                diag += 1;
            }
        }
        if diag != 1 {
            return false;
        }
        for i in 0..blk.stmt_len {
            let s = b.stmt(blk.stmt_start + i);
            if s.kind == ir::ST_ASSIGN && self.rvalue_reads_call_use(b, s.rvalue, l) {
                return self.is_inlined_store(b, &s);
            }
            if self.stmt_emits(b, &s) {
                return false;
            }
        }
        return false;
    }

    // Locals, labels, blocks and the closing brace, shared by plain functions and closures.
    fn emit_body_core(self: &mut Self, b: &ir::CoreBody) bool {
        if !self.render_all && !self.renders(b.module) {
            // The module's native object needs no C body.
            return true;
        }
        if self.cf_ext != null {
            return self.emit_body_core_cf(b, unsafe &*self.cf_ext);
        }
        let mut cf = self.cfget();
        let dm = self.pr.start();
        cf.build_into(b);
        self.pr.stop(prb::P_DECL, dm);
        let ok9 = self.emit_body_core_cf(b, &cf);
        self.cfput(cf);
        return ok9;
    }

    fn emit_body_core_cf(self: &mut Self, b: &ir::CoreBody, cf: &cfl::CFlow) bool {
        // The body renders into the TU buffer taken out of `self`, so every renderer writes to it
        // while `self` stays borrowed; nothing else may touch `self.out` meanwhile.
        let mut o = replace(&mut self.out, String::new());
        self.lit_on = true;
        self.lit_ids.clear();
        self.lit_decls.truncate(0);
        let ok = self.emit_body_core_o(&mut o, b, cf);
        self.lit_on = false;
        assert(self.out.len() == 0);
        self.out = o;
        return ok;
    }

    // A local declaration's class: 3 erased (no C), 4 never, 2 spelled by ty_c.
    fn decl_class(self: &mut Self, b: &ir::CoreBody, t: TypeId) u8 {
        let y = self.rty_y(b, t);
        if self.erased(b, t) {
            return 3;
        }
        if y.kind == TypeKind::TYPE_NEVER {
            return 4;
        }
        return 2;
    }

    fn emit_body_core_o(self: &mut Self, o: &mut String, b: &ir::CoreBody, cf: &cfl::CFlow) bool {
        assert(self.sx_nest == 0);
        self.ml_cf = cf;
        let dm = self.pr.start();
        self.compute_loop_inline(b, cf);
        self.compute_fusion(b, cf);
        self.compute_call_fwd(b, cf);
        self.lf_scan(b, cf);
        // A gather whose indexes a slice load gave on its straight path: its lanes read the slice.
        self.gather_loads(b, cf);
        let ret_dead = !self.ret_slot_live(b, cf);
        let dead_only = self.mark_reached_writes(b, cf);
        // The instances of inlined calls whose per-instantiation static_asserts still run: their
        // symbols demand them, as the calls did.
        for i in 0..b.demands.len() {
            let mut s9 = self.sget();
            let t9 = *b.demands.at(i);
            let _ = self.term_callee_sym(b, &t9, true, &mut s9);
            self.sput(s9);
        }
        self.pr.stop(prb::P_DECL, dm);
        // Preemption tick, function-local so the C compiler can keep it in a register: the TLS
        // countdown cost a load+store on every loop back-edge. A loop reaching 2048 back-edges
        // still hits the hook; the cross-call accumulation the TLS tick had was incidental.
        if b.has_safepoint() && self.ticks_on(b) {
            o.push_str("  int32_t __sc_spc = 2048;\n");
        }
        // Every non-argument local declares up front, explicitly typed; unit locals carry no C.
        for l in 0..b.locals_len() {
            if self.ml_lf.len() != 0 && self.ml_lf[l].state != LF_NONE && self.ml_alias[l] == ir::IR_NONE {
                // A lane-mask local's temps (`lf_scan`), whatever its own value's spelling.
                let f = self.ml_lf[l];
                for k in 0..f.pl.chunks {
                    o.push_str("  ");
                    if !self.entry_ty(f.pl.entry, VP_RET, format("__sc_ml{}_{}", l, k).as_str(), o) {
                        return false;
                    }
                    o.push_str(";\n");
                }
            }
            let st = b.local(l as u32).storage;
            if st == ir::LS_ARG {
                continue;
            }
            if *self.sx_coal.at(l) != l as u32 {
                // Coalesced into another local; shares its declaration.
                continue;
            }
            if dead_only && l >= b.returns as usize && st != ir::LS_STATIC_REF && !self.sx_rw[l] && !self.sx_addr[l] {
                // Only blocks the C never reaches write it: no reached code reads it either.
                continue;
            }
            if l >= b.returns as usize && !*self.sx_used.at(l) {
                // Referenced nowhere: a dead temporary, not declared.
                continue;
            }
            if *self.sx_inline.at(l) != ir::IR_NONE {
                // Single-use pure temp: inlined at its read, no declaration.
                continue;
            }
            if self.ml_lf.len() != 0 && self.ml_lf[l].state != LF_NONE {
                // A lane-mask local (`lf_scan`): a value only when it keeps its bits.
                if self.ml_lf[l].state == LF_LANES {
                    continue;
                }
            } else {
                let ml = if self.simd_on && b.local(l as u32).ty != TYPE_NONE && self.rty_y(b, b.local(l as u32).ty).kind == TypeKind::TYPE_MASK {
                    self.lane_only(b, l as u32);
                    self.ml_root(l as u32)
                } else {
                    ir::IR_NONE
                };
                let mut to = BuiltinType::BT_VOID;
                if ml != ir::IR_NONE && self.ml_lanes(b, ml, &mut to) {
                    // A comparison in lane-mask temporaries, or the copy its `choose` reads: no value.
                    continue;
                }
            }
            if *self.sx_fuse.at(l) {
                // Declares at its initializing write instead of up front.
                continue;
            }
            if *self.sx_call_fwd.at(l) {
                // A forwarded call result: its call spells `f(..)` at the read, no storage.
                continue;
            }
            if l == 0 && ret_dead {
                // Return-slot forwarding made `_0` dead; drop its declaration.
                continue;
            }
            if b.local(l as u32).ty == TYPE_NONE {
                // Untyped temps recover their type from whatever writes them (rvalue target or a
                // call destination); scalars fall back to int64_t.
                if self.pack_void(b, l as u32) {
                    // The results of a call that returns C `void`: no storage.
                    continue;
                }
                let mut retsym = self.sget();
                let multi = self.untyped_ret_struct(b, l as u32, &mut retsym);
                if multi {
                    o.push_str("  ");
                    o.push_string(&retsym);
                    o.push_str(" _");
                    o.push_u64(l as u64);
                    o.push_str(";\n");
                }
                self.sput(retsym);
                if multi {
                    continue;
                }

                let rt0 = self.untyped_local_ty(b, l as u32);
                if rt0 != TYPE_NONE {
                    let mut nm3 = String::from_str("_");
                    nm3.push_u64(l as u64);
                    o.push_str("  ");
                    let ok3 = self.ty_c(b.module, rt0, &nm3, o);
                    o.push_str(";\n");

                    if !ok3 {
                        return false;
                    }
                    continue;
                }
                o.push_str("  int64_t _");
                o.push_u64(l as u64);
                o.push_str(";\n");
                continue;
            }
            // Substituted bodies re-resolve generic-dependent types per instantiation, memo-free.
            // Substitution-free: one classification per (module, TypeId) covers the open-array,
            // never, and unit checks too; the per-local resolve chain runs once, not per body.
            let mut slot: u64 = 0;
            let mut md: u8 = 2;
            if self.mg.subs.len() != 0 {
                md = self.decl_class(b, b.local(l as u32).ty);
            } else {
                let dk = skey_mix(self.mg.mark_ctx as u64, b.module as u64 << 32 | b.local(l as u32).ty as u64);
                slot = (switch self.decl_memo.get(&dk) {
                    Some(v) => *v,
                    None => {
                        let mut t0 = String::new();
                        let mut md0 = self.decl_class(b, b.local(l as u32).ty);
                        let mut tx = String::new();
                        if md0 == 2 && self.ty_c(b.module, b.local(l as u32).ty, "", &mut t0) && self.ty_c(
                            b.module,
                            b.local(l as u32).ty,
                            "x",
                            &mut tx,
                        ) {
                            let mut probe = String::from_str(&t0);
                            probe.push_str("x");
                            if tx.as_str() == probe.as_str() {
                                md0 = 1;
                            } else {
                                probe.truncate(t0.len());
                                probe.push_str(" x");
                                if tx.as_str() == probe.as_str() {
                                    md0 = 0;
                                }
                            }
                        }
                        let ix = self.decl_txt.len() as u64;
                        self.decl_txt.push(t0);
                        self.decl_mode.push(md0);
                        self.decl_memo.insert(dk, ix);
                        ix
                    },
                });
                md = self.decl_mode[slot as usize];
            }
            if md == 3 {
                continue;
            }
            if md == 4 {
                // Never-typed temps only appear on dead paths; a scalar placeholder keeps
                // their (unreachable) reads compilable.
                o.push_str("  int64_t _");
                o.push_u64(l as u64);
                o.push_str(";\n");
                continue;
            }
            if st == ir::LS_STATIC_REF {
                // Reads spell the item's own symbol; the local never declares.
                continue;
            }
            let mut nm = self.sget();
            self.lspell(l as u32, &mut nm);
            let mut ok = true;
            if md != 2 {
                o.push_str("  ");
                o.push_string(self.decl_txt.at(slot as usize));
                if md == 0 {
                    o.push_str(" ");
                }
                o.push_string(&nm);
                o.push_str(";\n");
            } else {
                let mut ts = self.sget();
                ok = self.ty_c(b.module, b.local(l as u32).ty, &nm, &mut ts);
                if ok {
                    o.push_str("  ");
                    o.push_string(&ts);
                    o.push_str(";\n");
                }
                self.sput(ts);
            }
            self.sput(nm);
            if !ok {
                return false;
            }
        }
        let lit_at = o.len();
        let mut ok2 = false;
        if cf.reducible && self.plan_structured(o, b, cf) {
            ok2 = self.emit_structured(o, b, cf);
        } else {
            ok2 = self.emit_layout(o, b, cf);
        }
        if !ok2 {
            return false;
        }
        if self.lit_decls.len() != 0 {
            // The long string constants the statements spell, declared ahead of them.
            o.insert_str(lit_at, &self.lit_decls);
        }
        if b.returns == 1 && self.erased(b, b.local(0).ty) && o.as_str().ends_with("  return;\n") {
            o.truncate(o.len() - 10);
        }
        o.push_str("}\n");
        return self.err.len() == 0;
    }

    // Emit reachable blocks in reverse-postorder: a label only where a goto lands, fall-through
    // when the sole successor is the next block, one goto otherwise. Unreachable blocks, the dead
    // fall-off sentinels, and jump-to-next chains never appear. Structured `if`/`switch`/loops are
    // layered on this by emit_body_core's structural pass; this is the goto-correct fallback.
    fn emit_layout(self: &mut Self, o: &mut String, b: &ir::CoreBody, cf: &cfl::CFlow) bool {
        let m = cf.order.len();
        let mut need = self.bget();
        let mut skip = self.bget();
        let mut chain_default = self.uget();
        let mut chain_target = self.uget();
        let mut chain_kind = self.uget();
        need.resize_default(b.blocks_len());
        skip.resize_default(b.blocks_len());
        chain_kind.resize_default(b.blocks_len());
        for _i in 0..b.blocks_len() {
            chain_default.push(cfl::NONE);
            chain_target.push(cfl::NONE);
        }
        // Pattern OR arms lower as a chain of one-case switches. Merge a chain only when every
        // continuation has one predecessor and emits no statement.
        for i in 0..m {
            let x = *cf.order.at(i);
            if *skip.at(x as usize) {
                continue;
            }
            let t = b.block(x).term;
            if t.kind != ir::TM_SWITCH || t.sw_len != 1 {
                continue;
            }
            let target = cf.succ(b, x, 0);
            let mut cur = x;
            let mut d = cf.succ(b, cur, 1);
            while *cf.preds.at(d as usize) == 1 && self.block_output_empty(b, d) {
                let dt = b.block(d).term;
                if dt.kind != ir::TM_SWITCH || dt.sw_len != 1 || cf.succ(b, d, 0) != target {
                    break;
                }
                skip.set(d as usize, true);
                cur = d;
                d = cf.succ(b, cur, 1);
            }
            if cur != x {
                chain_default.set(x as usize, d);
                chain_target.set(x as usize, target);
                chain_kind.set(x as usize, 1);
            }
        }
        // Inclusive ranges lower as two true-edge comparisons with the same false edge.
        for i in 0..m {
            let x = *cf.order.at(i);
            if *skip.at(x as usize) {
                continue;
            }
            let t = b.block(x).term;
            if t.kind != ir::TM_SWITCH || t.sw_len != 1 {
                continue;
            }
            let mid = cf.succ(b, x, 0);
            if *cf.preds.at(mid as usize) != 1 || !self.block_output_empty(b, mid) {
                continue;
            }
            let mt = b.block(mid).term;
            let fail = cf.succ(b, x, 1);
            if mt.kind == ir::TM_SWITCH && mt.sw_len == 1 && cf.succ(b, mid, 1) == fail {
                skip.set(mid as usize, true);
                chain_default.set(x as usize, fail);
                chain_target.set(x as usize, cf.succ(b, mid, 0));
                chain_kind.set(x as usize, 2);
            }
        }
        for i in 0..m {
            let x = *cf.order.at(i);
            if *skip.at(x as usize) {
                continue;
            }
            let mut ni = i + 1;
            while ni < m && *skip.at((*cf.order.at(ni)) as usize) {
                ni += 1;
            }
            let next = if ni < m {
                *cf.order.at(ni)
            } else {
                cfl::NONE
            };
            let t = b.block(x).term;
            if t.kind == ir::TM_SWITCH {
                let mut cs = cfl::NONE;
                if self.const_switch_succ(b, cf, x, &mut cs) {
                    if cs != next {
                        need.set(cs as usize, true);
                    }
                } else if *chain_default.at(x as usize) != cfl::NONE {
                    need.set((*chain_target.at(x as usize)) as usize, true);
                    let ot = *chain_default.at(x as usize);
                    if ot != next {
                        need.set(ot as usize, true);
                    }
                } else {
                    for k in 0..t.sw_len {
                        need.set(cf.succ(b, x, k) as usize, true);
                    }
                    let ot = cf.succ(b, x, t.sw_len);
                    if ot != next {
                        need.set(ot as usize, true);
                    }
                }
            } else if t.kind != ir::TM_RETURN && t.kind != ir::TM_UNREACHABLE {
                let s = cf.succ(b, x, 0);
                if s != next {
                    need.set(s as usize, true);
                }
            }
        }
        let mut ok = true;
        for i in 0..m {
            if !ok {
                break;
            }
            let x = *cf.order.at(i);
            if *skip.at(x as usize) {
                continue;
            }
            let mut ni = i + 1;
            while ni < m && *skip.at((*cf.order.at(ni)) as usize) {
                ni += 1;
            }
            let next = if ni < m {
                *cf.order.at(ni)
            } else {
                cfl::NONE
            };
            if *need.at(x as usize) {
                o.push_str("bb_");
                o.push_u64(x);
                o.push_str(": ;\n");
            }
            let blk = b.block(x);
            if !self.emit_block_content(o, b, x) {
                ok = false;
                break;
            }
            if blk.term.kind == ir::TM_SWITCH {
                let mut cs = cfl::NONE;
                if self.const_switch_succ(b, cf, x, &mut cs) {
                    if cs != next {
                        o.push_str("  goto bb_");
                        o.push_u64(cs);
                        o.push_str(";\n");
                    }
                } else {
                    let cd = *chain_default.at(x as usize);
                    if cd != cfl::NONE {
                        ok = self.emit_switch_chain(
                            o,
                            b,
                            cf,
                            x,
                            *chain_target.at(x as usize),
                            cd,
                            *chain_kind.at(x as usize) != 1,
                        );
                        if ok && cd != next {
                            o.push_str("  goto bb_");
                            o.push_u64(cd);
                            o.push_str(";\n");
                        }
                    } else {
                        ok = self.emit_switch_gotos(o, b, cf, x, next);
                    }
                    if !ok {
                        break;
                    }
                }
            } else if blk.term.kind != ir::TM_RETURN && blk.term.kind != ir::TM_UNREACHABLE {
                let s = cf.succ(b, x, 0);
                if s != next {
                    o.push_str("  goto bb_");
                    o.push_u64(s);
                    o.push_str(";\n");
                }
            }
        }
        self.bput(need);
        self.bput(skip);
        self.uput(chain_default);
        self.uput(chain_target);
        self.uput(chain_kind);
        return ok;
    }

    // Whether block `x` emits no C: every statement is a marker or is elided (dead, coalesced,
    // inlined, or unit). Such a loop header is pure condition evaluation, so it reconstructs as a
    // native `while (cond)` instead of `while (1) { if (cond) .. else break; }`.
    fn block_output_empty(self: &mut Self, b: &ir::CoreBody, x: u32) bool {
        let blk = b.block(x);
        for i in 0..blk.stmt_len {
            let st = b.stmt(blk.stmt_start + i);
            if self.stmt_emits(b, &st) {
                return false;
            }
        }
        return true;
    }

    // One `if (..) goto bb_target;` over a switch chain from `x`: an OR chain follows each test's
    // fall-through edge until `end`; an AND pair (`and`) joins `x`'s test with its match edge's test,
    // and holds only when that second test falls through to `end`.
    fn emit_switch_chain(
        self: &mut Self,
        o: &mut String,
        b: &ir::CoreBody,
        cf: &cfl::CFlow,
        x: u32,
        target: u32,
        end: u32,
        and: bool,
    ) bool {
        let mut cur = x;
        o.push_str("  if (");
        let mut d = self.sget();
        let mut n: u32 = 0;
        loop {
            let t = b.block(cur).term;
            d.clear();
            if !self.emit_operand(b, t.a, &mut d) {
                self.sput(d);
                return false;
            }
            if n != 0 {
                o.push_str(mbe::if_s(and, " && ", " || "));
            }
            n += 1;
            self.push_case_test(o, false, self.is_bool(b, b.operand(t.a).ty), &d, self.case_val(b, &t, 0));
            if and {
                if n == 2 {
                    break;
                }
                cur = cf.succ(b, cur, 0);
            } else {
                let next = cf.succ(b, cur, 1);
                if next == end {
                    break;
                }
                cur = next;
            }
        }
        self.sput(d);
        o.push_str(") goto bb_");
        o.push_u64(target);
        o.push_str(";\n");
        return !and || cf.succ(b, cur, 1) == end;
    }

    // The live successor of a switch on a literal (succ follows only that edge); false otherwise.
    const fn const_switch_succ(self: &Self, b: &ir::CoreBody, cf: &cfl::CFlow, x: u32, out: &mut u32) bool {
        if ir::const_switch_edge(b, x) == ir::IR_NONE {
            return false;
        }
        *out = cf.succ(b, x, 0);
        return true;
    }

    // A switch terminator's jumps, with `next` the block laid out after `x`: a C `switch` whose cases
    // jump to their targets, each target's labels together (`case_labels`), so the C compiler builds
    // a jump table; a one-case or boolean switch as `if ((disc) == value) goto
    // bb_target;` lines. The otherwise edge is the switch's `default` (an enum discriminant needs one
    // for -Wswitch), else a `goto` after the tests; neither when it is `next`.
    fn emit_switch_gotos(self: &mut Self, o: &mut String, b: &ir::CoreBody, cf: &cfl::CFlow, x: u32, next: u32) bool {
        let t = b.block(x).term;
        let mut d = self.sget();
        if !self.emit_operand(b, t.a, &mut d) {
            self.sput(d);
            return false;
        }
        let isb = self.is_bool(b, b.operand(t.a).ty);
        let ot = cf.succ(b, x, t.sw_len);
        if t.sw_len >= 2 && !isb {
            o.push_str("  switch (");
            o.push_string(&d);
            o.push_str(") {\n");
            for k in 0..t.sw_len {
                if self.case_labels(o, false, b, cf, x, k) {
                    o.push_str(" goto bb_");
                    o.push_u64(cf.succ(b, x, k));
                    o.push_str(";\n");
                }
            }
            if ot != next {
                o.push_str("  default: goto bb_");
                o.push_u64(ot);
                o.push_str(";\n  }\n");
            } else {
                o.push_str("  default: break;\n  }\n");
            }
            self.sput(d);
            return true;
        }
        let mut k: u32 = 0;
        while k < t.sw_len {
            o.push_str("  if (");
            self.push_case_test(o, false, isb, &d, self.case_val(b, &t, k));
            let target = cf.succ(b, x, k);
            let mut j = k + 1;
            while j < t.sw_len && cf.succ(b, x, j) == target {
                o.push_str(" || ");
                self.push_case_test(o, false, isb, &d, self.case_val(b, &t, j));
                j += 1;
            }
            o.push_str(") goto bb_");
            o.push_u64(target);
            o.push_str(";\n");
            k = j;
        }
        if ot != next {
            o.push_str("  goto bb_");
            o.push_u64(ot);
            o.push_str(";\n");
        }
        self.sput(d);
        return true;
    }

    // The case labels of target `cf.succ(b, x, k)` of switch `x` when case `k` is its first and the
    // target is not the otherwise one (`default` takes those): every case of the target, a range
    // value by value as ISO C has no case range, SWITCH_LINE_CASES labels to a line. False when case
    // `k` starts no labels.
    fn case_labels(self: &mut Self, o: &mut String, dry: bool, b: &ir::CoreBody, cf: &cfl::CFlow, x: u32, k: u32) bool {
        let t = b.block(x).term;
        let target = cf.succ(b, x, k);
        if target == cf.succ(b, x, t.sw_len) {
            return false;
        }
        for q in 0..k {
            if cf.succ(b, x, q) == target {
                return false;
            }
        }
        let mut n: u32 = 0;
        for j in k..t.sw_len {
            if cf.succ(b, x, j) != target {
                continue;
            }
            if n % SWITCH_LINE_CASES == 0 {
                self.w(o, dry, mbe::if_s(n == 0, "  case ", "\n  case "));
            } else {
                self.w(o, dry, " case ");
            }
            if !dry {
                o.push_i64(self.case_val(b, &t, j));
            }
            self.w(o, dry, ":");
            n += 1;
        }
        return true;
    }

    // The block-relative index of a `_0 = <operand>` statement that can forward straight to
    // `return <operand>`: the last real statement of a single-value return block, skipping trailing
    // storage/nop markers. IR_NONE when the block is not that exact shape.
    fn ret_fwd_idx(self: &mut Self, b: &ir::CoreBody, blk: &ir::BasicBlock) u32 {
        if blk.term.kind != ir::TM_RETURN || blk.term.args_len == ir::RET_CANCEL || b.returns != 1 || self.arr_ret {
            return ir::IR_NONE;
        }
        if self.erased(b, b.local(0).ty) {
            return ir::IR_NONE;
        }
        let mut i = blk.stmt_len;
        while i > 0 {
            let k = b.stmt(blk.stmt_start + i - 1).kind;
            if k == ir::ST_STORAGE_LIVE || k == ir::ST_STORAGE_DEAD {
                i -= 1;
                continue;
            }
            break;
        }
        if i == 0 {
            return ir::IR_NONE;
        }
        let idx = i - 1;
        let s = b.stmt(blk.stmt_start + idx);
        if s.kind != ir::ST_ASSIGN {
            return ir::IR_NONE;
        }
        let pl = b.place(s.place);
        if pl.base != 0 || pl.proj_len != 0 {
            return ir::IR_NONE;
        }
        let rv = b.rvalue(s.rvalue);
        if rv.kind == ir::RV_INTRINSIC || rv.kind == ir::RV_REPEAT || rv.kind == ir::RV_AGGREGATE && rv.c == ir::AGG_ARRAY || !self.fusable_init_rvalue(
            b,
            &rv,
        ) {
            return ir::IR_NONE;
        }
        if rv.kind == ir::RV_USE {
            let op = b.operand(rv.a);
            if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
                if b.place(op.data).base == 0 {
                    // The slot reads itself; leave the copy in place.
                    return ir::IR_NONE;
                }
            }
        }
        return idx;
    }

    // Mark in `sx_rw` the coalesce roots the blocks `cf` reaches write (an assignment, a call's
    // destination), view (a slice of an array) or drop (a drop of a maybe-initialized local reads its
    // flag first), when some block it does not reach holds statements (the arms of a switch on a
    // constant), or no block holds some statement (a skipped contract's, `ir::skip_site`): true then. A
    // body with inline assembly answers false: its outputs write operands.
    fn mark_reached_writes(self: &mut Self, b: &ir::CoreBody, cf: &cfl::CFlow) bool {
        let mut dead = false;
        let mut held: usize = 0;
        for bi in 0..b.blocks_len() {
            dead = dead || !cf.reach[bi] && b.block(bi as u32).stmt_len != 0;
            held += b.block(bi as u32).stmt_len as usize;
        }
        if !dead && held >= b.stmts_len() {
            return false;
        }
        self.sx_rw.clear();
        self.sx_rw.resize_default(b.locals_len());
        for bi in 0..b.blocks_len() {
            if !cf.reach[bi] {
                continue;
            }
            let blk = b.block(bi as u32);
            for si in 0..blk.stmt_len {
                let s = b.stmt(blk.stmt_start + si);
                if s.kind != ir::ST_ASSIGN {
                    continue;
                }
                let rv = b.rvalue(s.rvalue);
                if rv.kind == ir::RV_INTRINSIC && rv.c == ir::IN_ASM {
                    return false;
                }
                self.sx_rw.set(self.sx_coal[b.place(s.place).base as usize] as usize, true);
                if rv.kind == ir::RV_SLICE {
                    self.sx_rw.set(self.sx_coal[b.place(rv.a).base as usize] as usize, true);
                }
            }
            let t = blk.term;
            if t.kind == ir::TM_DROP {
                self.sx_rw.set(self.sx_coal[b.place(t.a).base as usize] as usize, true);
            }
            for d in 0..pick(t.kind == ir::TM_CALL, t.dests_len, 0) {
                let dp = b.dest_arg((t.dests_start + d) as usize);
                if dp != ir::IR_NONE {
                    self.sx_rw.set(self.sx_coal[b.place(dp).base as usize] as usize, true);
                }
            }
        }
        return true;
    }

    // Whether the single return slot `_0` is still referenced after return-slot forwarding. When
    // every return forwards its value directly, the slot's declaration is dead and must be dropped
    // (it would otherwise trip -Werror=unused-variable). Conservative: any read, any non-forwarded
    // write, or any `return _0` keeps it live.
    fn ret_slot_live(self: &mut Self, b: &ir::CoreBody, cf: &cfl::CFlow) bool {
        if b.returns != 1 || self.arr_ret || self.erased(b, b.local(0).ty) {
            return true;
        }
        for o in 0..b.operands_len() {
            let op = b.operand(o as u32);
            if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
                if b.place(op.data).base == 0 {
                    return true;
                }
            }
        }
        for bi in 0..b.blocks_len() {
            if !*cf.reach.at(bi) {
                // Unreachable blocks (the fall-off return sentinel) never emit.
                continue;
            }
            let blk = b.block(bi as u32);
            let skip = self.ret_fwd_idx(b, &blk);
            if blk.term.kind == ir::TM_RETURN && blk.term.args_len != ir::RET_CANCEL && skip == ir::IR_NONE {
                // A cancellation return spells a zero literal, never the slot.
                return true;
            }
            for si in 0..blk.stmt_len {
                if si == skip {
                    continue;
                }
                let s = b.stmt(blk.stmt_start + si);
                if s.kind == ir::ST_ASSIGN && b.place(s.place).base == 0 {
                    return true;
                }
            }
        }
        return false;
    }

    // Emit a block's statements and terminator effect, applying return-slot forwarding. Shared by the
    // structured driver and the goto layout so both spell the same body.
    fn emit_block_content(self: &mut Self, o: &mut String, b: &ir::CoreBody, bi: u32) bool {
        let blk = b.block(bi);
        let skip = self.ret_fwd_idx(b, &blk);
        for si in 0..blk.stmt_len {
            if si == skip {
                continue;
            }
            let s = b.stmt(blk.stmt_start + si);
            if !self.emit_stmt(o, b, &s) {
                return false;
            }
        }
        if skip != ir::IR_NONE {
            let k = ast::pick(b.returns == 1, self.c128_of(b, b.local(0).ty), 0);
            let rvid = b.stmt(blk.stmt_start + skip).rvalue;
            let mt = k == 0 && self.can_c_musttail(b, rvid);
            o.push_str(
                mbe::if_s(
                    mt,
                    "  SC_MUSTTAIL return ",
                    mbe::if_s(
                        k == 0,
                        "  return ",
                        mbe::if_s(k == 1, "  return SC_C128_IN_S(", "  return SC_C128_IN_U("),
                    ),
                ),
            );
            if !self.emit_rvalue(b, rvid, o) {
                return false;
            }
            o.push_str(mbe::if_s(k == 0, ";\n", ");\n"));
            return true;
        }
        return self.emit_term_effect(o, b, bi);
    }

    fn c_ty_eq(self: &mut Self, m1: ModuleId, t1: TypeId, m2: ModuleId, t2: TypeId) bool {
        if t1 == TYPE_NONE || t2 == TYPE_NONE {
            return false;
        }
        let mut s1 = self.sget();
        let mut s2 = self.sget();
        let ok = self.ty_c(m1, t1, "", &mut s1) && self.ty_c(m2, t2, "", &mut s2) && s1.as_str() == s2.as_str();
        self.sput(s1);
        self.sput(s2);
        return ok;
    }

    // Whether forwarded return rvalue `rvid` in a `@tail_call` body is a direct or indirect call whose
    // parameter and return types match `b` (Clang's `__attribute__((musttail))` contract).
    fn can_c_musttail(self: &mut Self, b: &ir::CoreBody, rvid: ir::RvalueId) bool {
        if !self.cur_tail_call || b.returns != 1 || self.arr_ret || self.cap_on || self.split_abi(b) || self.erased(
            b,
            b.local(0).ty,
        ) {
            return false;
        }
        let rv = b.rvalue(rvid);
        if rv.kind != ir::RV_USE {
            return false;
        }
        let op = b.operand(rv.a);
        if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE {
            return false;
        }
        let pl = b.place(op.data);
        if pl.proj_len != 0 || pl.base as usize >= self.sx_call_fwd.len() || !*self.sx_call_fwd.at(pl.base as usize) {
            return false;
        }
        if self.c128_of(b, b.local(pl.base).ty) != 0 {
            return false;
        }
        self.wx_build(b);
        let rb = pl.base as usize;
        if rb + 1 >= self.wx_coff.len() || self.wx_coff[rb + 1] != self.wx_coff[rb] + 1 {
            return false;
        }
        let cblk = self.wx_cblk[self.wx_coff[rb] as usize];
        let ct = b.block(cblk).term;
        if ct.kind != ir::TM_CALL || ct.is_variadic || ct.dests_len != 1 || ct.args_len != b.args || ct.iface != TYPE_NONE || ct.recv != TYPE_NONE || self.counted_call(
            b,
            &ct,
        ) {
            return false;
        }
        if !self.c_ty_eq(b.module, b.place(b.dest_arg(ct.dests_start as usize)).ty, b.module, b.local(0).ty) {
            return false;
        }
        for k in 0..b.args {
            let pty = b.local(b.returns + k).ty;
            if self.erased(b, pty) || !self.c_ty_eq(
                b.module,
                b.operand(b.oper_arg((ct.args_start + k) as usize)).ty,
                b.module,
                pty,
            ) {
                return false;
            }
        }
        if ct.callee.node != NODE_NONE {
            let ca = self.p().module_ast_const(ct.callee.module);
            let cn = ca.at_const(ct.callee.node);
            if cn.kind != NodeKind::NODE_FUNCTION {
                return false;
            }
            let fd = ca.ext(ct.callee.node).function;
            if fd.is_variadic() || fd.params.len != b.args || fd.returns.len != 1 {
                return false;
            }
            if fd.generics.len == 0 {
                if !self.c_ty_eq(
                    b.module,
                    b.local(0).ty,
                    ct.callee.module,
                    self.fn_ret_ty(ct.callee.module, ct.callee.node),
                ) {
                    return false;
                }
                for k in 0..b.args {
                    if !self.c_ty_eq(
                        b.module,
                        b.local(b.returns + k).ty,
                        ct.callee.module,
                        self.param_decl_ty(ct.callee, k),
                    ) {
                        return false;
                    }
                }
            } else if ct.callee.module != b.owner.module || ct.callee.node != b.owner.node {
                return false;
            }
            return true;
        }
        if ct.a == ir::IR_NONE {
            return false;
        }
        let mut cmV = b.module;
        let mut ctV = b.operand(ct.a).ty;
        let mut envV: usize = 0;
        if !self.mg.resolve_env(b.module, ctV, &mut cmV, &mut ctV, &mut envV) {
            cmV = b.module;
            ctV = b.operand(ct.a).ty;
            envV = self.mg.subs.len();
        }
        let cy = *self.p().module_ast_const(cmV).type_at(ctV);
        if !cy.fn_sig() {
            return false;
        }
        let ca = self.p().module_ast_const(cmV);
        if ca.sig_len(&cy, false) != b.args || ca.sig_len(&cy, true) != 1 {
            return false;
        }
        let mut ok = true;
        let mut s1 = self.sget();
        let mut s2 = self.sget();
        if !self.ty_c(b.module, b.local(0).ty, "", &mut s1) {
            ok = false;
        }
        if ok {
            let h0 = self.mg.hide_from(envV, cmV, ctV);
            ok = self.ty_c(cmV, ca.sig_at(&cy, true, 0), "", &mut s2) && s1.as_str() == s2.as_str();
            self.mg.unhide(h0);
        }
        for k in 0..b.args {
            if !ok {
                break;
            }
            s1.clear();
            s2.clear();
            if !self.ty_c(b.module, b.local(b.returns + k).ty, "", &mut s1) {
                ok = false;
                break;
            }
            let h0 = self.mg.hide_from(envV, cmV, ctV);
            ok = self.ty_c(cmV, ca.sig_at(&cy, false, k), "", &mut s2) && s1.as_str() == s2.as_str();
            self.mg.unhide(h0);
        }
        self.sput(s1);
        self.sput(s2);
        return ok;
    }

    // Reconstruct structured C over a reducible, simple-loop CFG: straight-line runs, `if`/`else`,
    // native `switch`, and `while` loops with `break`/`continue`. Any control the structure cannot
    // express directly (a header that is a multi-way switch, a cross exit) becomes a forward `goto`
    // whose label prints when its block is reached. The goto layout is the fallback for CFGs that
    // are not simple; both are behavior-equivalent.
    // Label-planning pass: walk the region tree with no output or statement side effects. Returns
    // true when the body structures with no goto (so the real pass is safe), leaving self.sx_lbl
    // marking any block that still needs a label. A false result sends the body to the goto layout,
    // which also takes a body the dry walk fails on, such as regions nesting past RENDER_NEST_MAX (a
    // long `else if` chain whose tests need statements nests one region per arm).
    fn plan_structured(self: &mut Self, o: &mut String, b: &ir::CoreBody, cf: &cfl::CFlow) bool {
        self.sx_emitted.clear();
        self.sx_lbl.clear();
        self.sx_emitted.resize_default(b.blocks_len());
        self.sx_lbl.resize_default(b.blocks_len());
        self.sx_goto = false;
        let err = self.err;
        if !self.emit_region(o, b, cf, cf.entry, cfl::NONE, cfl::NONE, cfl::NONE, true) {
            self.err = err;
            return false;
        }
        if self.sx_goto {
            return false;
        }
        for i in 0..b.blocks_len() {
            if *self.sx_lbl.at(i) && !*self.sx_emitted.at(i) {
                return false;
            }
        }
        return true;
    }

    // The structured pass proper; runs only after plan_structured returned true (no goto needed).
    fn emit_structured(self: &mut Self, o: &mut String, b: &ir::CoreBody, cf: &cfl::CFlow) bool {
        for i in 0..b.blocks_len() {
            self.sx_emitted.set(i, false);
        }
        return self.emit_region(o, b, cf, cf.entry, cfl::NONE, cfl::NONE, cfl::NONE, false);
    }

    const fn w(self: &mut Self, o: &mut String, dry: bool, s: str) {
        if !dry {
            o.push_str(s);
        }
    }

    const fn wu(self: &mut Self, o: &mut String, dry: bool, x: u64) {
        if !dry {
            o.push_u64(x);
        }
    }

    const fn ws(self: &mut Self, o: &mut String, dry: bool, s: &String) {
        if !dry {
            o.push_string(s);
        }
    }

    // A boolean-valued type: its switch discriminant carries only 0/1, so a one-case test reads as
    // the value itself (`cond`) or its negation (`!(cond)`) rather than `(cond) == 1`.
    fn is_bool(self: &Self, b: &ir::CoreBody, t: TypeId) bool {
        if t == TYPE_NONE {
            return false;
        }
        let y = self.rty_y(b, t);
        return y.kind == TypeKind::TYPE_BUILTIN && y.builtin() == BuiltinType::BT_BOOL;
    }

    // The condition text without one redundant enclosing paren pair. An inlined comparison already
    // wraps itself in `(...)`; the surrounding `if (...)`/`while (...)` would then spell `((x == y))`,
    // which -Wparentheses-equality rejects. Returns the inner text when `s` is exactly one balanced
    // `( .. )` group (and contains no string literal, whose bytes could unbalance the scan), else `s`.
    fn unwrap_parens(s: &String, out: &mut String) {
        let ss = s.as_str();
        let n = ss.len();
        let mut wrapped = n >= 2 && ss.byte_at(0) == 40 && ss.byte_at(n - 1) == 41;
        if wrapped {
            let mut depth = 0;
            for i in 0..n {
                let c = ss.byte_at(i);
                if c == 34 {
                    wrapped = false;
                    break;
                }
                if c == 40 {
                    depth += 1;
                } else if c == 41 {
                    depth -= 1;
                    if depth == 0 && i + 1 != n {
                        wrapped = false;
                        break;
                    }
                }
            }
        }
        if wrapped {
            out.push_str(ss.slice(1, n - 1));
        } else {
            out.push_string(s);
        }
    }

    // The value of case `k` of switch terminator `t`: the pool's 32 bits, sign-extended for a signed
    // discriminant (an enum with a negative tag, a negative integer pattern).
    fn case_val(self: &Self, b: &ir::CoreBody, t: &ir::Terminator, k: u32) i64 {
        let v = (b.switch_pair((t.sw_start + k) as usize) >> 32) as i64;
        let ty = b.operand(t.a).ty;
        if v < 2147483648 || ty == TYPE_NONE {
            return v;
        }
        let y = self.rty_y(b, ty);
        if y.kind == TypeKind::TYPE_BUILTIN && y.builtin() as u8 >= BuiltinType::BT_I8 as u8 && y.builtin() as u8 <= BuiltinType::BT_ISIZE as u8 {
            return v - 4294967296;
        }
        return v;
    }

    // Append one switch-case test on the already-spelled discriminant `d`: a boolean discriminant
    // reads as `d` (value 1) or `!d` (value 0); any other discriminant as `(d) == value`. `d` for a
    // true case drops one redundant paren layer so an inlined comparison does not double up.
    fn push_case_test(self: &mut Self, o: &mut String, dry: bool, is_bool: bool, d: &String, value: i64) {
        if is_bool && value == 1 {
            if !dry {
                CEmit::unwrap_parens(d, o);
            }
        } else if is_bool && value == 0 {
            self.w(o, dry, "!");
            self.ws(o, dry, d);
        } else {
            self.w(o, dry, "(");
            self.ws(o, dry, d);
            self.w(o, dry, ") == ");
            if !dry {
                o.push_i64(value);
            }
        }
    }

    // A labeled break may leave nested loops for the follow of an enclosing loop. This is a safe
    // forward goto; no other cross-region transfer is accepted by the structured plan.
    const fn outer_break_target(self: &Self, cf: &cfl::CFlow, current: u32, target: u32) bool {
        if current == cfl::NONE || target == cfl::NONE || *cf.rpo.at(target as usize) <= *cf.rpo.at(current as usize) {
            return false;
        }
        let mut h = *cf.loop_of.at(current as usize);
        if h == current {
            h = *cf.loop_parent.at(h as usize);
        }
        while h != cfl::NONE {
            if *cf.loop_follow.at(h as usize) == target {
                return true;
            }
            h = *cf.loop_parent.at(h as usize);
        }
        return false;
    }

    // Emit the region entered at `entry`, falling through when it reaches `stop`; `brk`/`cont` are
    // the enclosing loop's break/continue block targets (NONE outside a loop). Sets self.sx_fell to
    // whether control left by fall-through (vs a terminator or transfer). In `dry` mode it makes the
    // identical control decisions but writes no C and runs no statement side effects.
    fn emit_region(
        self: &mut Self,
        o: &mut String,
        b: &ir::CoreBody,
        cf: &cfl::CFlow,
        entry: u32,
        stop: u32,
        brk: u32,
        cont: u32,
        dry: bool,
    ) bool {
        if self.sx_nest == RENDER_NEST_MAX {
            return self.fail("nesting");
        }
        self.sx_nest += 1;
        let ok = self.emit_region_i(o, b, cf, entry, stop, brk, cont, dry);
        self.sx_nest -= 1;
        return ok;
    }

    fn emit_region_i(
        self: &mut Self,
        o: &mut String,
        b: &ir::CoreBody,
        cf: &cfl::CFlow,
        mut entry: u32,
        stop: u32,
        brk: u32,
        cont: u32,
        dry: bool,
    ) bool {
        let mut node = entry;
        loop {
            if node == stop {
                self.sx_fell = true;
                return true;
            }
            if node == cont {
                self.w(o, dry, "  continue;\n");
                self.sx_fell = false;
                return true;
            }
            if node == brk && brk != self.sx_sw_brk {
                self.w(o, dry, "  break;\n");
                self.sx_fell = false;
                return true;
            }
            if node == brk || self.outer_break_target(cf, cont, node) {
                self.w(o, dry, "  goto bb_");
                self.wu(o, dry, node);
                self.w(o, dry, ";\n");
                self.sx_lbl.set(node as usize, true);
                self.sx_fell = false;
                return true;
            }
            if *self.sx_emitted.at(node as usize) || !cf.dominates(entry, node) {
                self.sx_goto = true;
                self.w(o, dry, "  goto bb_");
                self.wu(o, dry, node);
                self.w(o, dry, ";\n");
                self.sx_lbl.set(node as usize, true);
                self.sx_fell = false;
                return true;
            }
            if *cf.is_header.at(node as usize) {
                if !self.emit_loop(o, b, cf, node, dry) {
                    return false;
                }
                let lf = *cf.loop_follow.at(node as usize);
                if lf == cfl::NONE {
                    self.sx_fell = false;
                    return true;
                }
                node = lf;
                continue;
            }
            self.sx_emitted.set(node as usize, true);
            if *self.sx_lbl.at(node as usize) {
                self.w(o, dry, "bb_");
                self.wu(o, dry, node);
                self.w(o, dry, ": ;\n");
            }
            let blk = b.block(node);
            if !dry {
                if !self.emit_block_content(o, b, node) {
                    return false;
                }
            }
            if blk.term.kind == ir::TM_RETURN || blk.term.kind == ir::TM_UNREACHABLE {
                self.sx_fell = false;
                return true;
            }
            if blk.term.kind == ir::TM_SWITCH {
                let mut cs = cfl::NONE;
                if self.const_switch_succ(b, cf, node, &mut cs) {
                    node = cs;
                    continue;
                }
                let f = *cf.follow.at(node as usize);
                let mut tail = cfl::NONE;
                if !self.emit_branch(o, b, cf, node, f, stop, brk, cont, dry, &mut tail) {
                    return false;
                }
                if tail != cfl::NONE {
                    // The otherwise region is the rest of this region: continue it here as its own
                    // region (entered at `tail`) instead of one more nested level.
                    entry = tail;
                    node = tail;
                    continue;
                }
                if f == cfl::NONE {
                    return true;
                }
                node = f;
                continue;
            }
            node = cf.succ(b, node, 0);
        }
    }

    // A switch terminator as an `if`/`else` (or `else if` chain), or a native C `switch` when it has >= 2 cases on a
    // non-boolean discriminant (`emit_native_switch`; inside a loop an arm's loop break spells a forward `goto`, as a C
    // `break` would only leave the switch). Arms stop at the branch join `f`, or at the region stop when the arms do
    // not rejoin. When no arm falls through and the arms do not rejoin, the otherwise region follows the `if` unwrapped
    // as the rest of the caller's region: `tail` receives its entry and the caller continues there.
    fn emit_branch(
        self: &mut Self,
        o: &mut String,
        b: &ir::CoreBody,
        cf: &cfl::CFlow,
        x: u32,
        f: u32,
        rstop: u32,
        brk: u32,
        cont: u32,
        dry: bool,
        tail: &mut u32,
    ) bool {
        let mut d = self.sget();
        let ok = self.emit_branch_i(o, b, cf, x, f, rstop, brk, cont, dry, &mut d, tail);
        self.sput(d);
        return ok;
    }

    fn emit_branch_i(
        self: &mut Self,
        o: &mut String,
        b: &ir::CoreBody,
        cf: &cfl::CFlow,
        x: u32,
        f: u32,
        rstop: u32,
        brk: u32,
        cont: u32,
        dry: bool,
        d: &mut String,
        tail: &mut u32,
    ) bool {
        let arm_stop = pick(f != cfl::NONE, f, rstop);
        let t = b.block(x).term;
        if !dry && !self.emit_operand(b, t.a, d) {
            return false;
        }
        let isb = self.is_bool(b, b.operand(t.a).ty);
        if t.sw_len >= 2 && !isb {
            // An arm that leaves the enclosing loop jumps past the switch (`sx_sw_brk`).
            let brk0 = self.sx_sw_brk;
            self.sx_sw_brk = brk;
            let ok = self.emit_native_switch(o, b, cf, x, arm_stop, brk, cont, dry, d);
            self.sx_sw_brk = brk0;
            return ok;
        }
        let mut ot = cf.succ(b, x, t.sw_len);
        let mut fell = false;
        // Set when the otherwise region may follow the arms unwrapped once no arm falls through.
        let mut unwrap = false;
        if !dry && t.sw_len == 1 {
            let mark = o.len();
            o.push_str("  if (");
            self.push_case_test(o, false, isb, d, self.case_val(b, &t, 0));
            o.push_str(") {\n");
            let body_mark = o.len();
            if !self.emit_region(o, b, cf, cf.succ(b, x, 0), arm_stop, brk, cont, false) {
                return false;
            }
            fell = self.sx_fell;
            if fell && o.len() == body_mark && (ot == arm_stop || !self.else_if_link(b, cf, ot, arm_stop, brk, cont)) {
                o.truncate(mark);
                if ot == arm_stop {
                    self.sx_fell = true;
                    return true;
                }
                o.push_str("  if (");
                if !self.push_case_test_negated(o, b, &t, isb, d, self.case_val(b, &t, 0)) {
                    return false;
                }
                o.push_str(") {\n");
                if !self.emit_region(o, b, cf, ot, arm_stop, brk, cont, false) {
                    return false;
                }
                o.push_str("  }\n");
                self.sx_fell = true;
                return true;
            }
            o.push_str("  }");
            unwrap = true;
        } else {
            for k in 0..t.sw_len {
                if k == 0 {
                    self.w(o, dry, "  if (");
                } else {
                    self.w(o, dry, " else if (");
                }
                self.push_case_test(o, dry, isb, d, self.case_val(b, &t, k));
                self.w(o, dry, ") {\n");
                if !self.emit_region(o, b, cf, cf.succ(b, x, k), arm_stop, brk, cont, dry) {
                    return false;
                }
                if self.sx_fell {
                    fell = true;
                }
                self.w(o, dry, "  }");
            }
        }
        // Each link marks one more block emitted, so the chain ends within the body's block count.
        loop {
            if ot == arm_stop {
                self.w(o, dry, "\n");
                fell = true;
                break;
            }
            if !fell && t.sw_len == 1 && f == cfl::NONE {
                self.w(o, dry, "\n");
                *tail = ot;
                return true;
            }
            if !self.else_if_link(b, cf, ot, arm_stop, brk, cont) {
                if unwrap && !fell {
                    self.w(o, dry, "\n");
                    return self.emit_region(o, b, cf, ot, arm_stop, brk, cont, dry);
                }
                let else_mark = o.len();
                self.w(o, dry, " else {\n");
                let else_body = o.len();
                if !self.emit_region(o, b, cf, ot, arm_stop, brk, cont, dry) {
                    return false;
                }
                if self.sx_fell {
                    fell = true;
                }
                if !dry && self.sx_fell && o.len() == else_body {
                    o.truncate(else_mark);
                    o.push_str("\n");
                } else {
                    self.w(o, dry, "  }\n");
                }
                break;
            }
            // The link as a flat `else if`: the decisions its own region would make (block emitted,
            // test, true arm, the join counted as a fall-through) without one more level.
            self.sx_emitted.set(ot as usize, true);
            let lt = b.block(ot).term;
            d.clear();
            if !dry && !self.emit_operand(b, lt.a, d) {
                return false;
            }
            self.w(o, dry, " else if (");
            let lb = self.is_bool(b, b.operand(lt.a).ty);
            self.push_case_test(o, dry, lb, d, self.case_val(b, &lt, 0));
            self.w(o, dry, ") {\n");
            if !self.emit_region(o, b, cf, cf.succ(b, ot, 0), arm_stop, brk, cont, dry) {
                return false;
            }
            if self.sx_fell || *cf.follow.at(ot as usize) != cfl::NONE {
                fell = true;
            }
            self.w(o, dry, "  }");
            ot = cf.succ(b, ot, 1);
        }
        self.sx_fell = fell;
        return true;
    }

    // Switch terminator `x` (discriminant spelled in `d`) as a native C `switch`: each target's case
    // labels (`case_labels`) before its region, emitted once. Arms stop at `arm_stop`; one that falls
    // through ends in `break;`, and sx_fell tells whether any did.
    fn emit_native_switch(
        self: &mut Self,
        o: &mut String,
        b: &ir::CoreBody,
        cf: &cfl::CFlow,
        x: u32,
        arm_stop: u32,
        brk: u32,
        cont: u32,
        dry: bool,
        d: &String,
    ) bool {
        let t = b.block(x).term;
        let ot = cf.succ(b, x, t.sw_len);
        self.w(o, dry, "  switch (");
        self.ws(o, dry, d);
        self.w(o, dry, ") {\n");
        let mut fell = false;
        for k in 0..t.sw_len {
            if !self.case_labels(o, dry, b, cf, x, k) {
                continue;
            }
            self.w(o, dry, " {\n");
            if !self.emit_region(o, b, cf, cf.succ(b, x, k), arm_stop, brk, cont, dry) {
                return false;
            }
            if self.sx_fell {
                self.w(o, dry, "  break;\n");
                fell = true;
            }
            self.w(o, dry, "  }\n");
        }
        self.w(o, dry, "  default: {\n");
        if !self.emit_region(o, b, cf, ot, arm_stop, brk, cont, dry) {
            return false;
        }
        if self.sx_fell {
            self.w(o, dry, "  break;\n");
            fell = true;
        }
        self.w(o, dry, "  }\n  }\n");
        self.sx_fell = fell;
        return true;
    }

    // Whether the otherwise region entered at `ot` continues the chain as one more `else if`: a
    // two-way test reached only from the branch before it, with every statement elided (nothing
    // spells before the test), rejoining at the chain's stop or not at all. The inputs are the ones
    // the planning pass sees too, so both passes decide alike, and a long `else if` chain renders
    // flat instead of one nested region per arm.
    fn else_if_link(self: &mut Self, b: &ir::CoreBody, cf: &cfl::CFlow, ot: u32, stop: u32, brk: u32, cont: u32) bool {
        let t = b.block(ot).term;
        if t.kind != ir::TM_SWITCH || t.sw_len != 1 || *cf.preds.at(ot as usize) != 1 || ot == brk || ot == cont {
            return false;
        }
        let f = *cf.follow.at(ot as usize);
        let mut cs = cfl::NONE;
        return (f == cfl::NONE || f == stop) && !self.outer_break_target(cf, cont, ot) && !self.const_switch_succ(
            b,
            cf,
            ot,
            &mut cs,
        ) && self.block_output_empty(b, ot);
    }

    fn push_case_test_negated(
        self: &mut Self,
        o: &mut String,
        b: &ir::CoreBody,
        t: &ir::Terminator,
        is_bool: bool,
        d: &String,
        value: i64,
    ) bool {
        if is_bool && value == 1 {
            if !self.emit_cond_negated(b, t.a, o) {
                return false;
            }
        } else if is_bool && value == 0 {
            CEmit::unwrap_parens(d, o);
        } else {
            o.push_str("(");
            o.push_string(d);
            o.push_str(") != ");
            o.push_i64(value);
        }
        return true;
    }

    // Find a unique `i = i +/- 1` back-edge update for a Boolean comparison header.
    fn counted_loop_step(
        self: &mut Self,
        b: &ir::CoreBody,
        cf: &cfl::CFlow,
        h: u32,
        index_out: &mut u32,
        place: &mut u32,
        rvalue: &mut u32,
        step: &mut String,
    ) bool {
        let t = b.block(h).term;
        let cop = b.operand(t.a);
        if cop.kind != ir::OP_COPY && cop.kind != ir::OP_MOVE {
            return false;
        }
        let cp = b.place(cop.data);
        if cp.proj_len != 0 || *self.sx_inline.at(cp.base as usize) == ir::IR_NONE {
            return false;
        }
        let crv = b.rvalue(*self.sx_inline.at(cp.base as usize));
        if crv.kind != ir::RV_BINARY {
            return false;
        }
        let ct = crv.c as tt::TokenType;
        if ct != tt::TokenType::LessThan && ct != tt::TokenType::LessThanEqual && ct != tt::TokenType::GreaterThan && ct != tt::TokenType::GreaterThanEqual {
            return false;
        }
        let lo = b.operand(crv.a);
        if lo.kind != ir::OP_COPY && lo.kind != ir::OP_MOVE {
            return false;
        }
        let lp = b.place(lo.data);
        if lp.proj_len != 0 {
            return false;
        }
        let index = lp.base;
        // A static's place spells its item symbol, which `lspell` cannot: its step stays in the body.
        if b.local(index).storage == ir::LS_STATIC_REF {
            return false;
        }
        let mut found = false;
        for pi in *cf.pred_start.at(h as usize)..*cf.pred_start.at((h + 1) as usize) {
            let bi = *cf.pred_list.at(pi as usize);
            if bi == h {
                continue;
            }
            let bb = b.block(bi);
            if bb.term.kind != ir::TM_GOTO {
                continue;
            }
            let mut si = bb.stmt_len;
            while si > 0 {
                si -= 1;
                let s = b.stmt(bb.stmt_start + si);
                if s.kind == ir::ST_STORAGE_LIVE || s.kind == ir::ST_STORAGE_DEAD {
                    continue;
                }
                if s.kind != ir::ST_ASSIGN {
                    break;
                }
                let dp = b.place(s.place);
                let rv = b.rvalue(s.rvalue);
                if dp.proj_len != 0 || dp.base != index || rv.kind != ir::RV_BINARY || !self.op_is_bare_local(
                    b,
                    rv.a,
                    index,
                ) {
                    break;
                }
                let ot = rv.c as tt::TokenType;
                if ot != tt::TokenType::Plus && ot != tt::TokenType::Minus {
                    break;
                }
                let ro = b.operand(rv.b);
                if ro.kind != ir::OP_CONST {
                    break;
                }
                let c = b.constant(ro.data);
                if c.kind != ir::CK_INT || c.val != 1 {
                    break;
                }
                // An integer step overflow traps: `++`/`--` only where the header test bounds it.
                let ib = self.int_builtin(b, b.local(index).ty);
                if (int_signed(ib) || bt_is_unsigned(ib)) && !self.step_bounded(b, cf, h, &crv, ot, bb.stmt_start + si) {
                    break;
                }
                if found {
                    return false;
                }
                found = true;
                *index_out = index;
                *place = s.place;
                *rvalue = s.rvalue;
                self.lspell(index, step);
                step.push_str(mbe::if_s(ot == tt::TokenType::Plus, "++", "--"));
                break;
            }
        }
        return found;
    }

    // Whether integer step `i = i +/- 1` (statement `step`) of loop `h`, whose header tests `crv`
    // (`i < e` or `i > e`, `i` the left operand), stays in range: `i < e` bounds `i + 1` by `e` and
    // `i > e` bounds `i - 1` by `e` when `e` has `i`'s type and nothing else in the loop writes `i`.
    fn step_bounded(
        self: &mut Self,
        b: &ir::CoreBody,
        cf: &cfl::CFlow,
        h: u32,
        crv: &ir::Rvalue,
        ot: tt::TokenType,
        step: u32,
    ) bool {
        let ct = crv.c as tt::TokenType;
        if !(ct == tt::TokenType::LessThan && ot == tt::TokenType::Plus || ct == tt::TokenType::GreaterThan && ot == tt::TokenType::Minus) {
            return false;
        }
        let index = b.place(b.operand(crv.a).data).base as usize;
        if self.int_builtin(b, b.operand(crv.b).ty) != self.int_builtin(b, b.local(index as u32).ty) {
            return false;
        }
        if self.sx_addr[index] {
            return false;
        }
        self.wx_build(b);
        for k in self.wx_woff[index]..self.wx_woff[index + 1] {
            let si = self.wx_wst[k as usize];
            if si != step && CEmit::in_loop(cf, self.wx_sblk[si as usize], h) {
                return false;
            }
        }
        for k in self.wx_coff[index]..self.wx_coff[index + 1] {
            if CEmit::in_loop(cf, self.wx_cblk[k as usize], h) {
                return false;
            }
        }
        return true;
    }

    // Whether block `x` (ir::IR_NONE: none) lies in loop `h` or a loop nested in it.
    const fn in_loop(cf: &cfl::CFlow, x: u32, h: u32) bool {
        if x == ir::IR_NONE {
            return false;
        }
        let mut l = *cf.loop_of.at(x as usize);
        for _ in 0..cf.n {
            if l == h {
                return true;
            }
            if l == cfl::NONE {
                return false;
            }
            l = *cf.loop_parent.at(l as usize);
        }
        return false;
    }

    const fn place_uses_coal(self: &Self, b: &ir::CoreBody, p: u32, root: u32) bool {
        let pl = b.place(p);
        if *self.sx_coal.at(pl.base as usize) == root {
            return true;
        }
        for i in 0..pl.proj_len {
            let pj = b.proj(pl.proj_start + i);
            if pj.kind == ir::PJ_INDEX_OP && self.op_uses_coal(b, pj.data, root) {
                return true;
            }
        }
        return false;
    }

    const fn op_uses_coal(self: &Self, b: &ir::CoreBody, opid: u32, root: u32) bool {
        if opid == ir::IR_NONE {
            return false;
        }
        let op = b.operand(opid);
        return op.kind != ir::OP_CONST && self.place_uses_coal(b, op.data, root);
    }

    const fn rvalue_uses_coal(self: &Self, b: &ir::CoreBody, rv: &ir::Rvalue, root: u32) bool {
        if ir::has_op_range(rv) {
            for i in 0..rv.b {
                if self.op_uses_coal(b, b.oper_arg((rv.a + i) as usize), root) {
                    return true;
                }
            }
            return false;
        }
        if rv.kind == ir::RV_INTRINSIC {
            return false;
        }
        if rv.kind == ir::RV_BINARY || rv.kind == ir::RV_REPEAT {
            return self.op_uses_coal(b, rv.a, root) || self.op_uses_coal(b, rv.b, root);
        }
        if rv.kind == ir::RV_USE || rv.kind == ir::RV_UNARY || rv.kind == ir::RV_CAST || rv.kind == ir::RV_DYN {
            return self.op_uses_coal(b, rv.a, root);
        }
        if rv.kind == ir::RV_SLICE {
            return self.place_uses_coal(b, rv.a, root) || self.op_uses_coal(b, rv.b, root) || self.op_uses_coal(
                b,
                rv.item.node,
                root,
            );
        }
        return self.place_uses_coal(b, rv.a, root);
    }

    // Whether `index` (or any local coalesced with it) is read or written outside loop `h`,
    // ignoring the single zero-initializer statement `init_si`.
    const fn local_used_outside_loop(self: &Self, b: &ir::CoreBody, cf: &cfl::CFlow, h: u32, index: u32, init_si: u32) bool {
        let root = *self.sx_coal.at(index as usize);
        for oi in 0..cf.order.len() {
            let bi = *cf.order.at(oi);
            if CEmit::in_loop(cf, bi, h) {
                continue;
            }
            let blk = b.block(bi);
            for k in 0..blk.stmt_len {
                let si = blk.stmt_start + k;
                if si == init_si {
                    continue;
                }
                let s = b.stmt(si);
                if s.kind == ir::ST_ASSIGN {
                    let rv = b.rvalue(s.rvalue);
                    if self.place_uses_coal(b, s.place, root) || self.rvalue_uses_coal(b, &rv, root) {
                        return true;
                    }
                }
            }
            let t = blk.term;
            if t.kind == ir::TM_SWITCH {
                if self.op_uses_coal(b, t.a, root) {
                    return true;
                }
            } else if t.kind == ir::TM_ASSERT {
                if self.op_uses_coal(b, t.a, root) {
                    return true;
                }
                for i in 0..t.args_len {
                    if self.op_uses_coal(b, b.oper_arg((t.args_start + i) as usize), root) {
                        return true;
                    }
                }
            } else if t.kind == ir::TM_CALL {
                if t.callee.node == NODE_NONE && self.op_uses_coal(b, t.a, root) {
                    return true;
                }
                for i in 0..t.args_len {
                    if self.op_uses_coal(b, b.oper_arg((t.args_start + i) as usize), root) {
                        return true;
                    }
                }
                for i in 0..t.dests_len {
                    if self.place_uses_coal(b, b.dest_arg((t.dests_start + i) as usize), root) {
                        return true;
                    }
                }
            } else if t.kind == ir::TM_DROP {
                if self.place_uses_coal(b, t.a, root) {
                    return true;
                }
                if t.args_len == 1 && *self.sx_coal.at(t.args_start as usize) == root {
                    return true;
                }
            } else if t.kind == ir::TM_RETURN && t.args_len != ir::RET_CANCEL {
                for r in 0..b.returns {
                    if *self.sx_coal.at(r as usize) == root {
                        return true;
                    }
                }
            }
        }
        return false;
    }

    // Move an immediately preceding fused zero-initializer into a counted `for` header.
    fn take_loop_init(
        self: &mut Self,
        o: &mut String,
        b: &ir::CoreBody,
        cf: &cfl::CFlow,
        h: u32,
        index: u32,
        init: &mut String,
    ) bool {
        let local = b.local(index);
        if local.dkind != ir::LK_FOR && local.dkind != ir::LK_NONE {
            return false;
        }
        if !*self.sx_fuse.at(index as usize) || !*self.sx_declared.at(index as usize) {
            return false;
        }
        let mut rid = ir::IR_NONE;
        let mut init_si = ir::IR_NONE;
        self.wx_build(b);
        for k in self.wx_woff[index as usize]..self.wx_woff[index as usize + 1] {
            let si = self.wx_wst[k as usize];
            let s = b.stmt(si);
            if b.place(s.place).proj_len != 0 {
                continue;
            }
            let rv = b.rvalue(s.rvalue);
            if rv.kind != ir::RV_USE {
                continue;
            }
            let op = b.operand(rv.a);
            if op.kind != ir::OP_CONST || b.constant(op.data).kind != ir::CK_INT || b.constant(op.data).val != 0 || rid != ir::IR_NONE {
                return false;
            }
            rid = s.rvalue;
            init_si = si;
        }
        if rid == ir::IR_NONE || self.local_used_outside_loop(b, cf, h, index, init_si) {
            return false;
        }
        let mut name = self.sget();
        self.lspell(index, &mut name);
        let okd = self.ty_c(b.module, local.ty, &name, init);
        self.sput(name);
        if !okd {
            return false;
        }
        init.push_str(" = ");
        if !self.emit_rvalue(b, rid, init) {
            return false;
        }
        // The declaration line already spelled is `  <init>;\n`, the tail of the body so far.
        let n = init.len() + 4;
        if o.len() < n {
            return false;
        }
        let start = o.len() - n;
        let tail = o.as_str().slice(start, o.len());
        if tail.slice(0, 2) != "  " || tail.slice(2, n - 2) != init.as_str() || tail.slice(n - 2, n) != ";\n" {
            return false;
        }
        o.truncate(start);
        return true;
    }

    fn do_loop_latch(self: &mut Self, b: &ir::CoreBody, cf: &cfl::CFlow, h: u32, out: &mut u32) bool {
        if b.block(h).term.kind != ir::TM_GOTO {
            return false;
        }
        let lf = *cf.loop_follow.at(h as usize);
        let mut found = cfl::NONE;
        for p in 0..cf.n {
            if !*cf.reach.at(p as usize) || *cf.loop_of.at(p as usize) != h {
                continue;
            }
            let t = b.block(p).term;
            if t.kind != ir::TM_SWITCH || t.sw_len != 1 || !self.block_output_empty(b, p) {
                continue;
            }
            let raw_case = (b.switch_pair(t.sw_start as usize) & 0xFFFFFFFFu64) as u32;
            let case_t = *cf.thread.at(raw_case as usize);
            let other = *cf.thread.at(t.t0 as usize);
            if !(case_t == h && other == lf || case_t == lf && other == h) {
                continue;
            }
            if found != cfl::NONE {
                return false;
            }
            found = p;
        }
        *out = found;
        return found != cfl::NONE;
    }

    // A loop header as `while (cond) { body }` when it only tests a condition, otherwise
    // `while (1) { <header>; if (cond) { body } else break; }`: the body's stop is the header, so a
    // natural back-edge falls through to the closing brace (re-iterates) and only a real
    // `break`/`continue` spells one. An unconditional header is an infinite `while (1)`.
    fn emit_loop(self: &mut Self, o: &mut String, b: &ir::CoreBody, cf: &cfl::CFlow, h: u32, dry: bool) bool {
        self.sx_emitted.set(h as usize, true);
        if *self.sx_lbl.at(h as usize) {
            self.w(o, dry, "bb_");
            self.wu(o, dry, h);
            self.w(o, dry, ": ;\n");
        }
        let lf = *cf.loop_follow.at(h as usize);
        let blk = b.block(h);
        let t = blk.term;
        let mut latch = cfl::NONE;
        if self.do_loop_latch(b, cf, h, &mut latch) {
            self.sx_emitted.set(latch as usize, true);
            self.w(o, dry, "  do {\n");
            if !dry && !self.emit_block_content(o, b, h) {
                return false;
            }
            if !self.emit_region(o, b, cf, cf.succ(b, h, 0), latch, lf, latch, dry) {
                return false;
            }
            let lt = b.block(latch).term;
            let mut d = self.sget();
            if !dry && !self.emit_operand(b, lt.a, &mut d) {
                self.sput(d);
                return false;
            }
            self.w(o, dry, "  } while (");
            let raw_case = (b.switch_pair(lt.sw_start as usize) & 0xFFFFFFFFu64) as u32;
            let case_t = *cf.thread.at(raw_case as usize);
            let isb = self.is_bool(b, b.operand(lt.a).ty);
            let mut ok = true;
            if case_t == h {
                self.push_case_test(o, dry, isb, &d, self.case_val(b, &lt, 0));
            } else if !dry {
                ok = self.push_case_test_negated(o, b, &lt, isb, &d, self.case_val(b, &lt, 0));
            }
            self.sput(d);
            if !ok {
                return false;
            }
            self.w(o, dry, ");\n");
            return true;
        }
        // A single-test header whose false edge leaves the loop and whose body carries no code before
        // the test reads as a direct `while (cond)`. The condition arm (succ 0) is the body; the
        // otherwise arm is the loop exit.
        if t.kind == ir::TM_SWITCH && t.sw_len == 1 && self.block_output_empty(b, h) {
            let body = cf.succ(b, h, 0);
            let exit_tgt = cf.succ(b, h, 1);
            if exit_tgt == lf && body != lf {
                let mut d = self.sget();
                if !dry && !self.emit_operand(b, t.a, &mut d) {
                    self.sput(d);
                    return false;
                }
                let isb = self.is_bool(b, b.operand(t.a).ty);
                let mut loop_index = ir::IR_NONE;
                let mut skip_place = ir::IR_NONE;
                let mut skip_rvalue = ir::IR_NONE;
                let mut step = self.sget();
                let counted = self.counted_loop_step(
                    b,
                    cf,
                    h,
                    &mut loop_index,
                    &mut skip_place,
                    &mut skip_rvalue,
                    &mut step,
                );
                let mut init = self.sget();
                let took_init = counted && !dry && self.take_loop_init(o, b, cf, h, loop_index, &mut init);
                if counted {
                    self.w(o, dry, "  for (");
                    if took_init {
                        self.ws(o, dry, &init);
                    }
                    self.w(o, dry, "; ");
                } else {
                    self.w(o, dry, "  while (");
                }
                self.push_case_test(o, dry, isb, &d, self.case_val(b, &t, 0));
                if counted {
                    self.w(o, dry, "; ");
                    self.ws(o, dry, &step);
                }
                self.w(o, dry, ") {\n");
                self.sput(d);
                self.sput(step);
                self.sput(init);
                let old_place = self.sx_skip_place;
                let old_rvalue = self.sx_skip_rvalue;
                if counted {
                    self.sx_skip_place = skip_place;
                    self.sx_skip_rvalue = skip_rvalue;
                }
                let body_ok = self.emit_region(o, b, cf, body, h, lf, h, dry);
                self.sx_skip_place = old_place;
                self.sx_skip_rvalue = old_rvalue;
                if !body_ok {
                    return false;
                }
                self.w(o, dry, "  }\n");
                return true;
            }
        }
        self.w(o, dry, "  while (1) {\n");
        // A loop header never ends in a return, so the block content has no return to forward.
        if !dry && !self.emit_block_content(o, b, h) {
            return false;
        }
        if t.kind == ir::TM_SWITCH && t.sw_len == 1 {
            let mut d = self.sget();
            if !dry && !self.emit_operand(b, t.a, &mut d) {
                self.sput(d);
                return false;
            }
            let isb = self.is_bool(b, b.operand(t.a).ty);
            self.w(o, dry, "  if (");
            self.push_case_test(o, dry, isb, &d, self.case_val(b, &t, 0));
            self.sput(d);
            self.w(o, dry, ") {\n");
            if !self.emit_region(o, b, cf, cf.succ(b, h, 0), h, lf, h, dry) {
                return false;
            }
            self.w(o, dry, "  }");
            let exit_tgt = cf.succ(b, h, 1);
            if exit_tgt == lf {
                self.w(o, dry, " else {\n  break;\n  }\n");
            } else {
                self.w(o, dry, " else {\n");
                if !self.emit_region(o, b, cf, exit_tgt, h, lf, h, dry) {
                    return false;
                }
                self.w(o, dry, "  }\n");
            }
        } else if t.kind == ir::TM_SWITCH {
            let mut tail = cfl::NONE;
            if !self.emit_branch(o, b, cf, h, cfl::NONE, h, lf, h, dry, &mut tail) {
                return false;
            }
            if tail != cfl::NONE && !self.emit_region(o, b, cf, tail, h, lf, h, dry) {
                return false;
            }
        } else if t.kind != ir::TM_RETURN && t.kind != ir::TM_UNREACHABLE {
            if !self.emit_region(o, b, cf, cf.succ(b, h, 0), h, lf, h, dry) {
                return false;
            }
        }
        self.w(o, dry, "  }\n");
        return true;
    }

    /// Emit a closure body: `<ret> <sym>(<sym>_env *const __env, <params...>)` with
    /// captures read through the env; `env_out` receives the env struct typedef (empty when the
    /// closure captures nothing; it is then a plain function taking only its params).
    pub(package) fn emit_closure(
        self: &mut Self,
        b: &ir::CoreBody,
        cm: ModuleId,
        cnode: NodeId,
        sym: str,
        env_out: &mut String,
    ) bool {
        self.fn_attrs.truncate(0);
        // A closure runs with the build's features, whatever its function's.
        self.fs = self.p().features;
        self.err = "";
        if !self.spells(b.module) {
            // No C: the LIR alone.
            if self.lir_on(b.module) {
                self.lir_body(b, sym, cm, cnode, false);
            }
            self.pr.count(prb::C_BODIES, 1);
            return true;
        }
        self.arr_ret = false;
        self.cur_tail_call = b.owner.node != NODE_NONE && self.p().module_ast_const(b.owner.module).attr_of(
            b.owner.node,
            AttrKind::ATTR_TAIL_CALL,
        ) != null;
        let mark = self.out.len();
        let pm = self.pr.start();
        let d0 = self.pr.ns[prb::P_DECL];
        let a0 = self.pr.an[prb::P_DECL];
        let b0 = self.pr.ab[prb::P_DECL];
        let ok = self.emit_closure_inner(b, cm, cnode, sym, env_out);
        self.pr.stop_less(prb::P_RENDER, pm, prb::P_DECL, d0, a0, b0);
        if ok && self.lir_on(b.module) {
            self.lir_body(b, sym, cm, cnode, false);
        }
        if ok && self.ct_only(b) {
            self.lir_body(b, sym, cm, cnode, false);
            self.declare_only(mark);
        }
        self.cap_base = 0;
        self.cap_on = false;
        self.cap_mut = 0;
        self.cap_pool.clear();
        self.cap_off.clear();
        self.cap_len.clear();
        return self.close_body(b, mark, ok);
    }

    // Whether closure body `b` (captures from `cap_base`, `ncaps` of them) writes its env: it assigns,
    // borrows mutably or receives a call result into a capture the env holds by value, or a part of
    // one reached through no dereference. A capture held by pointer (`cap_mut`) is written behind it.
    fn env_written(self: &mut Self, b: &ir::CoreBody, ncaps: u32) bool {
        for si in 0..b.stmts_len() {
            let st = b.stmt(si as u32);
            if st.kind != ir::ST_ASSIGN || st.place == ir::IR_NONE {
                continue;
            }
            if self.env_place(b, st.place, ncaps) {
                return true;
            }
            let rv = b.rvalue(st.rvalue);
            let mut wp = ir::IR_NONE;
            if (rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR) && rv.b == 1 || rv.kind == ir::RV_SLICE && self.is_view_mut(
                b,
                rv.target,
            ) {
                wp = rv.a;
            } else if rv.kind == ir::RV_USE && rv.b == 2 {
                let op = b.operand(rv.a);
                if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
                    wp = op.data;
                }
            }
            if wp != ir::IR_NONE && self.env_place(b, wp, ncaps) {
                return true;
            }
        }
        for bi in 0..b.blocks_len() {
            let tm = b.block(bi as u32).term;
            if tm.kind != ir::TM_CALL {
                continue;
            }
            for d in 0..tm.dests_len {
                let dp = b.dest_arg((tm.dests_start + d) as usize);
                if dp != ir::IR_NONE && self.env_place(b, dp, ncaps) {
                    return true;
                }
            }
            // A place argument of a `&mut` parameter is borrowed at the call (an autoref receiver).
            for j in 0..pick(tm.callee.node != NODE_NONE, tm.args_len, 0) {
                let op = b.operand(b.oper_arg((tm.args_start + j) as usize));
                if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE || !self.env_place(b, op.data, ncaps) {
                    continue;
                }
                let pty = self.param_decl_ty(tm.callee, j);
                if pty == TYPE_NONE {
                    continue;
                }
                let py = *self.p().module_ast_const(tm.callee.module).type_at(pty);
                if py.kind == TypeKind::TYPE_REFERENCE && py.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 {
                    return true;
                }
            }
        }
        return false;
    }

    // Whether place `pl` of closure body `b` is storage of its env: a capture held by value with
    // storage, or a part of one reached through no dereference.
    fn env_place(self: &mut Self, b: &ir::CoreBody, pl: ir::PlaceId, ncaps: u32) bool {
        let p = b.place(pl);
        if p.base < self.cap_base || p.base >= self.cap_base + ncaps || (self.cap_mut >> (p.base - self.cap_base) as u64 & 1u64) != 0 {
            return false;
        }
        for i in 0..p.proj_len {
            if b.proj(p.proj_start + i).kind == ir::PJ_DEREF {
                return false;
            }
        }
        return !self.erased(b, b.local(p.base).ty);
    }

    fn emit_closure_inner(
        self: &mut Self,
        b: &ir::CoreBody,
        cm: ModuleId,
        cnode: NodeId,
        sym: str,
        env_out: &mut String,
    ) bool {
        let ca = self.p().module_ast_const(cm);
        let cf = *ca.closure_fact_ref(cnode).unwrap();
        let caps = ca.caps_slice(&cf);
        let np = cf.nparams;
        let ncaps = cf.ncaps;
        if b.args != np + ncaps {
            return self.fail("closure-args");
        }
        self.cap_base = b.returns + np;
        self.cap_on = ncaps != 0;
        self.cap_mut = cf.mut_caps | cf.ref_caps;
        let dm = self.pr.start();
        self.setup_locals(b);
        self.pr.stop(prb::P_DECL, dm);
        for k in 0..ncaps {
            let csp = caps[k as usize].name;
            if csp.end <= csp.start {
                return self.fail("closure-cap-name");
            }
            let off = self.cap_pool.len();
            self.mg.ident(cm, csp, &mut self.cap_pool);
            self.cap_off.push(off as u32);
            self.cap_len.push((self.cap_pool.len() - off) as u32);
        }
        let mut env_pre = false; // the declaration pass defined this env (aggregate-embedded)
        let mut eh0: u64 = 0; // the env hash, hoisted for the shard capture below
        if ncaps != 0 {
            let mut enm = String::from_str(sym);
            enm.push_str("_env");
            let eh = fnv(&enm);
            env_pre = self.env_skipped(&eh);
            if !env_pre {
                // A closure can emit more than once (seed + drained instances): one env only.
                self.env_skip.insert(eh, 1);
                self.env_hashes.push(eh);
            }
            eh0 = eh;
        }
        if ncaps != 0 && !env_pre {
            // named struct + a fwd typedef in the header's FORWARD section: aggregates and protos
            // may name the env before its body appears.
            self.env_fwd.push_str("typedef struct ");
            self.env_fwd.push_str(sym);
            self.env_fwd.push_str("_env ");
            self.env_fwd.push_str(sym);
            self.env_fwd.push_str("_env;\n");
            env_out.push_str("struct ");
            env_out.push_str(sym);
            env_out.push_str("_env { ");
            let mut cmat9: usize = 0;
            for k in 0..ncaps {
                let l = (self.cap_base + k) as usize;
                if self.erased(b, b.local(l as u32).ty) {
                    // Zero-sized captures take no env storage (reads are erased).
                    continue;
                }
                cmat9 += 1;
                let cs = (*self.cap_off.at(k as usize)) as usize;
                let cname = self.cap_pool.as_str().slice(cs, cs + (*self.cap_len.at(k as usize)) as usize);
                if !self.mg.env_field(b.module, b.local(l as u32).ty, cname, &cf, k, env_out) {
                    return self.fail("closure-cap-ty");
                }
                env_out.push_str("; ");
            }
            if cmat9 == 0 {
                // C forbids an empty struct (see tu.spc).
                env_out.push_str("unsigned char _sc_zenv; ");
            }
            env_out.push_str("};\n");
            if self.sh_on {
                self.sh_env_k.push(eh0);
                self.sh_env_e.push(self.env_fwd.len() as u32);
            }
        }
        let mut rty = TYPE_NONE;
        if b.returns == 1 {
            rty = b.local(0).ty;
        }
        if rty != TYPE_NONE && self.erased(b, rty) {
            rty = TYPE_NONE;
        }
        let hmark = self.out.len();
        let mut out = replace(&mut self.out, String::new());
        self.arr_ret = rty != TYPE_NONE && self.arr_n(b, rty) > 0;
        let ok0 = if b.returns > 1 || self.arr_ret {
            // Several results, or a fixed array, return in their carrier (`Mangler::ret_pack`).
            let mut tys = Vector::<TypeId>::new();
            for r in 0..b.returns {
                tys.push(b.local(r).ty);
            }
            self.mret.truncate(0);
            let okp = self.mg.ret_pack(b.module, &tys, &mut self.mret);
            out.push_string(&self.mret);
            okp
        } else {
            self.ret_c(b.module, rty, "", &mut out)
        };
        self.out = out;
        let hdecl = self.out.len() + 1;
        if ok0 {
            // extern: dyn-fn thunks in the instance TU call hoisted closures by name, and each
            // closure emits exactly once (its symbol carries module + node + instance suffix).
            self.out.push_str(" ");
            self.out.push_str(sym);
            self.out.push_str("(");
            if ncaps != 0 {
                // The body reads its captures through the env: it needs the definition.
                self.mg.need_name(eh0, true);
                // A closure that writes no capture its env holds by value takes the env as a pointer
                // to const, so a call through a shared reference to the closure passes it as it is.
                // A closure that writes its env is never called through one (the checker rejects it).
                if !self.env_written(b, ncaps) {
                    self.out.push_str("const ");
                }
                self.out.push_str(sym);
                // A following param supplies its own comma.
                self.out.push_str("_env *const __env");
            }
        }

        if !ok0 {
            return false;
        }
        let mut np9: u32 = 0;
        let mut arrcp = Vector::<u32>::new();
        for i in 0..np {
            let l = (b.returns + i) as usize;
            if self.erased(b, b.local(l as u32).ty) {
                // Zero-sized by-value params take no C parameter.
                continue;
            }
            if np9 != 0 || ncaps != 0 {
                self.out.push_str(", ");
            }
            np9 += 1;
            let mut nm = self.sget();
            self.lspell(l as u32, &mut nm);
            if self.arr_n(b, b.local(l as u32).ty) > 0 || self.c128_of(b, b.local(l as u32).ty) != 0 {
                nm.clear();
                ap_name(l as u32, &mut nm);
                arrcp.push(l as u32);
            }
            let mut out = replace(&mut self.out, String::new());
            let ok = self.param_c(b.module, b.local(l as u32).ty, &nm, &mut out);
            self.out = out;
            self.sput(nm);
            if !ok {
                return false;
            }
        }
        if np9 == 0 && ncaps == 0 {
            self.out.push_str("void");
        }
        self.out.push_str(")");
        let mut out2 = replace(&mut self.out, String::new());
        let okd = self.fn_decl(b.module, pick(self.arr_ret, TYPE_NONE, rty), hmark, hdecl, &mut out2);
        self.out = out2;
        if !okd {
            return false;
        }
        self.out.push_str(" {\n");
        if !self.arr_param_copies(b, &arrcp) {
            return false;
        }
        return self.emit_body_core(b);
    }

    // When untyped local `l` receives a MULTI-return call, its C type into `sym`: the callee's
    // `<sym>_ret`, or the result pack of a function value's type (field names `_N` match tuple
    // reads).
    fn untyped_ret_struct(self: &mut Self, b: &ir::CoreBody, l: u32, sym: &mut String) bool {
        return !self.pack_void(b, l) && self.untyped_ret_struct_d(b, l, sym, 0);
    }

    // Whether untyped local `l` holds the results of a multi-value call with no C value: every read
    // of them is a zero-sized result. A callee whose results are all zero-sized at its instance
    // returns C `void` (`stored_returns`), so the call is a statement and the results, with every
    // untyped local a whole copy joins to them, have no storage.
    fn pack_void(self: &mut Self, b: &ir::CoreBody, l: u32) bool {
        if b.local(l).ty != TYPE_NONE {
            return false;
        }
        self.pv_build(b);
        return self.pv_void[l as usize];
    }

    fn pv_build(self: &mut Self, b: &ir::CoreBody) {
        if self.pv_on {
            return;
        }
        self.pv_on = true;
        let n = b.locals_len();
        self.pv_void.clear();
        self.pv_void.resize_default(n);
        // The packs: untyped locals joined by whole copies, each group named by its root.
        let mut root = self.uget();
        for l in 0..n {
            root.push(l as u32);
        }
        for si in 0..b.stmts_len() {
            let st = b.stmt(si as u32);
            if st.kind != ir::ST_ASSIGN || st.place == ir::IR_NONE || b.place(st.place).proj_len != 0 {
                continue;
            }
            let rv = b.rvalue(st.rvalue);
            if rv.kind != ir::RV_USE {
                continue;
            }
            let op = b.operand(rv.a);
            if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE || b.place(op.data).proj_len != 0 {
                continue;
            }
            let d = pv_find(&root, b.place(st.place).base);
            let c = pv_find(&root, b.place(op.data).base);
            if b.local(d).ty == TYPE_NONE && b.local(c).ty == TYPE_NONE && d != c {
                root.set(d as usize, c);
            }
        }
        // A pack a multi-value call writes is void unless a result it gives or a read of it is stored.
        let mut cand = self.bget();
        let mut stored = self.bget();
        cand.resize_default(n);
        stored.resize_default(n);
        let mut any = false;
        for bi in 0..b.blocks_len() {
            let tm = b.block(bi as u32).term;
            if tm.kind != ir::TM_CALL || tm.dests_len != 1 {
                continue;
            }
            let dp = b.place(b.dest_arg(tm.dests_start as usize));
            if dp.proj_len != 0 || b.local(dp.base).ty != TYPE_NONE {
                continue;
            }
            let r = pv_find(&root, dp.base) as usize;
            cand.set(r, true);
            any = true;
            if tm.callee.node == NODE_NONE {
                continue;
            }
            // A concrete result with storage decides without the scan of the reads.
            let ca = self.p().module_ast_const(tm.callee.module);
            let fd = ca.at_const(tm.callee.node);
            if fd.kind != NodeKind::NODE_FUNCTION || ca.ext(tm.callee.node).function.returns.len < 2 {
                stored.set(r, true);
                continue;
            }
            let rs = ca.ext(tm.callee.node).function.returns;
            for i in 0..rs.len {
                let rt = ca.type_of(ca.slot_type_node(ca.list(rs)[i as usize]));
                if ca.type_concrete(rt) && !self.mg.is_zst(tm.callee.module, rt) {
                    stored.set(r, true);
                }
            }
        }
        if any {
            for p in 0..b.places_len() {
                let pl = b.place(p as u32);
                if pl.proj_len == 0 || b.local(pl.base).ty != TYPE_NONE {
                    continue;
                }
                let r = pv_find(&root, pl.base) as usize;
                if cand[r] && !stored[r] && !self.erased(b, b.proj(pl.proj_start).ty) {
                    stored.set(r, true);
                }
            }
            for l in 0..n {
                let r = pv_find(&root, l as u32) as usize;
                self.pv_void.set(l, cand[r] && !stored[r]);
            }
        }
        self.bput(stored);
        self.bput(cand);
        self.uput(root);
    }

    fn untyped_ret_struct_d(self: &mut Self, b: &ir::CoreBody, l: u32, sym: &mut String, depth: u32) bool {
        if depth > 4 {
            return false;
        }
        // An untyped COPY of an untyped local chases the source's writer.
        self.wx_build(b);
        for k in self.wx_woff[l as usize]..self.wx_woff[l as usize + 1] {
            let st = b.stmt(self.wx_wst[k as usize]);
            if b.place(st.place).proj_len != 0 {
                continue;
            }
            let rv = b.rvalue(st.rvalue);
            if rv.kind == ir::RV_USE {
                let op = b.operand(rv.a);
                if op.ty == TYPE_NONE && (op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE) {
                    let spl = b.place(op.data);
                    if spl.proj_len == 0 && spl.base != l && b.local(spl.base).ty == TYPE_NONE {
                        if self.untyped_ret_struct_d(b, spl.base, sym, depth + 1) {
                            return true;
                        }
                    }
                }
            }
        }
        for k in self.wx_coff[l as usize]..self.wx_coff[l as usize + 1] {
            let tm = b.block(self.wx_cblk[k as usize]).term;
            let dp = b.place(b.dest_arg(tm.dests_start as usize));
            if dp.proj_len != 0 {
                continue;
            }
            if tm.callee.node == NODE_NONE {
                if tm.a != ir::IR_NONE && self.mg.fn_ret_pack(b.module, b.operand(tm.a).ty, sym) {
                    return true;
                }
                continue;
            }
            let ca = self.p().module_ast_const(tm.callee.module);
            let fd = ca.at_const(tm.callee.node);
            if fd.kind != NodeKind::NODE_FUNCTION || ca.ext(tm.callee.node).function.returns.len < 2 {
                continue;
            }
            // Through a vtable the results arrive in the slot's carrier: the interface's result list
            // under the dyn type's arguments (`dyn_ret`).
            let mut dm0 = b.module;
            let mut dt0 = TYPE_NONE;
            let mut st0: u32 = 0;
            if self.dyn_recv_of(b, &tm, &mut dm0, &mut dt0, &mut st0) != ir::IR_NONE {
                let mut it = TyInstance { decl: NODE_NONE };
                if !self.dyn_iface_inst(dm0, dt0, tm.callee, &mut it) {
                    return false;
                }
                let ifn = self.p().module_ast_const(it.module).ext(it.decl).interface_def;
                let nb = self.mg.push_generics(it.module, ifn.generics, dm0, &it);
                let mut tys = Vector::<TypeId>::new();
                let mut rtys = Vector::<TypeId>::new();
                let ok = self.slot_types(
                    tm.callee.module,
                    ca.ext(tm.callee.node).function.params,
                    ca.ext(tm.callee.node).function.returns,
                    1,
                    &mut tys,
                    &mut rtys,
                ) && self.mg.ret_pack(tm.callee.module, &rtys, sym);
                self.mg.pop_subs(nb);
                return ok;
            }
            if !self.term_callee_sym(b, &tm, false, sym) {
                return false;
            }
            sym.push_str("_ret");
            return true;
        }
        return false;
    }

    // The recorded type of whatever writes untyped local `l` (an rvalue's target, an operand's
    // type, or a call destination's declared return); TYPE_NONE when nothing carries one.
    fn untyped_local_ty(self: &Self, b: &ir::CoreBody, l: u32) TypeId {
        for si in 0..b.stmts_len() {
            let s = b.stmt(si as u32);
            if s.kind != ir::ST_ASSIGN || s.place == ir::IR_NONE {
                continue;
            }
            let pl = b.place(s.place);
            if pl.base != l || pl.proj_len != 0 {
                continue;
            }
            let rv = b.rvalue(s.rvalue);
            if rv.target != TYPE_NONE {
                return rv.target;
            }
            if rv.kind == ir::RV_USE {
                let op = b.operand(rv.a);
                if op.ty != TYPE_NONE {
                    return op.ty;
                }
                if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
                    let spl = b.place(op.data);
                    if spl.proj_len == 0 && spl.base != l {
                        let src_ty = b.local(spl.base).ty;
                        if src_ty != TYPE_NONE {
                            return src_ty;
                        }
                    }
                }
            }
        }
        for bi in 0..b.blocks_len() {
            let t = b.block(bi as u32).term;
            if t.kind != ir::TM_CALL || t.dests_len != 1 || t.callee.node == NODE_NONE || t.callee.module != b.module {
                // Foreign return types live in a foreign pool: unusable here.
                continue;
            }
            let dp = b.place(b.dest_arg(t.dests_start as usize));
            if dp.base != l || dp.proj_len != 0 {
                continue;
            }
            if self.p().module_ast_const(t.callee.module).at_const(t.callee.node).kind != NodeKind::NODE_FUNCTION {
                continue;
            }
            let rt = self.fn_ret_ty(t.callee.module, t.callee.node);
            if rt != TYPE_NONE {
                return rt;
            }
        }
        return TYPE_NONE;
    }

    // The element count an open-array local is filled with (its RV_REPEAT count or array-literal
    // arity); 0 = no filler found.
    const fn filled_len(self: &Self, b: &ir::CoreBody, l: u32) u64 {
        for si in 0..b.stmts_len() {
            let s = b.stmt(si as u32);
            if s.kind != ir::ST_ASSIGN || s.place == ir::IR_NONE {
                continue;
            }
            let pl = b.place(s.place);
            if pl.base != l || pl.proj_len != 0 {
                continue;
            }
            let rv = b.rvalue(s.rvalue);
            if rv.kind == ir::RV_AGGREGATE && rv.c == ir::AGG_ARRAY {
                return rv.b;
            }
            if rv.kind == ir::RV_REPEAT {
                let cnt = b.operand(rv.b);
                if cnt.kind == ir::OP_CONST {
                    let c = b.constant(cnt.data);
                    if c.kind == ir::CK_INT && c.val > 0 {
                        return c.val as u64;
                    }
                }
            }
        }
        return 0;
    }

    // Does this struct literal fill any fixed-array member from a place (C cannot initialize an
    // array member from a variable)?
    fn agg_has_array_field(self: &Self, b: &ir::CoreBody, rv: &ir::Rvalue) bool {
        for i in 0..rv.b {
            let opid = b.oper_arg((rv.a + i) as usize);
            if opid == ir::IR_NONE {
                continue;
            }
            let op = b.operand(opid);
            if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE {
                continue;
            }
            let y = self.rty_y(b, op.ty);
            if y.kind == TypeKind::TYPE_ARRAY {
                // Len 0 = a generic [T; N] interned unsized: still a C array field.
                return true;
            }
        }
        return false;
    }

    // `lhs = (T){ ..., .arr = {0}, ... }; memcpy(&lhs.arr, src, sizeof(T[n])); ...`.
    fn emit_struct_store_arrays(self: &mut Self, o: &mut String, b: &ir::CoreBody, s: &ir::Statement, rv: &ir::Rvalue) bool {
        let sdecl = self.agg_decl(b, rv.target);
        if sdecl == NODE_NONE {
            return self.fail("agg-struct");
        }
        let am = self.agg_module(b, rv.target);
        let sa = self.p().module_ast_const(am);
        let is_tuple = sa.ext_agg(sdecl).is_tuple;
        let ms = sa.ext(sdecl).aggregate.members;
        if ms.len != rv.b {
            return self.fail("agg-arity");
        }
        let mut lhs = self.sget();
        let mut ok = self.emit_place(b, s.place, &mut lhs);
        let mut post = self.sget();
        let mut fnm = self.sget();
        if ok {
            o.push_str("  ");
            o.push_string(&lhs);
            o.push_str(" = (");
            ok = self.ty_c(b.module, rv.target, "", o);
        }
        if ok {
            o.push_str("){ ");
            let mut emitted: u32 = 0;
            for i in 0..rv.b {
                if !ok {
                    break;
                }
                let opid = b.oper_arg((rv.a + i) as usize);
                if opid == ir::IR_NONE {
                    continue;
                }
                {
                    let aty9 = b.operand(opid).ty;
                    if aty9 != TYPE_NONE && self.erased(b, aty9) {
                        // Zero-sized field: no C member to store.
                        continue;
                    }
                }
                let fid = sa.list(ms)[i as usize];
                fnm.clear();
                if is_tuple {
                    fnm.push_str("_");
                    fnm.push_u64(i);
                } else {
                    self.mg.field_ident(am, fid, &mut fnm);
                }
                let op = b.operand(opid);
                let y = self.rty_y(b, op.ty);
                let is_arr = (op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE) && y.kind == TypeKind::TYPE_ARRAY;
                if is_arr {
                    // Left out of the compound literal on purpose: C zero-inits any non-designated
                    // field, and the memcpy below fills it. Emitting `.arr = {0}` for an array of
                    // aggregates would trip -Werror=missing-braces on stricter cc lanes.
                    let mut dstA = self.sget();
                    dstA.push_string(&lhs);
                    dstA.push_str(".");
                    dstA.push_string(&fnm);
                    ok = self.emit_array_copy(&mut post, b, &dstA, op.data);
                    self.sput(dstA);
                    continue;
                }
                if emitted != 0 {
                    o.push_str(", ");
                }
                o.push_str(".");
                o.push_string(&fnm);
                o.push_str(" = ");
                ok = self.emit_operand(b, opid, o);
                emitted += 1;
            }
            if emitted == 0 {
                o.push_str("0");
            }
            o.push_str(" };\n");
            o.push_string(&post);
        }
        self.sput(lhs);
        self.sput(post);
        self.sput(fnm);
        return ok;
    }

    // `lhs = (E){ .tag = T };` then one store per payload member: C cannot initialize an array
    // payload member from a variable (see `emit_member_store`).
    fn emit_variant_store_arrays(self: &mut Self, o: &mut String, b: &ir::CoreBody, s: &ir::Statement, rv: &ir::Rvalue) bool {
        let edecl = self.agg_decl(b, rv.target);
        if edecl == NODE_NONE {
            return self.fail("agg-enum");
        }
        let am = self.agg_module(b, rv.target);
        let ea = self.p().module_ast_const(am);
        let vn = ea.at_const(rv.item.node);
        let pl = vn.as_data.variant.payload;
        if pl.len != rv.b {
            return self.fail("agg-arity");
        }
        let mut lhs = self.sget();
        let mut ok = self.emit_place(b, s.place, &mut lhs);
        if ok {
            o.push_str("  ");
            o.push_string(&lhs);
            o.push_str(" = (");
            ok = self.ty_c(b.module, rv.target, "", o);
            o.push_str("){ .tag = ");
            self.mg.enum_tag(am, edecl, rv.item.node, o);
            o.push_str(" };\n");
        }
        let mut mem = self.sget();
        for i in 0..rv.b {
            if !ok {
                break;
            }
            let opid = b.oper_arg((rv.a + i) as usize);
            let aty = b.operand(opid).ty;
            if aty != TYPE_NONE && self.erased(b, aty) {
                // Zero-sized payload member: no C storage.
                continue;
            }
            mem.clear();
            mem.push_string(&lhs);
            mem.push_str(".payload.");
            self.mg.ident(am, ea.at_const(vn.as_data.variant.name).as_data.name.text, &mut mem);
            mem.push_str(".");
            let pid = ea.list(pl)[i as usize];
            if vn.as_variant().struct_payload && ea.at_const(pid).kind == NodeKind::NODE_FIELD {
                self.mg.ident(am, ea.at_const(ea.at_const(pid).as_data.field.name).as_data.name.text, &mut mem);
            } else {
                mem.push_str("_");
                mem.push_u64(i);
            }
            ok = self.emit_member_store(o, b, &mem, opid);
        }
        self.sput(lhs);
        self.sput(mem);
        return ok;
    }

    // A fixed-array literal whose temporary was coalesced with its final local can initialize that
    // local directly. C array assignment is illegal, so this must run at the declaration point.
    fn emit_array_init(self: &mut Self, o: &mut String, b: &ir::CoreBody, s: &ir::Statement, rv: &ir::Rvalue) bool {
        let pl = b.place(s.place);
        if pl.proj_len != 0 {
            return false;
        }
        let root = *self.sx_coal.at(pl.base as usize);
        if !*self.sx_fuse.at(root as usize) || *self.sx_declared.at(root as usize) {
            return false;
        }
        let mut name = self.sget();
        self.lspell(root, &mut name);
        o.push_str("  ");
        let okd = self.ty_c(b.module, b.local(root).ty, &name, o);
        self.sput(name);
        if !okd {
            return false;
        }
        self.sx_declared.set(root as usize, true);
        o.push_str(" = { ");
        let ok = self.emit_lit_elems(o, b, rv);
        o.push_str(" };\n");
        return ok;
    }

    fn emit_stmt(self: &mut Self, o: &mut String, b: &ir::CoreBody, s: &ir::Statement) bool {
        if s.kind == ir::ST_STORAGE_LIVE || s.kind == ir::ST_STORAGE_DEAD {
            // Markers carry no C.
            return true;
        }
        if s.kind == ir::ST_ASSIGN && s.place == self.sx_skip_place && s.rvalue == self.sx_skip_rvalue {
            return true;
        }
        if self.is_dead_store(b, s) {
            // Store to a never-read local: the pure rvalue has no side effect.
            return true;
        }
        if self.is_coalesced_store(b, s) {
            // `_dst = move _src` collapsed: both spell the same C variable.
            return true;
        }
        if self.is_inlined_store(b, s) {
            // Single-use pure temp: its rvalue reappears at the read.
            return true;
        }
        if s.kind != ir::ST_ASSIGN {
            return self.fail("stmt");
        }
        {
            let rv0 = b.rvalue(s.rvalue);
            if rv0.kind == ir::RV_INTRINSIC && rv0.c as u32 == ir::IN_ASM as u32 {
                return self.emit_asm_stmt(o, b, &rv0);
            }
            if rv0.kind == ir::RV_INTRINSIC && (rv0.c == ir::IN_VOLATILE_STORE || rv0.c == ir::IN_NT_STORE) {
                return self.emit_volatile_store(o, b, &rv0);
            }
            if rv0.kind == ir::RV_INTRINSIC && rv0.c == ir::IN_SIMD_STORE_NT {
                let p = b.oper_arg(rv0.a as usize);
                let v = b.oper_arg((rv0.a + 1) as usize);
                let vt = self.operand_ty(b, v);
                o.push_str("  { ");
                let mut ok = self.ty_c(b.module, vt, "__sc_ntv", o);
                o.push_str(" = ");
                ok = ok && self.emit_operand(b, v, o);
                o.push_str("; memcpy((void *)(");
                ok = ok && self.emit_operand(b, p, o);
                o.push_str("), &__sc_ntv, sizeof(__sc_ntv)); }\n");
                return ok;
            }
            if rv0.kind == ir::RV_INTRINSIC && rv0.c == ir::IN_SIMD_LOAD_NT {
                let p = b.oper_arg(rv0.a as usize);
                let mut d = self.sget();
                let mut ok = self.emit_place(b, s.place, &mut d);
                o.format_into("  memcpy(&{}, (const void *)(", d.as_str());
                ok = ok && self.emit_operand(b, p, o);
                o.format_into("), sizeof({}));\n", d.as_str());
                self.sput(d);
                return ok;
            }
            if rv0.kind == ir::RV_INTRINSIC && (rv0.c == ir::IN_SIMD_LOAD_INTERLEAVED || rv0.c == ir::IN_SIMD_STORE_INTERLEAVED) {
                let load = rv0.c == ir::IN_SIMD_LOAD_INTERLEAVED;
                let p = b.oper_arg(rv0.a as usize);
                let aty = if load {
                    rv0.target
                } else {
                    self.operand_ty(b, b.oper_arg((rv0.a + 1) as usize))
                };
                let mut rm = b.module;
                let mut rt = aty;
                let _ = self.mg.resolve(b.module, aty, &mut rm, &mut rt);
                let ay = *self.p().module_ast_const(rm).type_at(rt);
                let k = self.mg.arr_len(rm, &ay) as u64;
                let mut vm = rm;
                let mut vt = ay.as_data.arr.elem;
                let _ = self.mg.resolve(rm, ay.as_data.arr.elem, &mut vm, &mut vt);
                let vy = *self.p().module_ast_const(vm).type_at(vt);
                let n = self.mg.arr_len(vm, &vy) as u64;
                let et = vy.as_data.arr.elem;
                let tot = k * n;
                o.push_str("  { ");
                let mut ok = true;
                if !load {
                    let v = b.oper_arg((rv0.a + 1) as usize);
                    ok = ok && self.ty_c(b.module, aty, "__sc_ilv", o);
                    o.push_str(" = ");
                    ok = ok && self.emit_operand(b, v, o);
                    o.push_str("; ");
                }
                let mut es = self.sget();
                ok = ok && self.ty_c(vm, et, "", &mut es);
                o.format_into("{} __sc_is[{}]; {} __sc_id[{}]; ", es.as_str(), tot, es.as_str(), tot);
                self.sput(es);
                if load {
                    let mut d = self.sget();
                    ok = ok && self.emit_place(b, s.place, &mut d);
                    o.push_str("memcpy(__sc_is, (const void *)(");
                    ok = ok && self.emit_operand(b, p, o);
                    o.format_into(
                        "), sizeof(__sc_is)); for (size_t __i = 0; __i < {}; __i++) for (size_t __c = 0; __c < {}; __c++) __sc_id[__c * {} + __i] = __sc_is[__i * {} + __c]; memcpy(&{}, __sc_id, sizeof(__sc_id)); }}\n",
                        n,
                        k,
                        n,
                        k,
                        d.as_str(),
                    );
                    self.sput(d);
                } else {
                    o.format_into(
                        "memcpy(__sc_is, &__sc_ilv, sizeof(__sc_is)); for (size_t __i = 0; __i < {}; __i++) for (size_t __c = 0; __c < {}; __c++) __sc_id[__i * {} + __c] = __sc_is[__c * {} + __i]; memcpy((void *)(",
                        n,
                        k,
                        k,
                        n,
                    );
                    ok = ok && self.emit_operand(b, p, o);
                    o.push_str("), __sc_id, sizeof(__sc_id)); }\n");
                }
                return ok;
            }
            if rv0.kind == ir::RV_INTRINSIC && (rv0.c == ir::IN_PREFETCH_READ || rv0.c == ir::IN_PREFETCH_WRITE) {
                o.push_str("  __builtin_prefetch((const void *)(");
                let ok = self.emit_operand(b, b.oper_arg(rv0.a as usize), o);
                let mut loc: i64 = 3;
                if rv0.b >= 2 {
                    let lop = b.operand(b.oper_arg((rv0.a + 1) as usize));
                    if lop.kind == ir::OP_CONST && b.constant(lop.data).kind == ir::CK_INT {
                        loc = b.constant(lop.data).val;
                    }
                }
                let loc_s = switch loc {
                    0 => "0",
                    1 => "1",
                    2 => "2",
                    _ => "3",
                };
                o.push_str(mbe::if_s(rv0.c == ir::IN_PREFETCH_READ, "), 0, ", "), 1, "));
                o.push_str(loc_s);
                o.push_str(");\n");
                return ok;
            }
            if rv0.kind == ir::RV_INTRINSIC && rv0.c == ir::IN_SFENCE {
                o.push_str("  __atomic_thread_fence(__ATOMIC_RELEASE);\n");
                return true;
            }
            let sb = b.place(s.place).base as usize;
            let lf = if self.ml_lf.len() != 0 && b.place(s.place).proj_len == 0 {
                self.ml_lf[sb].state
            } else {
                LF_NONE
            };
            if lf != LF_NONE && (rv0.kind == ir::RV_BINARY || rv0.kind == ir::RV_UNARY) {
                return self.emit_lf_op(o, b, s, &rv0);
            }
            if self.vec_rv(b, &rv0) {
                return self.emit_vec_store(o, b, s, &rv0);
            }
            if rv0.kind == ir::RV_USE && lf != LF_BITS && self.ml_chunks.len() != 0 && b.place(s.place).proj_len == 0 && self.ml_alias[sb] != ir::IR_NONE && self.ml_src(
                sb as u32,
            ) != ir::IR_NONE {
                // The copy of a comparison's result its `choose` reads as the comparison's lane temps.
                return true;
            }
            if rv0.kind == ir::RV_INTRINSIC && rv0.c as u32 == ir::IN_SAFEPOINT as u32 {
                if self.ticks_on(b) {
                    o.push_str("  if (__builtin_expect(--__sc_spc == 0, 0)) __sc_spc = __sc_preempt_check();\n");
                }
                return true;
            }
            if rv0.kind == ir::RV_INTRINSIC && rv0.c as u32 == ir::IN_SAFEPOINT_C as u32 {
                // Combined form: identical hot tick; the cold half also asks the runtime's cancel
                // hook, and the switch on the result enters the frame's cancellation ladder.
                let mut cp = self.sget();
                let okc = self.emit_place(b, s.place, &mut cp);
                if okc {
                    o.push_str("  ");
                    o.push_string(&cp);
                    o.push_str(" = 0;\n");
                    if self.ticks_on(b) {
                        o.push_str("  if (__builtin_expect(--__sc_spc == 0, 0)) { __sc_spc = __sc_preempt_check(); ");
                        o.push_string(&cp);
                        o.push_str(" = __sc_cancel_tick(); }\n");
                    }
                }
                self.sput(cp);
                return okc;
            }
            if rv0.kind == ir::RV_INTRINSIC && (rv0.c as u32 == ir::IN_VA_START as u32 || rv0.c as u32 == ir::IN_VA_END as u32) {
                // The assignment's place IS the va_list lvalue the macro mutates.
                let mut mac = String::from_str(
                    mbe::if_s(rv0.c as u32 == ir::IN_VA_START as u32, "  va_start(", "  va_end("),
                );
                if !self.emit_place(b, s.place, &mut mac) {
                    return false;
                }
                if rv0.c as u32 == ir::IN_VA_START as u32 && rv0.b != 0 {
                    mac.push_str(", ");
                    if !self.emit_operand(b, b.oper_arg(rv0.a as usize), &mut mac) {
                        return false;
                    }
                }
                mac.push_str(");\n");
                o.push_string(&mac);
                return true;
            }
        }
        // Rvalues are effect-free (calls are terminators), so a VOID-typed store carries no C
        // (untyped places are real data whose type recovers at declaration).
        if b.place(s.place).ty != TYPE_NONE && self.erased(b, b.place(s.place).ty) {
            return true;
        }
        if b.place(s.place).proj_len == 0 && self.pack_void(b, b.place(s.place).base) {
            // A copy of results with no C value.
            return true;
        }
        // A stored CK_UNIT is the lowerer's "no meaningful value" marker (expression-statement
        // results); the established emitter never materializes it.
        {
            let rv0 = b.rvalue(s.rvalue);
            if rv0.kind == ir::RV_USE {
                let op0 = b.operand(rv0.a);
                if op0.kind == ir::OP_CONST && b.constant(op0.data).kind == ir::CK_UNIT {
                    return true;
                }
            }
        }
        {
            let rv0 = b.rvalue(s.rvalue);
            if rv0.kind == ir::RV_AGGREGATE && rv0.c == ir::AGG_ARRAY {
                let pl9 = b.place(s.place);
                let root9 = *self.sx_coal.at(pl9.base as usize);
                let root_array = self.rty_y(b, b.local(root9).ty).kind == TypeKind::TYPE_ARRAY;
                if root_array && pl9.proj_len == 0 && *self.sx_fuse.at(root9 as usize) && !*self.sx_declared.at(
                    root9 as usize,
                ) {
                    return self.emit_array_init(o, b, s, &rv0);
                }
                // An array literal COERCED to a slice view: `(Slice__T){ (T[N]){..}, N }`; the
                // compound literal lives to the end of the enclosing block.
                let mut rmS = b.module;
                let mut rtS = b.place(s.place).ty;
                self.rty(b, b.place(s.place).ty, &mut rmS, &mut rtS);
                let yS = *self.p().module_ast_const(rmS).type_at(rtS);
                if yS.kind == TypeKind::TYPE_INSTANCE {
                    let itS = *self.p().module_ast_const(rmS).instance(yS.as_data.inst);
                    if (self.is_prelude(itS.module, itS.decl, "Slice") || self.is_prelude(
                        itS.module,
                        itS.decl,
                        "SliceMut",
                    )) && itS.n >= 1 {
                        let mut lhs9 = self.sget();
                        let mut cast9 = self.sget();
                        let mut et9 = self.sget();
                        let mut ok9 = self.emit_place(b, s.place, &mut lhs9) && self.ty_c(
                            b.module,
                            b.place(s.place).ty,
                            "",
                            &mut cast9,
                        ) && self.mg.ctype(rmS, itS.args[0], "", &mut et9);
                        if ok9 {
                            o.push_str("  ");
                            let fuse9 = pl9.proj_len == 0 && *self.sx_fuse.at(root9 as usize) && !*self.sx_declared.at(
                                root9 as usize,
                            );
                            if fuse9 {
                                ok9 = self.ty_c(b.module, b.local(root9).ty, &lhs9, o);
                                if ok9 {
                                    self.sx_declared.set(root9 as usize, true);
                                }
                            } else {
                                o.push_string(&lhs9);
                            }
                            o.push_str(" = (");
                            o.push_string(&cast9);
                            o.push_str("){ .ptr = (");
                            o.push_string(&et9);
                            o.push_str("[");
                            o.push_u64(rv0.b);
                            o.push_str("]){ ");
                            ok9 = ok9 && self.emit_lit_elems(o, b, &rv0);
                            o.push_str(" }, .len = ");
                            o.push_u64(rv0.b);
                            o.push_str(" };\n");
                        }
                        self.sput(lhs9);
                        self.sput(cast9);
                        self.sput(et9);
                        return ok9;
                    }
                }
                return self.emit_array_stores(o, b, s, &rv0);
            }
            if rv0.kind == ir::RV_REPEAT {
                return self.emit_repeat_stores(o, b, s, &rv0);
            }
            if rv0.kind == ir::RV_AGGREGATE && (rv0.c == ir::AGG_STRUCT || rv0.c == ir::AGG_TUPLE) && self.agg_has_array_field(
                b,
                &rv0,
            ) {
                return self.emit_struct_store_arrays(o, b, s, &rv0);
            }
            if rv0.kind == ir::RV_AGGREGATE && rv0.c == ir::AGG_VARIANT && self.agg_has_array_field(b, &rv0) {
                return self.emit_variant_store_arrays(o, b, s, &rv0);
            }
            if rv0.kind == ir::RV_CLOSURE && self.closure_has_array_cap(b, &rv0) {
                return self.emit_closure_store_arrays(o, b, s, &rv0);
            }
            if rv0.kind == ir::RV_CAST && rv0.b == ir::CAST_SIMD_ARRAY {
                return self.emit_vec_cast_store(o, b, s, &rv0);
            }
        }
        return self.emit_stmt_tail(o, b, s);
    }

    // The store forms after the intrinsic ones: erased dyn envs, dead never-typed copies, whole
    // array copies, compound assignment, then the plain `place = rvalue`.
    fn emit_stmt_tail(self: &mut Self, o: &mut String, b: &ir::CoreBody, s: &ir::Statement) bool {
        // a capturing closure erased to `dyn fn` boxes its env first: statement-level emission.
        {
            let rv0 = b.rvalue(s.rvalue);
            if rv0.kind == ir::RV_DYN {
                let mut omD = b.module;
                let mut otD = b.operand(rv0.a).ty;
                self.rty(b, b.operand(rv0.a).ty, &mut omD, &mut otD);
                if self.p().module_ast_const(omD).type_at(otD).kind == TypeKind::TYPE_FUNCTION {
                    return self.emit_dyn_env_store(o, b, s, &rv0, omD, otD);
                }
            }
        }
        // A store whose source is a NEVER-typed temp sits on a dead path: emit nothing.
        {
            let rv0 = b.rvalue(s.rvalue);
            if rv0.kind == ir::RV_USE {
                let op0 = b.operand(rv0.a);
                if (op0.kind == ir::OP_COPY || op0.kind == ir::OP_MOVE) && op0.ty != TYPE_NONE {
                    if self.rty_y(b, op0.ty).kind == TypeKind::TYPE_NEVER {
                        return true;
                    }
                }
            }
        }
        // Fixed C arrays cannot assign: whole-array stores copy bytes.
        {
            let an = self.arr_n(b, b.place(s.place).ty);
            if an > 0 {
                let rv0 = b.rvalue(s.rvalue);
                let mut zero = rv0.kind == ir::RV_INTRINSIC && rv0.c == ir::IN_ZEROED;
                if rv0.kind != ir::RV_USE && !zero {
                    return self.fail("array-store");
                }
                if !zero && b.operand(rv0.a).kind == ir::OP_CONST {
                    let c0 = b.constant(b.operand(rv0.a).data);
                    zero = c0.kind == ir::CK_INT && c0.val == 0;
                }
                if zero {
                    // Zeroing a whole array is a byte fill.
                    let mut zl = self.sget();
                    let okz = self.emit_place(b, s.place, &mut zl);
                    if okz && rv0.kind == ir::RV_INTRINSIC && self.mg.holds_box(b.module, b.place(s.place).ty, 0) {
                        // An array of values that hold a Box has no all-zero form.
                        o.push_str("  __sc_panic_str((const uint8_t *)\"");
                        o.push_str(ZEROED_BOX_MSG);
                        o.push_str("\", ");
                        o.push_u64(ZEROED_BOX_MSG.len() as u64);
                        o.push_str(");\n");
                    }
                    if okz {
                        o.push_str("  memset(&");
                        o.push_string(&zl);
                        o.push_str(", 0, sizeof(");
                        o.push_string(&zl);
                        o.push_str("));\n");
                    }
                    self.sput(zl);
                    return okz;
                }
                let op0 = b.operand(rv0.a);
                if op0.kind != ir::OP_COPY && op0.kind != ir::OP_MOVE {
                    return self.fail("array-store");
                }
                let mut lhs2 = self.sget();
                let mut rhs2 = self.sget();
                let ok2 = self.emit_place(b, s.place, &mut lhs2) && self.emit_place(b, op0.data, &mut rhs2);
                if ok2 {
                    // A designated literal may carry FEWER elements than the destination (its
                    // recorded type keeps the spelled count): zero-fill, then copy what exists.
                    let mut short_src = false;
                    {
                        let sn = self.arr_n(b, b.place(op0.data).ty);
                        if sn > 0 && sn < an {
                            short_src = true;
                        }
                    }
                    if short_src {
                        o.push_str("  memset(&");
                        o.push_string(&lhs2);
                        o.push_str(", 0, sizeof(");
                        o.push_string(&lhs2);
                        o.push_str("));\n");
                    }
                    // The source is spelled without `&`: an array parameter is a pointer in C.
                    o.push_str("  memcpy(&");
                    o.push_string(&lhs2);
                    o.push_str(", ");
                    o.push_string(&rhs2);
                    o.push_str(", sizeof(");
                    if short_src {
                        o.push_string(&rhs2);
                    } else {
                        o.push_string(&lhs2);
                    }
                    o.push_str("));\n");
                }
                self.sput(lhs2);
                self.sput(rhs2);
                return ok2;
            }
        }
        if self.try_compound_assign(o, b, s) {
            return self.err.len() == 0;
        }
        let pl0 = b.place(s.place);
        let root0 = *self.sx_coal.at(pl0.base as usize);
        let fuse_decl = pl0.proj_len == 0 && *self.sx_fuse.at(root0 as usize) && !*self.sx_declared.at(root0 as usize);
        if !fuse_decl {
            // The pieces appear in output order, so they spell straight into the output buffer
            // (a failed statement leaves partial text; every failure path discards the body).
            o.push_str("  ");
            let mut ok = self.emit_place(b, s.place, o);
            if ok {
                o.push_str(" = ");
                ok = self.emit_rvalue(b, s.rvalue, o);
            }
            if ok {
                o.push_str(";\n");
            }
            return ok;
        }
        let mut lhs = self.sget();
        let mut rhs = self.sget();
        let ok = self.emit_place(b, s.place, &mut lhs) && self.emit_rvalue(b, s.rvalue, &mut rhs);
        if ok {
            o.push_str("  ");
            self.sx_declared.set(root0 as usize, true);
            let mut decl = self.sget();
            if !self.ty_c(b.module, b.local(root0).ty, &lhs, &mut decl) {
                return false;
            }
            o.push_string(&decl);
            self.sput(decl);
            o.push_str(" = ");
            o.push_string(&rhs);
            o.push_str(";\n");
        }
        self.sput(lhs);
        self.sput(rhs);
        return ok;
    }

    // A capturing closure erased to `dyn fn`: box the env on the Global heap, then build the fat
    // value. The pair's `__free` only deallocates the env, so owning captures refuse.
    fn emit_dyn_env_store(
        self: &mut Self,
        o: &mut String,
        b: &ir::CoreBody,
        s: &ir::Statement,
        rv: &ir::Rvalue,
        om: ModuleId,
        ot: TypeId,
    ) bool {
        let mut dm = b.module;
        let mut dt = rv.target;
        self.rty(b, rv.target, &mut dm, &mut dt);
        let mut envc = String::new();
        let mut tc = String::new();
        let mut pair = String::new();
        let mut lhs = String::new();
        let mut opv = String::new();
        let mut dpd = String::new();
        let mut ok = self.mg.ctype(om, ot, "", &mut envc) && self.mg.ctype(om, ot, "*__dp", &mut dpd) && self.ty_c(
            b.module,
            rv.target,
            "",
            &mut tc,
        ) && self.emit_place(b, s.place, &mut lhs) && self.emit_operand(b, rv.a, &mut opv);
        if ok {
            ok = self.dyn_pair(dm, dt, om, ot, true, 0, TYPE_NONE, &mut pair);
        }
        if ok {
            // The env of a closure without captures is its function pointer: a declarator, so
            // the allocation converts through `void *`.
            o.push_str("  { ");
            o.push_string(&dpd);
            o.push_str(" = (void *)Global__alloc(");
            self.push_global_arg(o);
            o.push_str(", sizeof(");
            o.push_string(&envc);
            o.push_str("), _Alignof(");
            o.push_string(&envc);
            o.push_str(")); *__dp = ");
            o.push_string(&opv);
            o.push_str("; ");
            o.push_string(&lhs);
            o.push_str(" = ((");
            o.push_string(&tc);
            o.push_str("){ .data = __dp, .vt = &");
            o.push_string(&pair);
            o.push_str("__vtbl }); }\n");
        }
        return ok;
    }

    // `__asm__ volatile ("tpl" : "=r"(out).. : "r"(in).. : "clobber"..);`, strings verbatim from
    // the body's asm record the rvalue's item indexes; outputs render the place a copy operand
    // carries.
    fn emit_asm_stmt(self: &mut Self, o: &mut String, b: &ir::CoreBody, rv: &ir::Rvalue) bool {
        let src = self.p().modules.at(rv.item.module as usize).source.as_str();
        let d = *b.asms.at(rv.item.node as usize);
        o.push_str("  __asm__ volatile (");
        if d.template.end <= d.template.start {
            o.push_str("\"\"");
        } else {
            push_c_asm_str(src.slice(d.template.start as usize, d.template.end as usize), o);
        }
        let want = d.nout != 0 || d.nin != 0 || d.nclob != 0;
        let mut ok = true;
        if want {
            o.push_str(" : ");
            for i in 0..d.nout {
                if !ok {
                    break;
                }
                if i != 0 {
                    o.push_str(", ");
                }
                let cs = *b.asm_spans.at((d.cons + i) as usize);
                push_c_asm_str(src.slice(cs.start as usize, cs.end as usize), o);
                o.push_str("(");
                let opid = b.oper_arg((rv.a + i) as usize);
                let op = b.operand(opid);
                if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
                    ok = self.emit_place(b, op.data, o);
                } else {
                    ok = self.fail("asm-out");
                }
                o.push_str(")");
            }
        }
        if (d.nin != 0 || d.nclob != 0) && ok {
            o.push_str(" : ");
            for i in 0..d.nin {
                if !ok {
                    break;
                }
                if i != 0 {
                    o.push_str(", ");
                }
                let cs = *b.asm_spans.at((d.cons + d.nout + i) as usize);
                push_c_asm_str(src.slice(cs.start as usize, cs.end as usize), o);
                o.push_str("(");
                let opid = b.oper_arg((rv.a + d.nout + i) as usize);
                ok = self.emit_operand(b, opid, o);
                o.push_str(")");
            }
        }
        if d.nclob != 0 && ok {
            o.push_str(" : ");
            for k in 0..d.nclob {
                if k != 0 {
                    o.push_str(", ");
                }
                let cs = *b.asm_spans.at((d.cons + d.nout + d.nin + k) as usize);
                push_c_asm_str(src.slice(cs.start as usize, cs.end as usize), o);
            }
        }
        o.push_str(");\n");
        return ok;
    }

    // True when array literal `rv` leaves a slot unwritten (an IR_NONE operand).
    const fn lit_has_holes(b: &ir::CoreBody, rv: &ir::Rvalue) bool {
        for i in 0..rv.b {
            if b.oper_arg((rv.a + i) as usize) == ir::IR_NONE {
                return true;
            }
        }
        return false;
    }

    // Array literal `rv`'s C initializer elements: with holes each written slot is designated
    // (`[i] = v`); an empty list spells `0`.
    fn emit_lit_elems(self: &mut Self, o: &mut String, b: &ir::CoreBody, rv: &ir::Rvalue) bool {
        let sparse = CEmit::lit_has_holes(b, rv);
        let mut emitted: u32 = 0;
        for i in 0..rv.b {
            let op = b.oper_arg((rv.a + i) as usize);
            if op == ir::IR_NONE {
                continue;
            }
            if emitted != 0 {
                o.push_str(", ");
            }
            if sparse {
                o.push_str("[");
                o.push_u64(i);
                o.push_str("] = ");
            }
            if !self.emit_operand(b, op, o) {
                return false;
            }
            emitted += 1;
        }
        if emitted == 0 {
            o.push_str("0");
        }
        return true;
    }

    // C forbids array assignment: an array literal stores element-wise into the place.
    fn emit_array_stores(self: &mut Self, o: &mut String, b: &ir::CoreBody, s: &ir::Statement, rv: &ir::Rvalue) bool {
        let mut base = self.sget();
        let mut ok = self.emit_place(b, s.place, &mut base);
        {
            // Designated-init holes zero-fill: blank the storage before the written slots land.
            if ok && CEmit::lit_has_holes(b, rv) {
                o.push_str("  memset(&");
                o.push_string(&base);
                o.push_str(", 0, sizeof(");
                o.push_string(&base);
                o.push_str("));\n");
            }
        }
        for i in 0..rv.b {
            if !ok {
                break;
            }
            let opid = b.oper_arg((rv.a + i) as usize);
            if opid == ir::IR_NONE {
                continue;
            }
            let mut elem = self.sget();
            elem.push_string(&base);
            elem.push_str("[");
            elem.push_u64(i);
            elem.push_str("]");
            ok = self.emit_member_store(o, b, &elem, opid);
            self.sput(elem);
        }
        self.sput(base);
        return ok;
    }

    // `dst = op;`, or an array copy when `op` reads a fixed-array place: C cannot assign or
    // initialize an array from a variable.
    fn emit_member_store(self: &mut Self, o: &mut String, b: &ir::CoreBody, dst: &String, opid: u32) bool {
        let op = b.operand(opid);
        if (op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE) && self.rty_y(b, op.ty).kind == TypeKind::TYPE_ARRAY {
            return self.emit_array_copy(o, b, dst, op.data);
        }
        o.push_str("  ");
        o.push_string(dst);
        o.push_str(" = ");
        let ok = self.emit_operand(b, opid, o);
        o.push_str(";\n");
        return ok;
    }

    // A vector or mask type resolved: its lane count and, for a vector, its lane builtin. False for any
    // other type.
    fn vec_ty(self: &Self, b: &ir::CoreBody, t: TypeId, n: &mut i64, bt: &mut BuiltinType) bool {
        let mut rm = b.module;
        let mut rt = t;
        self.rty(b, t, &mut rm, &mut rt);
        let y = *self.p().module_ast_const(rm).type_at(rt);
        if !y.is_vec() {
            return false;
        }
        *n = self.mg.arr_len(rm, &y);
        if y.kind == TypeKind::TYPE_SIMD {
            let mut em = rm;
            let mut et = y.as_data.arr.elem;
            let _ = self.mg.resolve(rm, y.as_data.arr.elem, &mut em, &mut et);
            *bt = self.p().module_ast_const(em).type_at(et).builtin();
        }
        return *n > 0;
    }

    // An rvalue the emitter writes as vector statements (`emit_vec_store`): an RV_SIMD, or an
    // operator or numeric cast over vector types.
    fn vec_rv(self: &Self, b: &ir::CoreBody, rv: &ir::Rvalue) bool {
        let k = rv.kind;
        let unary = k == ir::RV_UNARY && (rv.b == tt::TokenType::Minus as u32 || rv.b == tt::TokenType::Tilde as u32);
        return k == ir::RV_SIMD || (k == ir::RV_BINARY || unary || k == ir::RV_CAST && rv.b == ir::CAST_NUMERIC) && rv.target != TYPE_NONE && self.rty_y(
            b,
            rv.target,
        ).kind == TypeKind::TYPE_SIMD;
    }

    // Vector rvalue `rv` stored to `s.place`: a lane loop over the storage arrays with a constant trip
    // count, or `memcpy` for the operations that move bytes. A trapping lane operation collects a
    // failure bit per lane and traps once, at the lowest failing lane (`__sc_panic_lane`); a mask
    // result collects its lane bits.
    fn emit_vec_store(self: &mut Self, o: &mut String, b: &ir::CoreBody, s: &ir::Statement, rv: &ir::Rvalue) bool {
        if rv.kind == ir::RV_SIMD && ir::simd_op(rv.c).rule >= ir::SR_INDEX {
            return self.emit_vec_ops(o, b, s, rv);
        }
        let mut ops: [u32; 3] = [ir::IR_NONE; 3];
        let mut nops: u32 = 1;
        ops[0] = rv.a;
        if rv.kind == ir::RV_SIMD {
            nops = rv.b;
            for i in 0..nops {
                ops[i as usize] = b.oper_arg((rv.a + i) as usize);
            }
        } else if rv.kind == ir::RV_BINARY {
            nops = 2;
            ops[1] = rv.b;
        }
        let c = pick(rv.kind == ir::RV_SIMD, rv.c, 255u8);
        let mut d = self.sget();
        let store = c == ir::SIMD_STORE || c == ir::SIMD_STORE_RAW;
        let mut ok = store || self.emit_place(b, s.place, &mut d);
        let mut sp: [String; 3] = [String::new(), String::new(), String::new()];
        let mut lanes: [bool; 3] = [false; 3];
        let mut pre = String::new();
        let mut fz: [bool; 3] = [false; 3];
        let mut n: i64 = 0;
        let mut rn: i64 = 0;
        let mut bt = BuiltinType::BT_VOID;
        let mut rbt = BuiltinType::BT_VOID;
        let mut obt = BuiltinType::BT_VOID;
        for i in 0..nops {
            let opid = ops[i as usize];
            let mut on: i64 = 0;
            let ot = b.operand(opid).ty;
            lanes[i as usize] = self.vec_ty(b, ot, &mut on, &mut obt) && self.rty_y(b, ot).kind == TypeKind::TYPE_SIMD;
            if lanes[i as usize] && (n == 0 || c == ir::SIMD_CHOOSE) {
                n = on;
                bt = obt;
            }
            // A merged operand: its lanes are computed in this statement's loop.
            let q = self.fused_local(b, opid);
            if q != ir::IR_NONE {
                ok = ok && self.fused_lanes(b, q, &mut pre);
                sp[i as usize].format_into("__sc_v{}", q);
                fz[i as usize] = true;
            } else {
                ok = ok && self.emit_operand(b, opid, &mut sp[i as usize]);
            }
        }
        // The result's lanes: of the cast result for the changed-lane mask.
        let rt = if c == ir::SIMD_CAST_CHANGED {
            b.operand(ops[1]).ty
        } else {
            rv.target
        };
        let _ = self.vec_ty(b, rt, &mut rn, &mut rbt);
        if c == ir::SIMD_IOTA {
            n = rn;
            bt = rbt;
        }
        if !ok {
            self.sput(d);
            return false;
        }
        // A contiguous load or store through its entry, at the checked start.
        if self.simd_on && (c == ir::SIMD_LOAD || c == ir::SIMD_LOAD_RAW || store) {
            let mut vp = vplan_none();
            let ld = !store;
            let vi = pick(c == ir::SIMD_STORE, 2usize, 1usize);
            let mut pn: i64 = 0;
            let mut pbt = BuiltinType::BT_VOID;
            if ld {
                pn = rn;
                pbt = rbt;
            } else {
                let _ = self.vec_ty(b, b.operand(ops[vi]).ty, &mut pn, &mut pbt);
            }
            vp.pl = self.vplan(
                ir::OP_SIMD + pick(ld, ir::SIMD_LOAD, ir::SIMD_STORE) as u32,
                pbt,
                pick(ld, pbt, BuiltinType::BT_VOID),
                pn,
            );
            if vp.pl.form != sp::PF_SCALAR {
                let mut psp: [String; 3] = [String::new(), String::new(), String::new()];
                psp[0].push_string(&sp[0]);
                if c == ir::SIMD_LOAD || c == ir::SIMD_STORE {
                    psp[0].format_into(".ptr + {}", sp[1].as_str());
                }
                vp.kinds[0] = VK_PTR;
                vp.res = pick(ld, VR_VEC, VR_UNIT);
                vp.raw = (c == ir::SIMD_LOAD_RAW || c == ir::SIMD_STORE_RAW) && self.vec_addr_taken(b, s.place, rv);
                if !ld {
                    psp[1].push_string(&sp[vi]);
                }
                let pok = self.emit_planned(o, &vp, &psp, pick(ld, 1u32, 2u32), &d);
                self.sput(d);
                return pok;
            }
        }
        // The operations that move lanes: a lane loop. A bitcast reads the bytes as other lanes, and a
        // raw pointer may address the destination: `memmove`.
        let lp = "  for (uint32_t __sc_i = 0; __sc_i < ";
        if c == ir::SIMD_BITCAST || c == ir::SIMD_LOAD_RAW || c == ir::SIMD_STORE_RAW {
            if c == ir::SIMD_STORE_RAW {
                o.format_into("  memmove({}, &{}, sizeof({}));\n", sp[0].as_str(), sp[1].as_str(), sp[1].as_str());
            } else {
                o.format_into(
                    "  memmove(&{}, {}{}, sizeof({}));\n",
                    d.as_str(),
                    pick(c == ir::SIMD_BITCAST, "&", ""),
                    sp[0].as_str(),
                    d.as_str(),
                );
            }
        } else if c == ir::SIMD_LOAD {
            o.format_into(
                "{}{}; __sc_i++) {}.l[__sc_i] = {}.ptr[{} + __sc_i];\n",
                lp,
                rn,
                d.as_str(),
                sp[0].as_str(),
                sp[1].as_str(),
            );
        } else if c == ir::SIMD_STORE {
            // A merged vector's lanes are computed in the loop (`vec_fusion`).
            o.format_into(
                "{}{}; __sc_i++) {{ {}{}.ptr[{} + __sc_i] = {}{}; }}\n",
                lp,
                n,
                pre.as_str(),
                sp[0].as_str(),
                sp[1].as_str(),
                sp[2].as_str(),
                pick(fz[2], "", ".l[__sc_i]"),
            );
        } else if (c == ir::SIMD_LOW_HALF || c == ir::SIMD_HIGH_HALF) && self.chunk_halves(
            rn as u64 * lane_bytes(rbt),
            fz[0],
        ) {
            // Whole 16-byte chunks: GCC builds a half that a lane loop copies out of the chunks'
            // union one lane at a time.
            let hc = rn as u64 * lane_bytes(rbt) / 16;
            let at = pick(c == ir::SIMD_HIGH_HALF, hc, 0);
            if hc == 1 {
                o.format_into("  {} = {}.c[{}];\n", d.as_str(), sp[0].as_str(), at);
            }
            for j in 0..pick(hc == 1, 0, hc) {
                o.format_into("  {}.c[{}] = {}.c[{}];\n", d.as_str(), j, sp[0].as_str(), at + j);
            }
        } else if c == ir::SIMD_LOW_HALF || c == ir::SIMD_HIGH_HALF {
            o.format_into(
                "{}{}; __sc_i++) {}.l[__sc_i] = {}.l[__sc_i + {}];\n",
                lp,
                rn,
                d.as_str(),
                sp[0].as_str(),
                pick(c == ir::SIMD_HIGH_HALF, rn, 0),
            );
        } else if c == ir::SIMD_CONCAT && self.chunk_halves(n as u64 * lane_bytes(bt), fz[0] || fz[1]) {
            let hc = n as u64 * lane_bytes(bt) / 16;
            for j in 0..hc {
                for h in 0..2u64 {
                    o.format_into("  {}.c[{}] = {}", d.as_str(), h * hc + j, sp[h as usize].as_str());
                    if hc > 1 {
                        o.format_into(".c[{}]", j);
                    }
                    o.push_str(";\n");
                }
            }
        } else if c == ir::SIMD_CONCAT {
            o.format_into(
                "{}{}; __sc_i++) {{ {}.l[__sc_i] = {}.l[__sc_i]; {}.l[__sc_i + {}] = {}.l[__sc_i]; }}\n",
                lp,
                n,
                d.as_str(),
                sp[0].as_str(),
                d.as_str(),
                n,
                sp[1].as_str(),
            );
        } else {
            ok = self.emit_vec_lanes(o, b, s.place, rv, c, &ops, &d, &sp, &lanes, n, bt, rbt, &pre, &fz);
        }
        self.sput(d);
        return ok;
    }

    // RV_SIMD codes SIMD_SWIZZLE and up (`ir::SR_INDEX` and up), stored to `s.place`: a rearrangement
    // into a scratch result (an operand may be the destination), a reduction as one loop in the order
    // its definition fixes, and a masked or gather memory form as a loop that collects the failing
    // active lanes, one trap at the lowest, then one element access per active lane in lane order.
    fn emit_vec_ops(self: &mut Self, o: &mut String, b: &ir::CoreBody, s: &ir::Statement, rv: &ir::Rvalue) bool {
        let c = rv.c;
        let op = ir::simd_op(c);
        let mut sp: [String; 4] = [String::new(), String::new(), String::new(), String::new()];
        let mut ok = true;
        for i in 0..rv.b {
            ok = ok && self.emit_operand(b, b.oper_arg((rv.a + i) as usize), &mut sp[i as usize]);
        }
        let vk = if op.rule == ir::SR_MASKED || op.rule == ir::SR_MLOAD || op.rule == ir::SR_MSTORE {
            op.arity as u32 - 1
        } else if op.rule == ir::SR_DOT4 {
            1u32
        } else {
            0u32
        };
        let mut n: i64 = 0;
        let mut bt = BuiltinType::BT_VOID;
        ok = ok && self.vec_ty(b, b.operand(b.oper_arg((rv.a + vk) as usize)).ty, &mut n, &mut bt);
        let mut rn: i64 = 0;
        let mut rbt = bt;
        let mut rm = b.module;
        let mut rt = rv.target;
        self.rty(b, rv.target, &mut rm, &mut rt);
        let ry = *self.p().module_ast_const(rm).type_at(rt);
        if ry.kind == TypeKind::TYPE_BUILTIN {
            rbt = ry.builtin();
        } else {
            let _ = self.vec_ty(b, rv.target, &mut rn, &mut rbt);
        }
        let unit = ry.kind == TypeKind::TYPE_BUILTIN && rbt == BuiltinType::BT_VOID;
        let mut d = self.sget();
        ok = ok && (unit || self.emit_place(b, s.place, &mut d));
        if !ok {
            self.sput(d);
            return false;
        }
        if self.simd_on && self.emit_vec_ops_planned(o, b, rv, &sp, n, bt, rn, rbt, &d) {
            self.sput(d);
            return true;
        }
        o.push_str("  {\n");
        // A start, a mask, a pointer or a slice reads once, before any lane: a forwarded operand
        // expression (its own checks included) must run exactly once whatever the lanes do. A name or
        // a literal is read where it is used.
        for i in 0..rv.b {
            let ot = b.operand(b.oper_arg((rv.a + i) as usize)).ty;
            let k = self.rty_y(b, ot).kind;
            if k != TypeKind::TYPE_SIMD && k != TypeKind::TYPE_ARRAY && !plain_spelling(&sp[i as usize]) {
                let mut nm = String::new();
                nm.format_into("__sc_o{}", i);
                o.push_str("  ");
                ok = ok && self.ty_c(b.module, ot, &nm, o);
                o.format_into(" = {};\n", sp[i as usize].as_str());
                sp[i as usize] = nm;
            }
        }
        let raw = self.vec_addr_taken(b, s.place, rv);
        if self.simd_on && self.emit_vec_mem_planned(o, c, &sp, n, bt, &d, raw) {
            o.push_str("  }\n");
            self.sput(d);
            return ok;
        }
        let a = sp[0].as_str();
        let x = sp[1].as_str();
        let lp = "  for (uint32_t __sc_i = 0; __sc_i < ";
        if op.rule == ir::SR_INDEX || op.rule == ir::SR_RT_INDEX || op.rule == ir::SR_MASKED || op.rule == ir::SR_MLOAD || op.rule == ir::SR_WIDEN_HALF || op.rule == ir::SR_DOT4 {
            if c != ir::SIMD_SWIZZLE_OOB && c != ir::SIMD_SWIZZLE2_OOB {
                o.push_str("  ");
                ok = self.ty_c(b.module, rv.target, " __sc_r;\n", o);
            }
        }
        switch op.rule {
            ir::SR_INDEX => {
                if rv.item.node == ir::IR_NONE {
                    self.sput(d);
                    return self.fail("vector index list");
                }
                if rn <= 16 {
                    // One assignment per lane, in index order.
                    for i in 0..rn as u64 {
                        let k = ir::aux_lane(b, rv.item.node, i) as i64;
                        o.format_into("  __sc_r.l[{}] = {}.l[{}];\n", i, pick(k < n, a, x), pick(k < n, k, k - n));
                    }
                } else {
                    o.format_into("  static const uint8_t __sc_x[{}] = {{", rn);
                    for i in 0..rn as u64 {
                        o.format_into("{}{}", mbe::if_s(i == 0, "", ", "), ir::aux_lane(b, rv.item.node, i));
                    }
                    o.format_into("}};\n{}{}; __sc_i++) __sc_r.l[__sc_i] = ", lp, rn);
                    if rv.b == 1 {
                        o.format_into("{}.l[__sc_x[__sc_i]];\n", a);
                    } else {
                        o.format_into(
                            "__sc_x[__sc_i] < {} ? {}.l[__sc_x[__sc_i]] : {}.l[__sc_x[__sc_i] - {}];\n",
                            n,
                            a,
                            x,
                            n,
                        );
                    }
                }
            },
            ir::SR_RT_INDEX => {
                let swz2 = c == ir::SIMD_SWIZZLE2_ZERO || c == ir::SIMD_SWIZZLE2_OOB;
                let y = sp[2].as_str();
                let ix = pick(swz2, y, x);
                let lim = pick(swz2, 2 * n, n);
                if c == ir::SIMD_SWIZZLE_OOB || c == ir::SIMD_SWIZZLE2_OOB {
                    o.format_into(
                        "  uint64_t __sc_m = 0;\n{}{}; __sc_i++) __sc_m |= (uint64_t)({}.l[__sc_i] >= {}) << __sc_i;\n",
                        lp,
                        rn,
                        ix,
                        lim,
                    );
                    o.format_into("  {} = __sc_m;\n", d.as_str());
                    o.push_str("  }\n");
                    self.sput(d);
                    return ok;
                }
                if swz2 {
                    o.format_into(
                        "{}{}; __sc_i++) __sc_r.l[__sc_i] = {}.l[__sc_i] < {} ? {}.l[{}.l[__sc_i]] : {}.l[__sc_i] < {} ? {}.l[{}.l[__sc_i] - {}] : 0;\n",
                        lp,
                        rn,
                        ix,
                        n,
                        a,
                        ix,
                        ix,
                        lim,
                        x,
                        ix,
                        n,
                    );
                } else {
                    o.format_into(
                        "{}{}; __sc_i++) __sc_r.l[__sc_i] = {}.l[__sc_i] < {} ? {}.l[{}.l[__sc_i]] : 0;\n",
                        lp,
                        rn,
                        x,
                        n,
                        a,
                        x,
                    );
                }
            },
            ir::SR_MASKED => {
                // compress: the active lanes from position 0 over `fill`; expand: each active lane takes
                // the next packed lane.
                let f = sp[2].as_str();
                o.push_str("  uint32_t __sc_k = 0;\n");
                if c == ir::SIMD_COMPRESS {
                    o.format_into(
                        "  __sc_r = {};\n{}{}; __sc_i++) if (({} >> __sc_i) & 1) __sc_r.l[__sc_k++] = {}.l[__sc_i];\n",
                        f,
                        lp,
                        n,
                        a,
                        x,
                    );
                } else {
                    o.format_into(
                        "{}{}; __sc_i++) __sc_r.l[__sc_i] = (({} >> __sc_i) & 1) ? {}.l[__sc_k++] : {}.l[__sc_i];\n",
                        lp,
                        n,
                        a,
                        x,
                        f,
                    );
                }
            },
            ir::SR_WIDEN_HALF => {
                let ut = if rbt == BuiltinType::BT_I16 || rbt == BuiltinType::BT_U16 {
                    "uint16_t"
                } else if rbt == BuiltinType::BT_I32 || rbt == BuiltinType::BT_U32 {
                    "uint32_t"
                } else {
                    "uint64_t"
                };
                let wt = if rbt == BuiltinType::BT_I16 {
                    "int16_t"
                } else if rbt == BuiltinType::BT_I32 {
                    "int32_t"
                } else if rbt == BuiltinType::BT_I64 {
                    "int64_t"
                } else {
                    ut
                };
                if c == ir::SIMD_WIDEN_ADD_LO || c == ir::SIMD_WIDEN_ADD_HI {
                    let off = pick(c == ir::SIMD_WIDEN_ADD_HI, rn, 0i64);
                    o.format_into(
                        "{}{}; __sc_i++) __sc_r.l[__sc_i] = ({})(({})({}){}.l[{} + __sc_i] + ({})({}){}.l[{} + __sc_i]);\n",
                        lp,
                        rn,
                        wt,
                        ut,
                        wt,
                        a,
                        off,
                        ut,
                        wt,
                        x,
                        off,
                    );
                } else if c == ir::SIMD_WIDEN_MUL_LO || c == ir::SIMD_WIDEN_MUL_HI {
                    let off = pick(c == ir::SIMD_WIDEN_MUL_HI, rn, 0i64);
                    o.format_into(
                        "{}{}; __sc_i++) __sc_r.l[__sc_i] = ({})(({})({}){}.l[{} + __sc_i] * ({})({}){}.l[{} + __sc_i]);\n",
                        lp,
                        rn,
                        wt,
                        ut,
                        wt,
                        a,
                        off,
                        ut,
                        wt,
                        x,
                        off,
                    );
                } else if c == ir::SIMD_PAIRWISE_ADD_WIDEN {
                    o.format_into(
                        "{}{}; __sc_i++) __sc_r.l[__sc_i] = ({})(({})({}){}.l[2 * __sc_i] + ({})({}){}.l[2 * __sc_i + 1]);\n",
                        lp,
                        rn,
                        wt,
                        ut,
                        wt,
                        a,
                        ut,
                        wt,
                        a,
                    );
                } else {
                    o.format_into(
                        "{}{}; __sc_i++) __sc_r.l[__sc_i] = ({})(({})({}){}.l[2 * __sc_i] * ({})({}){}.l[2 * __sc_i] + ({})({}){}.l[2 * __sc_i + 1] * ({})({}){}.l[2 * __sc_i + 1]);\n",
                        lp,
                        rn,
                        wt,
                        ut,
                        wt,
                        a,
                        ut,
                        wt,
                        x,
                        ut,
                        wt,
                        a,
                        ut,
                        wt,
                        x,
                    );
                }
            },
            ir::SR_DOT4 => {
                let y = sp[2].as_str();
                o.format_into(
                    "{}{}; __sc_i++) {{ uint32_t __sc_s = (uint32_t){}.l[__sc_i]; for (uint32_t __sc_k = 0; __sc_k < 4; __sc_k++) __sc_s += (uint32_t)((int32_t){}.l[4 * __sc_i + __sc_k] * (int32_t){}.l[4 * __sc_i + __sc_k]); __sc_r.l[__sc_i] = (int32_t)__sc_s; }}\n",
                    lp,
                    rn,
                    a,
                    x,
                    y,
                );
            },
            ir::SR_REDUCE | ir::SR_DOT => {
                ok = ok && self.emit_vec_reduce(o, c, &sp, n, bt, rbt, &d);
                o.push_str("  }\n");
                self.sput(d);
                return ok;
            },
            _ => {
                // A gather's or scatter's index check through the comparison entries, then its entry
                // (an indexed load or store of the active lanes) after it.
                let mut checked = false;
                if self.simd_on && (c == ir::SIMD_GATHER || c == ir::SIMD_SCATTER || c == ir::SIMD_GATHER_UNCHECKED) {
                    let mut xn: i64 = 0;
                    let mut ib = BuiltinType::BT_VOID;
                    let _ = self.vec_ty(b, b.operand(b.oper_arg((rv.a + 1) as usize)).ty, &mut xn, &mut ib);
                    let m = sp[(op.arity - 2) as usize].as_str();
                    let unchecked = c == ir::SIMD_GATHER_UNCHECKED;
                    checked = unchecked || self.index_check_planned(o, &sp[0], &sp[1], m, n, ib);
                    let ge = self.ventry_whole(
                        ir::OP_SIMD + pick(unchecked, ir::SIMD_GATHER, c) as u32,
                        bt,
                        ib,
                        n as u64,
                    );
                    if ge >= 0 {
                        if !checked {
                            index_bits(o, n, m, &sp[1], &sp[0]);
                        }
                        let mut call = String::new();
                        self.entry_name(ge as u32, &mut call);
                        call.format_into("({}.ptr, {}, (", sp[0].as_str(), sp[1].as_str());
                        ok = self.entry_ty(ge as u32, 2, "", &mut call) && ok;
                        call.format_into("){}, {})", m, sp[3].as_str());
                        if c != ir::SIMD_SCATTER {
                            o.format_into("  {} = {};\n", d.as_str(), call.as_str());
                        } else {
                            o.format_into("  {};\n", call.as_str());
                        }
                        o.push_str("  }\n");
                        self.sput(d);
                        return ok;
                    }
                }
                // 2: the AVX-512 form wrote the whole store; 1: the chunk form opened the lane loop's
                // `else`.
                let mut cs: u8 = 0;
                if c == ir::SIMD_COMPRESS_STORE && self.simd_on {
                    cs = self.compress_store_planned(o, &sp, n, bt, &mut ok);
                }
                if cs != 2 {
                    let xl = self.gather_index_lane(b, s.rvalue);
                    self.emit_vec_mem(o, c, &sp, n, cs == 1 || checked, &xl);
                }
            },
        }
        if op.rule != ir::SR_MSTORE || c == ir::SIMD_COMPRESS_STORE {
            o.format_into("  {} = {};\n", d.as_str(), mbe::if_s(c == ir::SIMD_COMPRESS_STORE, "__sc_c", "__sc_r"));
        }
        o.push_str("  }\n");
        self.sput(d);
        return ok;
    }

    // The reductions and `dot` of `emit_vec_ops` over the `n` lanes of `bt` of `sp[0]` (and `sp[1]`),
    // the result (of builtin `rbt`) stored to `d`: the left-to-right fold, the halving tree, the lowest
    // extreme lane, or the exact-result test, each the interpreter's sequence (`Interp::vec_reduce`).
    fn emit_vec_reduce(
        self: &mut Self,
        o: &mut String,
        c: u8,
        sp: &[String; 4],
        n: i64,
        bt: BuiltinType,
        rbt: BuiltinType,
        d: str,
    ) bool {
        let v = sp[0].as_str();
        let fl = bt == BuiltinType::BT_F32 || bt == BuiltinType::BT_F64;
        let sg = int_signed(bt);
        let w = self.int_bits(bt);
        let t = lane_c(bt);
        let p = mbe::if_s(w <= 32, "uint32_t", "uint64_t");
        let lp = "  for (uint32_t __sc_i = ";
        if c == ir::SIMD_REDUCE_ADD_OVF {
            // The exact sum in 128 bits, `__sc_hi`:`__sc_lo`, against the lane type's range.
            o.format_into(
                "  uint64_t __sc_lo = 0; int64_t __sc_hi = 0;\n{}0; __sc_i < {}; __sc_i++) {{ {} __sc_y = {}.l[__sc_i]; uint64_t __sc_s = __sc_lo + (uint64_t)__sc_y; __sc_hi += ",
                lp,
                n,
                t,
                v,
            );
            o.push_str(mbe::if_s(sg, "(__sc_y < 0 ? -1 : 0) + ", ""));
            o.push_str("(__sc_s < __sc_lo); __sc_lo = __sc_s; }\n");
            if sg {
                o.format_into(
                    "  {} = !(__sc_hi == ((int64_t)__sc_lo >> 63) && (int64_t)__sc_lo >= {} && (int64_t)__sc_lo <= {});\n",
                    d,
                    lane_limit(bt, false),
                    lane_limit(bt, true),
                );
            } else {
                o.format_into("  {} = !(__sc_hi == 0 && __sc_lo <= {});\n", d, lane_limit(bt, true));
            }
            return true;
        }
        if c == ir::SIMD_REDUCE_MUL_OVF {
            // A zero lane makes the product zero; otherwise its magnitude only grows, so one past 64
            // bits never fits.
            o.format_into(
                "  uint64_t __sc_p = 1; int __sc_ng = 0, __sc_ov = 0, __sc_z = 0;\n{}0; __sc_i < {}; __sc_i++) {{ {} __sc_y = {}.l[__sc_i]; ",
                lp,
                n,
                t,
                v,
            );
            if sg {
                o.push_str(
                    "uint64_t __sc_g = __sc_y < 0 ? 0 - (uint64_t)__sc_y : (uint64_t)__sc_y; __sc_ng ^= __sc_y < 0; ",
                );
            } else {
                o.push_str("uint64_t __sc_g = __sc_y; ");
            }
            o.push_str("__sc_z |= __sc_g == 0; __sc_ov |= __builtin_mul_overflow(__sc_p, __sc_g, &__sc_p); }\n");
            if sg {
                o.format_into("  {} = !__sc_z && (__sc_ov || __sc_p > ((uint64_t)1 << {}) - !__sc_ng);\n", d, w - 1);
            } else {
                o.format_into("  {} = !__sc_z && (__sc_ov || __sc_p > {});\n", d, lane_limit(bt, true));
            }
            return true;
        }
        if c >= ir::SIMD_ARG_MIN && c <= ir::SIMD_ARG_MAX_NUM {
            // The lowest lane that beats every lane before it; a NaN lane never does, -0.0 is below +0.0.
            let min = c == ir::SIMD_ARG_MIN || c == ir::SIMD_ARG_MIN_NUM;
            o.format_into(
                "  size_t __sc_b = {};\n{}0; __sc_i < {}; __sc_i++) {{ {} __sc_y = {}.l[__sc_i]; ",
                n,
                lp,
                n,
                t,
                v,
            );
            o.push_str(mbe::if_s(fl, "if (__sc_y != __sc_y) continue; ", ""));
            o.format_into("if (__sc_b == {} || __sc_y {} {}.l[__sc_b]", n, mbe::if_s(min, "<", ">"), v);
            if fl {
                o.format_into(
                    " || (__sc_y == {}.l[__sc_b] && {}signbit(__sc_y) && {}signbit({}.l[__sc_b]))",
                    v,
                    mbe::if_s(min, "", "!"),
                    mbe::if_s(min, "!", ""),
                    v,
                );
            }
            o.format_into(") __sc_b = __sc_i; }}\n  {} = __sc_b;\n", d);
            return true;
        }
        if c == ir::SIMD_REDUCE_ADD_TREE || c == ir::SIMD_REDUCE_MUL_TREE || c == ir::SIMD_APPROX_REDUCE_ADD || c == ir::SIMD_APPROX_REDUCE_MUL {
            // Halves: lane i of the lower half with lane i of the upper, until one lane.
            let opc = mbe::if_s(c == ir::SIMD_REDUCE_ADD_TREE || c == ir::SIMD_APPROX_REDUCE_ADD, "+", "*");
            o.format_into(
                "  {} __sc_t[{}];\n{}0; __sc_i < {}; __sc_i++) __sc_t[__sc_i] = {}.l[__sc_i];\n",
                t,
                n,
                lp,
                n,
                v,
            );
            o.format_into(
                "  for (uint32_t __sc_h = {}; __sc_h != 0; __sc_h /= 2) for (uint32_t __sc_i = 0; __sc_i < __sc_h; __sc_i++) __sc_t[__sc_i] = __sc_t[__sc_i] {} __sc_t[__sc_i + __sc_h];\n",
                n / 2,
                opc,
            );
            o.format_into("  {} = __sc_t[0];\n", d);
            return true;
        }
        if c == ir::SIMD_APPROX_REDUCE_MIN || c == ir::SIMD_APPROX_REDUCE_MAX {
            let cmp = mbe::if_s(c == ir::SIMD_APPROX_REDUCE_MIN, "<", ">");
            o.format_into(
                "  {} __sc_t[{}];\n{}0; __sc_i < {}; __sc_i++) __sc_t[__sc_i] = {}.l[__sc_i];\n",
                t,
                n,
                lp,
                n,
                v,
            );
            o.format_into(
                "  for (uint32_t __sc_h = {}; __sc_h != 0; __sc_h /= 2) for (uint32_t __sc_i = 0; __sc_i < __sc_h; __sc_i++) {{ {} __sc_a = __sc_t[__sc_i], __sc_b = __sc_t[__sc_i + __sc_h]; __sc_t[__sc_i] = __sc_a {} __sc_b ? __sc_a : __sc_b; }}\n",
                n / 2,
                t,
                cmp,
            );
            o.format_into("  {} = __sc_t[0];\n", d);
            return true;
        }
        if c == ir::SIMD_DOT {
            // Each product in the accumulator's type (wrapped, or rounded), then the sum in lane order.
            let at = lane_c(rbt);
            let u = v;
            let y = sp[1].as_str();
            if rbt == BuiltinType::BT_F32 || rbt == BuiltinType::BT_F64 {
                o.format_into(
                    "  {} __sc_x = -0.0;\n{}0; __sc_i < {}; __sc_i++) {{ {} __sc_p = ({}){}.l[__sc_i] * ({}){}.l[__sc_i]; __sc_x = __sc_x + __sc_p; }}\n",
                    at,
                    lp,
                    n,
                    at,
                    at,
                    u,
                    at,
                    y,
                );
            } else {
                let ap = mbe::if_s(self.int_bits(rbt) <= 32, "uint32_t", "uint64_t");
                o.format_into(
                    "  {} __sc_x = 0;\n{}0; __sc_i < {}; __sc_i++) __sc_x = __sc_x + ({})({}){}.l[__sc_i] * ({})({}){}.l[__sc_i];\n",
                    ap,
                    lp,
                    n,
                    ap,
                    at,
                    u,
                    ap,
                    at,
                    y,
                );
                o.format_into("  {} = ({})__sc_x;\n", d, at);
                return true;
            }
            o.format_into("  {} = __sc_x;\n", d);
            return true;
        }
        if fl && c <= ir::SIMD_REDUCE_MUL_ORD {
            let add = c == ir::SIMD_REDUCE_ADD_ORD;
            o.format_into(
                "  {} __sc_x = {};\n{}0; __sc_i < {}; __sc_i++) __sc_x = __sc_x {} {}.l[__sc_i];\n",
                t,
                mbe::if_s(add, "-0.0", "1.0"),
                lp,
                n,
                mbe::if_s(add, "+", "*"),
                v,
            );
        } else if fl {
            // The lane rule on (accumulator, lane): the kept operand itself.
            let lc = if c == ir::SIMD_REDUCE_MIN_NUM {
                ir::SIMD_MIN
            } else if c == ir::SIMD_REDUCE_MAX_NUM {
                ir::SIMD_MAX
            } else if c == ir::SIMD_REDUCE_MINIMUM {
                ir::SIMD_MINIMUM
            } else {
                ir::SIMD_MAXIMUM
            };
            let st = String::from_str(vec_simd_tpl(lc, bt, bt)).replace("$d", "__sc_x").replace("$a", "__sc_x").replace(
                "$b",
                "__sc_y",
            );
            o.format_into(
                "  {} __sc_x = {}.l[0];\n{}1; __sc_i < {}; __sc_i++) {{ {} __sc_y = {}.l[__sc_i]; {} }}\n",
                t,
                v,
                lp,
                n,
                t,
                v,
                st.as_str(),
            );
        } else if c == ir::SIMD_REDUCE_ADD || c == ir::SIMD_REDUCE_MUL {
            o.format_into(
                "  {} __sc_x = ({}){}.l[0];\n{}1; __sc_i < {}; __sc_i++) __sc_x = __sc_x {} ({}){}.l[__sc_i];\n",
                p,
                p,
                v,
                lp,
                n,
                mbe::if_s(c == ir::SIMD_REDUCE_ADD, "+", "*"),
                p,
                v,
            );
            o.format_into("  {} = ({})__sc_x;\n", d, t);
            return true;
        } else {
            let e = if c == ir::SIMD_REDUCE_MIN {
                "__sc_y < __sc_x ? __sc_y : __sc_x"
            } else if c == ir::SIMD_REDUCE_MAX {
                "__sc_y > __sc_x ? __sc_y : __sc_x"
            } else if c == ir::SIMD_REDUCE_AND {
                "__sc_x & __sc_y"
            } else if c == ir::SIMD_REDUCE_OR {
                "__sc_x | __sc_y"
            } else {
                "__sc_x ^ __sc_y"
            };
            o.format_into(
                "  {} __sc_x = {}.l[0];\n{}1; __sc_i < {}; __sc_i++) {{ {} __sc_y = {}.l[__sc_i]; __sc_x = ({})({}); }}\n",
                t,
                v,
                lp,
                n,
                t,
                v,
                t,
                e,
            );
        }
        o.format_into("  {} = __sc_x;\n", d);
        return true;
    }

    // The index check of a gather or scatter of slice `s` by index vector `x` (`n` lanes of `ib`) with
    // active lanes `m`: whether any index exceeds `len - 1` (at most the lane type's largest value),
    // through the comparison, `|` and `any` entries; only then the bits of the active failing lanes
    // and the trap (`index_bits`). False when the planner has no entry (nothing written).
    fn index_check_planned(self: &mut Self, o: &mut String, s: str, x: str, m: str, n: i64, ib: BuiltinType) bool {
        let mut vp = vplan_none();
        vp.pl = self.vplan(ir::OP_CMP_LANES + (ir::SIMD_CMP_GT - ir::SIMD_CMP_EQ) as u32, ib, ib, n);
        let cl = vp.pl.chunk_lanes;
        vp.cadd = pick(vp.pl.chunks > 1, self.ventry(ir::OP_OR, ib, ib, cl), -1);
        vp.cred = self.ventry(ir::OP_ANY_LANES, ib, BuiltinType::BT_BOOL, cl);
        if vp.pl.form == sp::PF_SCALAR || vp.cred < 0 || vp.pl.chunks > 1 && vp.cadd < 0 {
            return false;
        }
        vp.res = VR_FOLD;
        vp.kinds = [VK_VEC, VK_VEC, VK_VEC];
        let max = pick(ib == BuiltinType::BT_U32, "0xFFFFFFFFu", "~0ULL");
        o.format_into(
            "  __typeof__({}) __sc_lim;\n  for (uint32_t __sc_i = 0; __sc_i < {}; __sc_i++) __sc_lim.l[__sc_i] = {}.len - 1 > {} ? {} : {}.len - 1;\n  bool __sc_a;\n",
            x,
            n,
            s,
            max,
            max,
            s,
        );
        let xsp: [String; 3] = [String::from_str(x), String::from_str("__sc_lim"), String::new()];
        let ok = self.emit_planned(o, &vp, &xsp, 2, "__sc_a");
        // Some lane, active or not, is past the end (or the slice is empty): the active ones' bits.
        o.format_into("  if (__sc_a || {}.len == 0) {{\n", s);
        index_bits(o, n, m, x, s);
        o.push_str("  }\n");
        return ok;
    }

    // `compress_store(s, st, m, v)` over `n` lanes of `bt` in chunks of 16 or 8 bytes of at most 8 lanes,
    // through the `SwizzleOrZero` entry and the `u8` `Load` and `Store` entries of their bytes: after
    // the range check, when the slice holds a chunk past the written elements, each chunk's active
    // lanes are moved to its front by a table of byte indexes (one row per mask) and the whole chunk
    // is stored at the next free element; a chunk's tail is overwritten by the next chunk, and the
    // last one's is restored from the elements read first (`s` is borrowed alone): writes the opening
    // of the `else` that `emit_vec_mem`'s lane loop closes, and gives 1. With `Compress` and
    // `StoreMasked` entries (AVX-512), the active lanes compressed into a register and its first
    // `count` lanes stored, the whole operation: 2. With neither, nothing: 0. A failed entry type
    // clears `ok`.
    fn compress_store_planned(self: &mut Self, o: &mut String, sp: &[String; 4], n: i64, bt: BuiltinType, ok: &mut bool) u8 {
        let (s, st, m, v) = (sp[0].as_str(), sp[1].as_str(), sp[2].as_str(), sp[3].as_str());
        // It writes exactly the elements it moves.
        let ce = self.ventry_whole(ir::OP_SIMD + ir::SIMD_COMPRESS as u32, bt, bt, n as u64);
        let me = self.ventry_whole(ir::OP_SIMD + ir::SIMD_STORE_MASKED as u32, bt, BuiltinType::BT_VOID, n as u64);
        if ce >= 0 && me >= 0 {
            o.format_into(
                "  uint64_t __sc_c = (uint64_t)__builtin_popcountll({});\n  (void)__sc_bounds_vec({}, {}.len, __sc_c);\n  ",
                m,
                st,
                s,
            );
            self.entry_name(me as u32, o);
            o.format_into("({}.ptr + {}, (", s, st);
            *ok = self.entry_ty(me as u32, 1, "", o) && *ok;
            o.push_str(")(__sc_c ? ~0ULL >> (64 - __sc_c) : 0), ");
            self.entry_name(ce as u32, o);
            o.push_str("((");
            *ok = self.entry_ty(ce as u32, 0, "", o) && *ok;
            o.format_into("){}, {}, {}));\n", m, v, v);
            return 2;
        }
        let lb = lane_bytes(bt);
        let mut cb: u64 = pick(n as u64 * lb >= 16, 16u64, 8u64);
        let mut e = self.ventry(ir::OP_SIMD + ir::SIMD_SWIZZLE_ZERO as u32, BuiltinType::BT_U8, BuiltinType::BT_U8, cb);
        if e < 0 && cb == 16 {
            cb = 8;
            e = self.ventry(ir::OP_SIMD + ir::SIMD_SWIZZLE_ZERO as u32, BuiltinType::BT_U8, BuiltinType::BT_U8, cb);
        }
        let cl = cb / lb;
        // The bytes move through the `u8` load and store entries.
        let ld = self.ventry(ir::OP_SIMD + ir::SIMD_LOAD as u32, BuiltinType::BT_U8, BuiltinType::BT_U8, cb);
        let sv = self.ventry(ir::OP_SIMD + ir::SIMD_STORE as u32, BuiltinType::BT_U8, BuiltinType::BT_VOID, cb);
        if e < 0 || ld < 0 || sv < 0 || cl > 8 || cl < 2 || n as u64 % cl != 0 {
            return 0;
        }
        o.format_into(
            "  uint64_t __sc_c = (uint64_t)__builtin_popcountll({}), __sc_k = 0;\n  (void)__sc_bounds_vec({}, {}.len, __sc_c);\n",
            m,
            st,
            s,
        );
        // Row `r`: the bytes of the lanes of mask `r` in order, then the others (overwritten later).
        o.format_into("  static const uint8_t __sc_ct[{}][{}] = {{", 1u64 << cl, cb);
        for r in 0..1u64 << cl {
            o.push_str(pick(r == 0, "{", ", {"));
            let mut w: u64 = 0;
            for pass in 0..2u64 {
                for i in 0..cl {
                    if (r >> i & 1) == 1 - pass {
                        for j in 0..lb {
                            o.format_into("{}{}", pick(w == 0, "", ", "), i * lb + j);
                            w += 1;
                        }
                    }
                }
            }
            o.push_str("}");
        }
        // Each mask's lane count (one load, not a population count's four instructions).
        o.format_into("}};\n  static const uint8_t __sc_cn[{}] = {{", 1u64 << cl);
        for r in 0..1u64 << cl {
            o.format_into("{}{}", pick(r == 0, "", ", "), r.count_ones());
        }
        o.format_into("}};\n  if ({}.len - {} - __sc_c >= {}u) {{\n  ", s, st, cl);
        *ok = self.entry_ty(e as u32, 0, "__sc_o", o) && *ok;
        let (mut lds, mut sts, mut swz) = (String::new(), String::new(), String::new());
        self.entry_name(ld as u32, &mut lds);
        self.entry_name(sv as u32, &mut sts);
        self.entry_name(e as u32, &mut swz);
        let bits = (1u64 << cl) - 1;
        o.format_into(" = {}((const uint8_t *)({}.ptr + {} + __sc_c));\n", lds.as_str(), s, st);
        for j in 0..n as u64 / cl {
            o.format_into(
                "  {}((uint8_t *)({}.ptr + {} + __sc_k), {}({}((const uint8_t *)&{} + {}), {}(__sc_ct[{} >> {} & {}u])));\n  __sc_k += __sc_cn[{} >> {} & {}u];\n",
                sts.as_str(),
                s,
                st,
                swz.as_str(),
                lds.as_str(),
                v,
                j * cb,
                lds.as_str(),
                m,
                j * cl,
                bits,
                m,
                j * cl,
                bits,
            );
        }
        o.format_into("  {}((uint8_t *)({}.ptr + {} + __sc_c), __sc_o);\n  }} else {{\n", sts.as_str(), s, st);
        return 1;
    }

    // A contiguous masked load or store of `emit_vec_ops` (`load_or`, `load_masked`, `store_masked` and
    // their pointer forms; operands `sp`, bound once) over `n` lanes of `bt` through the `LoadMasked` or
    // `StoreMasked` entry: the range checks of the active lanes first, as the lane loop does them,
    // then the entry with the elements' address, the active lanes and the fallback or the stored
    // vector; the result in `d`. `load_or`'s active lanes are those inside the slice. False when the
    // planner chose the loop (nothing written).
    fn emit_vec_mem_planned(
        self: &mut Self,
        o: &mut String,
        c: u8,
        sp: &[String; 4],
        n: i64,
        bt: BuiltinType,
        d: str,
        raw: bool,
    ) bool {
        let ptr = c == ir::SIMD_LOAD_MASKED_PTR || c == ir::SIMD_STORE_MASKED_PTR;
        let store = c == ir::SIMD_STORE_MASKED || c == ir::SIMD_STORE_MASKED_PTR;
        if !ptr && c != ir::SIMD_LOAD_OR && c != ir::SIMD_LOAD_MASKED && !store {
            return false;
        }
        let mut vp = vplan_none();
        vp.pl = self.vplan(
            ir::OP_SIMD + pick(store, ir::SIMD_STORE_MASKED, ir::SIMD_LOAD_MASKED) as u32,
            bt,
            pick(store, BuiltinType::BT_VOID, bt),
            n,
        );
        if vp.pl.form == sp::PF_SCALAR {
            return false;
        }
        vp.kinds = [VK_PTR, VK_MASK, VK_VEC];
        vp.res = pick(store, VR_UNIT, VR_VEC);
        let mut psp: [String; 3] = [String::new(), String::new(), String::new()];
        if ptr {
            psp[0].push_string(&sp[0]);
            psp[1].push_string(&sp[1]);
            psp[2].push_string(&sp[2]);
            vp.raw = raw;
            return self.emit_planned(o, &vp, &psp, 3, d);
        }
        let s = sp[0].as_str();
        let st = sp[1].as_str();
        // The start only where the slice holds it: no lane is active past the end.
        psp[0].format_into("{}.ptr + ({} <= {}.len ? {} : 0)", s, st, s, st);
        if c != ir::SIMD_LOAD_OR {
            let m = sp[2].as_str();
            range_bits(o, m, st, s, n);
            psp[1].push_str(m);
            psp[2].push_string(&sp[3]);
            return self.emit_planned(o, &vp, &psp, 3, d);
        }
        psp[1].push_str("__sc_mk");
        psp[2].push_string(&sp[2]);
        // `load_or` with every lane inside the slice, the usual case, is a plain load (`len >= n` is
        // loop-invariant); else the lanes inside the slice are the active ones.
        let mut lp = vplan_none();
        lp.pl = self.vplan(ir::OP_SIMD + ir::SIMD_LOAD as u32, bt, bt, n);
        lp.kinds[0] = VK_PTR;
        let mut ok = true;
        if lp.pl.form != sp::PF_SCALAR {
            let lsp: [String; 3] = [format("{}.ptr + {}", s, st), String::new(), String::new()];
            o.format_into("  if (__builtin_expect({}.len >= {}u && {} <= {}.len - {}u, 1)) {{\n", s, n, st, s, n);
            ok = self.emit_planned(o, &lp, &lsp, 1, d);
            o.push_str("  } else {\n");
        }
        o.format_into(
            "  uint64_t __sc_mk = {} >= {}.len ? 0 : {}.len - {} >= {}u ? {}u : ~0ULL >> (64 - ({}.len - {}));\n",
            st,
            s,
            s,
            st,
            n,
            ~0u64 >> (64 - n) as u64,
            s,
            st,
        );
        ok = self.emit_planned(o, &vp, &psp, 3, d) && ok;
        if lp.pl.form != sp::PF_SCALAR {
            o.push_str("  }\n");
        }
        return ok;
    }

    // The masked and gather memory forms of `emit_vec_ops` (`ir::SR_MLOAD`, `ir::SR_MSTORE`) over `n`
    // lanes: operand spellings `sp` (the slice, pointer or pointer array first), the result in
    // `__sc_r` for a load. `checked`: a planned form wrote a gather's or scatter's index check
    // (`index_check_planned`), or a `compress_store`'s range check and the `else` this lane loop
    // closes (`compress_store_planned`).
    fn emit_vec_mem(self: &mut Self, o: &mut String, c: u8, sp: &[String; 4], n: i64, checked: bool, xl: str) {
        let op = ir::simd_op(c);
        let s = sp[0].as_str();
        let st = sp[1].as_str();
        let m = sp[(op.arity - 2) as usize].as_str();
        let v = sp[(op.arity - 1) as usize].as_str();
        let store = op.rule == ir::SR_MSTORE;
        let gat = c == ir::SIMD_GATHER || c == ir::SIMD_SCATTER || c == ir::SIMD_GATHER_UNCHECKED;
        let lp = "  for (uint32_t __sc_i = 0; __sc_i < ";
        if c == ir::SIMD_COMPRESS_STORE {
            if !checked {
                o.format_into(
                    "  uint64_t __sc_c = (uint64_t)__builtin_popcountll({}), __sc_k = 0;\n  (void)__sc_bounds_vec({}, {}.len, __sc_c);\n",
                    m,
                    st,
                    s,
                );
            }
            o.format_into(
                "{}{}; __sc_i++) if (({} >> __sc_i) & 1) {}.ptr[{} + __sc_k++] = {}.l[__sc_i];\n",
                lp,
                n,
                m,
                s,
                st,
                v,
            );
            if checked {
                o.push_str("  }\n");
            }
            return;
        }
        // The element of lane i.
        let mut e = String::new();
        if c == ir::SIMD_GATHER_PTR || c == ir::SIMD_SCATTER_PTR {
            e.format_into("*{}[__sc_i]", s);
        } else if c >= ir::SIMD_GATHER_PTR {
            e.format_into("{}[__sc_i]", s);
        } else if gat && xl.len() != 0 {
            e.format_into("{}.ptr[{}]", s, xl);
        } else if gat {
            e.format_into("{}.ptr[{}.l[__sc_i]]", s, st);
        } else {
            e.format_into("{}.ptr[{} + __sc_i]", s, st);
        }
        if c == ir::SIMD_LOAD_OR {
            o.format_into(
                "{}{}; __sc_i++) __sc_r.l[__sc_i] = {} <= {}.len && __sc_i < {}.len - {} ? {} : {}.l[__sc_i];\n",
                lp,
                n,
                st,
                s,
                s,
                st,
                e.as_str(),
                v,
            );
            return;
        }
        if c < ir::SIMD_GATHER_PTR && !checked && c != ir::SIMD_GATHER_UNCHECKED {
            // Every active lane's check before any access; one trap, at the lowest failing lane.
            if gat {
                index_bits(o, n, m, st, s);
            } else {
                range_bits(o, m, st, s, n);
            }
        }
        if store {
            o.format_into("{}{}; __sc_i++) if (({} >> __sc_i) & 1) {} = {}.l[__sc_i];\n", lp, n, m, e.as_str(), v);
        } else {
            o.format_into(
                "{}{}; __sc_i++) __sc_r.l[__sc_i] = (({} >> __sc_i) & 1) ? {} : {}.l[__sc_i];\n",
                lp,
                n,
                m,
                e.as_str(),
                v,
            );
        }
    }

    // The lane loop of `emit_vec_store`: operand spellings `sp` (`lanes`: a vector, read per lane),
    // `n` lanes of builtin `bt` (operand 0's, or the result's for `iota`), result lanes `rbt`, result
    // type `rt`. A trapping operation writes a scratch result and ORs each lane's failure into a flag,
    // a form the C compiler vectorizes; only when a flag is set does a second loop collect the failing
    // lanes' bits, from the unchanged operands, for `__sc_panic_lane`.
    fn emit_vec_lanes(
        self: &mut Self,
        o: &mut String,
        b: &ir::CoreBody,
        place: ir::PlaceId,
        rv: &ir::Rvalue,
        c: u8,
        ops: &[u32; 3],
        d: &String,
        sp: &[String; 3],
        lanes: &[bool; 3],
        n: i64,
        bt: BuiltinType,
        rbt: BuiltinType,
        pre: str,
        fz: &[bool; 3],
    ) bool {
        assert(n > 0);
        let t = if rv.kind == ir::RV_SIMD {
            mbe::if_s(c == ir::SIMD_CAST_CHANGED, vec_changed_tpl(bt, rbt), vec_simd_tpl(c, bt, rbt))
        } else if rv.kind == ir::RV_CAST {
            vec_cast_tpl(bt, rbt)
        } else {
            vec_op_tpl(rv.kind == ir::RV_UNARY, pick(rv.kind == ir::RV_UNARY, rv.b as u8, rv.c), bt)
        };
        if t.len() == 0 {
            return self.fail("vector operation");
        }
        // The trap: up to two failure kinds (`/` and `%`: a zero divisor, then MIN / -1).
        let tok = pick(rv.kind == ir::RV_UNARY, rv.b as u8, rv.c);
        let traps = t.contains("__sc_f0");
        let two = t.contains("__sc_f1");
        let mask = c != 255u8 && (ir::simd_op(c).rule == ir::SR_MASK || ir::simd_op(c).rule == ir::SR_CHANGED);
        // Through the planner: a lane-mask comparison writes temps named for its local, and a
        // `choose` of such a local reads them.
        let mut vp = vplan_none();
        let planned = self.simd_on && self.vec_plan_of(b, place, rv, c, ops, lanes, n, bt, rbt, &mut vp);
        let mut psp: [String; 3] = [sp[0].clone(), sp[1].clone(), sp[2].clone()];
        let mut pd = d.clone();
        let na: u32 = if rv.kind == ir::RV_SIMD {
            ir::simd_op(c).arity
        } else if rv.kind == ir::RV_BINARY {
            2
        } else {
            1
        };
        if planned && vp.res == VR_LANES {
            pd.clear();
            pd.format_into("__sc_ml{}", b.place(place).base);
        }
        if planned && vp.kinds[0] == VK_LANES {
            psp[0].clear();
            psp[0].format_into("__sc_ml{}", self.ml_src(b.place(b.operand(ops[0]).data).base));
        }
        if planned && !traps {
            let pok = self.emit_planned(o, &vp, &psp, na, &pd);
            return pok && (!vp.top || self.lf_bits(o, b, place));
        }
        if planned && rv.kind == ir::RV_BINARY && self.vec_checks_planned(o, &vp, &psp, rv, n, bt, &pd) {
            return true;
        }
        o.push_str("  {\n");
        if mask {
            o.push_str("  uint64_t __sc_m = 0;\n");
        }
        // A comparison that only `count` reads sums its lanes instead of packing their bits.
        let sum = mask && rv.kind == ir::RV_SIMD && c >= ir::SIMD_CMP_EQ && c <= ir::SIMD_CMP_GE && b.place(place).proj_len == 0 && self.count_kind(
            b,
            b.place(place).base,
        ) == CK_SUM;
        if sum {
            let st = String::from_str(t).replace("|= (uint64_t)", "+= (uint64_t)").replace(" << __sc_i", "");
            self.vec_loop(o, &st, d.as_str(), sp, lanes, n, bt, rbt, c, mask, pre, fz);
            o.format_into("  {} = __sc_m;\n  }}\n", d.as_str());
            return true;
        }
        if !traps {
            self.vec_loop(o, t, d.as_str(), sp, lanes, n, bt, rbt, c, mask, pre, fz);
            if mask {
                o.format_into("  {} = __sc_m;\n", d.as_str());
            }
            o.push_str("  }\n");
            return true;
        }
        o.push_str("  ");
        let ok = self.ty_c(b.module, rv.target, "", o);
        o.push_str(
            mbe::if_s(two, " __sc_r;\n  uint32_t __sc_f0 = 0, __sc_f1 = 0;\n", " __sc_r;\n  uint32_t __sc_f0 = 0;\n"),
        );
        let fast = String::from_str(t).replace("|= (uint64_t)", "|= ").replace(" << __sc_i", "");
        self.vec_loop(o, &fast, "__sc_r", sp, lanes, n, bt, rbt, c, mask, pre, fz);
        // `+ - *`, negation and `abs` trap where the build checks overflow (`__sc_lane_ovf`).
        let simd = rv.kind == ir::RV_SIMD;
        let ovf = simd && c == ir::SIMD_ABS || !simd && (tok == tt::TokenType::Plus as u8 || tok == tt::TokenType::Minus as u8 || tok == tt::TokenType::Star as u8);
        o.push_str(
            mbe::if_s(
                ovf,
                "  if (__sc_lane_ovf(__sc_f0)) {\n",
                mbe::if_s(two, "  if (__sc_f0 | __sc_f1) {\n", "  if (__sc_f0) {\n"),
            ),
        );
        o.push_str("  uint64_t __sc_g0 = 0, __sc_g1 = 0;\n");
        let cold = String::from_str(t).replace("__sc_f", "__sc_g");
        self.vec_loop(o, &cold, "__sc_r", sp, lanes, n, bt, rbt, c, mask, pre, fz);
        o.format_into(
            "  __sc_panic_lane(__sc_g0, __sc_g1, \"{}\", ",
            ir::lane_trap_msg(rv.kind, pick(simd, c, tok), false),
        );
        if two {
            o.format_into("\"{}\");\n  }}\n", ir::lane_trap_msg(rv.kind, pick(simd, c, tok), true));
        } else {
            o.push_str("0);\n  }\n");
        }
        if planned {
            // The checks passed: the entry of the wrapping twin computes the lanes.
            let pok = self.emit_planned(o, &vp, &psp, na, &pd);
            o.push_str("  }\n");
            return ok && pok;
        }
        o.format_into("  {} = __sc_r;\n  }}\n", d.as_str());
        return ok;
    }

    // ---- the lowering planner (`simd_plan`) ---------------------------------------------------------

    // How `op` over `n` lanes of `t`, with result lane or scalar type `r`, lowers under the build's
    // features; SC_SIMD_TRACE reports it when no single entry covers the lanes.
    fn vplan(self: &Self, op: u32, t: BuiltinType, r: BuiltinType, n: i64) sp::Plan {
        let pk = self.p();
        let pl = sp::plan(&pk.simd_table, self.fs, op, t, r, n as u64, pk.simd_width);
        if self.simd_trace && pl.form != sp::PF_NATIVE {
            let nm = ir::op_variant(op);
            eprintln(
                "simd: no native entry for {} on {}x{}: {}",
                nm.as_str(),
                bt_name(t),
                n,
                mbe::if_s(pl.form == sp::PF_SPLIT, "chunks", "the lane loop"),
            );
        }
        return pl;
    }

    // `vplan` without the trace: a probe for a preferred form.
    const fn vplan_quiet(self: &Self, op: u32, t: BuiltinType, r: BuiltinType, n: i64) sp::Plan {
        let pk = self.p();
        return sp::plan(&pk.simd_table, self.fs, op, t, r, n as u64, pk.simd_width);
    }

    // The table index of the entry for `op` over `n` lanes of `t` with result `r`, or -1.
    const fn ventry(self: &Self, op: u32, t: BuiltinType, r: BuiltinType, n: u64) i64 {
        return sp::find(&self.p().simd_table, self.fs, op, t, r, n, sp::max_bits(self.fs, self.p().simd_width));
    }

    // `ventry`, else past the preferred width: an operation that cannot split (a gather,
    // `compress_store`) takes the wider entry rather than the lane loop, as `simd_plan::plan` does.
    const fn ventry_whole(self: &Self, op: u32, t: BuiltinType, r: BuiltinType, n: u64) i64 {
        let e = self.ventry(op, t, r, n);
        return if e >= 0 {
            e
        } else {
            sp::find(&self.p().simd_table, self.fs, op, t, r, n, 512)
        };
    }

    // The C name of table entry `e`, `__sc_si_<symbol>`, recorded as a need of the current context:
    // the entry's definition header defines it (`static inline`, always inlined).
    fn entry_name(self: &mut Self, e: u32, out: &mut String) {
        let en = *self.p().simd_table.at(e as usize);
        let st = out.len();
        out.push_str("__sc_si_");
        let tg = self.mg.method_target(en.module, en.node);
        let _ = self.mg.fn_sym(en.module, en.node, tg, out);
        self.mg.need_name(fnv(out.as_str().slice(st, out.len())), true);
    }

    /// The symbol of the `@simd_impl` entry that computes lane-wise or reducing vector operation `rv` of
    /// `b` under the current features, into `out`, and in `chunks` the calls it takes: 1 for an entry of
    /// all the lanes (`simd_plan`'s PF_NATIVE), the plan's chunk count for a lane-wise operation the
    /// widest entry computes in chunks (PF_SPLIT). The native lowering calls it in place of its lane
    /// loop, as the C path does. False for an operation that traps (the lane loop checks its lanes
    /// first), a mask result, operands of other shapes, a split reduction, or the lane loop's plan.
    pub(package) fn lir_simd_entry(
        self: &mut Self,
        b: &ir::CoreBody,
        rv: &ir::Rvalue,
        out: &mut String,
        chunks: &mut u64,
    ) bool {
        let c = rv.c;
        if !self.simd_on || rv.kind != ir::RV_SIMD || rv.b == 0 {
            return false;
        }
        let rule = ir::simd_op(c).rule;
        let swz2 = c == ir::SIMD_SWIZZLE2_ZERO;
        let aswz = c == ir::SIMD_APPROX_SWIZZLE;
        let wh = rule == ir::SR_WIDEN_HALF;
        let d4 = rule == ir::SR_DOT4;
        if rule != ir::SR_VEC && rule != ir::SR_LANES && rule != ir::SR_REDUCE && !swz2 && !aswz && !wh && !d4 {
            return false;
        }
        let mut n: i64 = 0;
        let mut bt = BuiltinType::BT_VOID;
        let vk = pick(d4, 1u32, 0u32);
        if !self.vec_ty(b, b.operand(b.oper_arg((rv.a + vk) as usize)).ty, &mut n, &mut bt) {
            return false;
        }
        let mut r = bt;
        if aswz {
            if rv.b != 2 {
                return false;
            }
            let mut n1: i64 = 0;
            let mut bt1 = BuiltinType::BT_VOID;
            let mut rn: i64 = 0;
            let mut rbt = BuiltinType::BT_VOID;
            if !self.vec_ty(b, b.operand(b.oper_arg((rv.a + 1) as usize)).ty, &mut n1, &mut bt1) || n1 != n || !self.vec_ty(
                b,
                rv.target,
                &mut rn,
                &mut rbt,
            ) || rn != n || rbt != bt {
                return false;
            }
            r = bt1;
        } else if swz2 {
            if rv.b != 3 {
                return false;
            }
            let mut n1: i64 = 0;
            let mut bt1 = BuiltinType::BT_VOID;
            let mut n2: i64 = 0;
            let mut bt2 = BuiltinType::BT_VOID;
            let mut rn: i64 = 0;
            let mut rbt = BuiltinType::BT_VOID;
            if !self.vec_ty(b, b.operand(b.oper_arg((rv.a + 1) as usize)).ty, &mut n1, &mut bt1) || n1 != n || bt1 != bt || !self.vec_ty(
                b,
                b.operand(b.oper_arg((rv.a + 2) as usize)).ty,
                &mut n2,
                &mut bt2,
            ) || n2 != n || !self.vec_ty(b, rv.target, &mut rn, &mut rbt) || rn != n || rbt != bt {
                return false;
            }
            r = bt2;
        } else if d4 {
            if rv.b != 3 {
                return false;
            }
            let mut n2: i64 = 0;
            let mut bt2 = BuiltinType::BT_VOID;
            if !self.vec_ty(b, b.operand(b.oper_arg((rv.a + 2) as usize)).ty, &mut n2, &mut bt2) || n2 != n {
                return false;
            }
            r = bt2;
        } else {
            for i in 1..rv.b {
                let mut n2: i64 = 0;
                let mut bt2 = BuiltinType::BT_VOID;
                if !self.vec_ty(b, b.operand(b.oper_arg((rv.a + i) as usize)).ty, &mut n2, &mut bt2) || n2 != n || bt2 != bt {
                    return false;
                }
            }
            if rule != ir::SR_VEC {
                let mut rm = b.module;
                let mut rt = rv.target;
                self.rty(b, rv.target, &mut rm, &mut rt);
                let ry = *self.p().module_ast_const(rm).type_at(rt);
                if ry.kind == TypeKind::TYPE_BUILTIN {
                    r = ry.builtin();
                } else {
                    let mut rn: i64 = 0;
                    if !self.vec_ty(b, rv.target, &mut rn, &mut r) {
                        return false;
                    }
                }
            }
        }
        if !swz2 && !aswz && !wh && !d4 && vec_simd_tpl(c, bt, r).contains("__sc_f0") {
            return false;
        }
        let fl = bt == BuiltinType::BT_F32 || bt == BuiltinType::BT_F64;
        let op = ir::simd_op_code(pick(c == ir::SIMD_ABS && !fl, ir::SIMD_WRAP_ABS, c));
        let pl = self.vplan_quiet(op, bt, r, n);
        if pl.form == sp::PF_NATIVE {
            *chunks = 1;
        } else if pl.form == sp::PF_SPLIT && rule != ir::SR_REDUCE && !swz2 && !aswz && pl.chunks >= 2 {
            *chunks = pl.chunks;
        } else {
            return false;
        }
        return self.lir_entry_sym(pl.entry, out);
    }

    /// The processor facts of the body the native lowering makes now (`lir::ir::Body.cpu`): its own when
    /// the current features hold one the build's do not.
    pub(package) const fn body_cpu(self: &Self) lir_ir::Cpu {
        if cf::contains(self.p().features, self.fs) {
            return lir_ir::Cpu::none();
        }
        let mut k = cpu_facts(self.p(), self.fs);
        k.own = true;
        return k;
    }

    /// Whether the current features compute a float minimumNumber in one instruction (x86-64 AVX10.2
    /// `vminmaxps`): the native lowering calls the backend entry.
    pub(package) const fn minmax_exact(self: &Self) bool {
        let k = cf::find("avx10.2", self.p().arch);
        return k >= 0 && cf::has(self.fs, k as usize);
    }

    /// The symbol of the `@simd_impl` entry that computes vector operation `c` over `n` lanes of `t` whole,
    /// result lanes `r`, under the current features (`ventry`), into `out`; false when none does.
    pub(package) fn lir_entry(self: &mut Self, c: u8, t: BuiltinType, r: BuiltinType, n: u64, out: &mut String) bool {
        let e = self.ventry(ir::simd_op_code(c), t, r, n);
        return self.simd_on && e >= 0 && self.lir_entry_sym(e as u32, out);
    }

    // The native symbol of table entry `e`, into `out`.
    fn lir_entry_sym(self: &mut Self, e: u32, out: &mut String) bool {
        let en = *self.p().simd_table.at(e as usize);
        out.push_str("__sc_si_");
        let tg = self.mg.method_target(en.module, en.node);
        return self.mg.fn_sym(en.module, en.node, tg, out);
    }

    // Whether a vector of `2 * hb` bytes and its halves of `hb` bytes are whole 16-byte chunks: the
    // vector names its chunks (`Mangler::vec_chunked`), and a half is one chunk or names its own. A
    // merged operand (`fused`) is a lane value, not a vector.
    const fn chunk_halves(self: &Self, hb: u64, fused: bool) bool {
        return !fused && self.mg.vec_chunked(2 * hb, 16) && (hb == 16 || self.mg.vec_chunked(hb, 16));
    }

    // Whether vector statement `rv` writing `place` names a vector whose address the body takes: a raw
    // pointer of the statement may then address it (`VPlan::raw`).
    const fn vec_addr_taken(self: &Self, b: &ir::CoreBody, place: ir::PlaceId, rv: &ir::Rvalue) bool {
        if self.addressable(b, place) {
            return true;
        }
        let n = pick(rv.kind == ir::RV_SIMD, rv.b, 0u32);
        for i in 0..n {
            let x = b.operand(b.oper_arg((rv.a + i) as usize));
            if x.kind != ir::OP_CONST && self.addressable(b, x.data) {
                return true;
            }
        }
        return false;
    }

    // Whether a pointer may address place `p`: a local whose address the body takes, a static, or a
    // place behind a projection (a field, an element, a dereference).
    const fn addressable(self: &Self, b: &ir::CoreBody, p: ir::PlaceId) bool {
        let pl = b.place(p);
        return pl.proj_len != 0 || *self.sx_addr.at(pl.base as usize) || b.local(pl.base).storage == ir::LS_STATIC_REF;
    }

    // The bytes of parameter `i` of table entry `e` (its result for VP_RET).
    fn entry_bytes(self: &mut Self, e: u32, i: u32) u64 {
        let en = *self.p().simd_table.at(e as usize);
        let a = self.p().module_ast_const(en.module);
        let f = a.ext(en.node).function;
        let tn = if i == VP_RET {
            a.slot_type_node(a.list(f.returns)[0])
        } else {
            a.at_const(a.list(f.params)[i as usize]).as_data.parameter.ty
        };
        let lo = self.mg.layout_sub(en.module, a.type_of(tn));
        return pick(lo.ok, lo.size, 0);
    }

    // The C declaration of `name` at parameter `i` of table entry `e` (its result for VP_RET).
    fn entry_ty(self: &mut Self, e: u32, i: u32, name: str, o: &mut String) bool {
        let en = *self.p().simd_table.at(e as usize);
        let a = self.p().module_ast_const(en.module);
        let f = a.ext(en.node).function;
        let tn = if i == VP_RET {
            a.slot_type_node(a.list(f.returns)[0])
        } else {
            a.at_const(a.list(f.params)[i as usize]).as_data.parameter.ty
        };
        return self.ty_c(en.module, a.type_of(tn), name, o);
    }

    // The checks of a trapping `+ - *` or shift `rv` over `n` lanes of `bt` without its lane loop, then
    // its wrapping twin's plan `vp` (operand spellings `sp`) into `d`: `+ - *` through the
    // `OverflowAdd`/`Sub`/`Mul` entry of the same chunks, whose bits name the failing lanes; a shift
    // by a scalar count by testing the count once (every lane fails alike, lane 0 first), by a vector
    // count by the bits of the lanes whose count is out of range. False when there is no such entry
    // (nothing written).
    fn vec_checks_planned(
        self: &mut Self,
        o: &mut String,
        vp: &VPlan,
        sp: &[String; 3],
        rv: &ir::Rvalue,
        n: i64,
        bt: BuiltinType,
        d: str,
    ) bool {
        let k = tok_op(rv.c as tt::TokenType);
        let msg = ir::lane_trap_msg(rv.kind, rv.c, false);
        if (k == ir::OP_SHL || k == ir::OP_SHR) && vp.kinds[1] != VK_VEC {
            o.format_into(
                "  if ((uint64_t)({}) >= {}u) __sc_panic_lane(1, 0, \"{}\", 0);\n",
                sp[1].as_str(),
                lane_bytes(bt) * 8,
                msg,
            );
            return self.emit_planned(o, vp, sp, 2, d);
        }
        if k == ir::OP_SHL || k == ir::OP_SHR {
            // A count per lane: the bits of the lanes whose count is below 0 or of the width or more.
            o.format_into(
                "  {{\n  uint64_t __sc_f0 = 0;\n  for (size_t __sc_i = 0; __sc_i < {}; __sc_i++) __sc_f0 |= (uint64_t)((uint64_t){}.l[__sc_i] >= {}u) << __sc_i;\n",
                n,
                sp[1].as_str(),
                lane_bytes(bt) * 8,
            );
            o.format_into("  if (__sc_f0) __sc_panic_lane(__sc_f0, 0, \"{}\", 0);\n", msg);
            let ok = self.emit_planned(o, vp, sp, 2, d);
            o.push_str("  }\n");
            return ok;
        }
        if k > ir::OP_MUL {
            return false;
        }
        let mut ov = *vp;
        ov.pl = self.vplan(ir::OP_SIMD + ir::SIMD_OVF_ADD as u32 + k, bt, BuiltinType::BT_BOOL, n);
        ov.res = VR_MASK;
        if ov.pl.form != vp.pl.form || ov.pl.chunk_lanes != vp.pl.chunk_lanes {
            return false;
        }
        o.push_str("  {\n  uint64_t __sc_f0;\n");
        let ok = self.emit_planned(o, &ov, sp, 2, "__sc_f0");
        o.format_into("  if (__sc_lane_ovf(__sc_f0)) __sc_panic_lane(__sc_f0, 0, \"{}\", 0);\n", msg);
        let ok2 = self.emit_planned(o, vp, sp, 2, d);
        o.push_str("  }\n");
        return ok && ok2;
    }

    // `d = <entry>(args)` for plan `vp`: one call over all the lanes, or one per chunk in lane order.
    // A vector that names its 16-byte chunks is read and written in place (`v.c[k]`,
    // `Mangler::vec_chunked`); another,
    // or any operand of a raw form, is copied out before the first call and the result back after the
    // last (the entry's own parameter and result types spell the chunks: no type is made). `sp`
    // spells the arguments (`vp.kinds`); `vp.wres`, when set, applies to each call's result and
    // `vp.warg` to argument 0.
    fn emit_planned(self: &mut Self, o: &mut String, vp: &VPlan, sp: &[String; 3], na: u32, d: str) bool {
        let pl = vp.pl;
        let split = pl.form == sp::PF_SPLIT;
        let re = if vp.wres >= 0 {
            vp.wres as u32
        } else {
            pl.entry
        };
        let mut ok = true;
        // In place: a vector operand or result that names its 16-byte chunks, outside a raw form.
        let chunked = split && !vp.raw && self.mg.vec_chunked(pl.chunks * 16, 16);
        let mut inp: [bool; 3] = [false; 3];
        for i in 0..na {
            inp[i as usize] = chunked && vp.kinds[i as usize] == VK_VEC && self.entry_bytes(pl.entry, i) == 16;
        }
        let rin = chunked && vp.res == VR_VEC && vp.nsteps == 0 && self.entry_bytes(re, VP_RET) == 16;
        if vp.res == VR_LANES && !vp.top {
            // The comparison's lane masks outlive this statement: its `choose` follows (`straight`);
            // narrowed, they are the last cast's chunks.
            let ne = pick(vp.nsteps > 0, vp.narrow[(vp.nsteps - pick(vp.nsteps > 0, 1u32, 0u32)) as usize], re);
            for k in 0..pl.chunks >> vp.npairs.count_ones() as u64 {
                o.push_str("  ");
                ok = ok && self.entry_ty(ne as u32, VP_RET, format("{}_{}", d, k).as_str(), o);
                o.push_str(";\n");
            }
        }
        o.push_str("  {\n");
        // A narrowing's comparison calls, in chunk order (`emit_narrow`).
        let mut calls = Vector::<String>::new();
        if split {
            // A vector operand not read in place is copied out before any chunk is written: a raw
            // form's pointer may address it or the result. Pointers, masks and scalars are spelled at
            // each call.
            for i in 0..na {
                if vp.kinds[i as usize] == VK_VEC && !inp[i as usize] {
                    o.push_str("  ");
                    ok = ok && self.entry_ty(pl.entry, i, format("__sc_k{}[{}]", i, pl.chunks).as_str(), o);
                    o.format_into(";\n  memcpy(__sc_k{}, &{}, sizeof(__sc_k{}));\n", i, sp[i as usize].as_str(), i);
                }
            }
            if !rin && vp.res == VR_VEC {
                o.push_str("  ");
                ok = ok && self.entry_ty(re, VP_RET, format("__sc_kr[{}]", pl.chunks).as_str(), o);
                o.push_str(";\n");
            } else if vp.res == VR_MASK {
                o.push_str("  uint64_t __sc_m = 0;\n");
            } else if vp.res == VR_ANY || vp.res == VR_ALL {
                o.format_into("  bool __sc_m = {};\n", (vp.res == VR_ALL) as u32);
            }
        }
        let mut call = String::new();
        for k in 0..pl.chunks {
            let lo = k * pl.chunk_lanes;
            call.clear();
            if vp.wres >= 0 {
                self.entry_name(vp.wres as u32, &mut call);
                call.push_byte(b'(');
            }
            self.entry_name(pl.entry, &mut call);
            call.push_byte(b'(');
            for i in 0..na {
                let s = sp[i as usize].as_str();
                if i != 0 {
                    call.push_str(", ");
                }
                let w0 = i == 0 && vp.warg >= 0;
                if w0 {
                    self.entry_name(vp.warg as u32, &mut call);
                    call.push_byte(b'(');
                }
                let kd = vp.kinds[i as usize];
                if kd == VK_LANES {
                    call.format_into("{}_{}", s, k);
                } else if inp[i as usize] {
                    call.format_into("{}.c[{}]", s, k);
                } else if !split {
                    call.push_str(s);
                } else if kd == VK_VEC {
                    call.format_into("__sc_k{}[{}]", i, k);
                } else if kd == VK_MASK {
                    // The chunk's lane bits, as its mask type.
                    call.push_byte(b'(');
                    ok = ok && self.entry_ty(pick(w0, vp.warg as u32, pl.entry), pick(w0, 0, i), "", &mut call);
                    call.format_into(")((uint64_t)({}) >> {} & {}u)", s, lo, (1u64 << pl.chunk_lanes) - 1);
                } else if kd == VK_PTR {
                    call.format_into("{} + {}", s, lo);
                } else {
                    call.push_str(s);
                }
                if w0 {
                    call.push_byte(b')');
                }
            }
            call.push_byte(b')');
            if vp.wres >= 0 {
                call.push_byte(b')');
            }
            if vp.res == VR_FOLD && k == 0 {
                o.push_str("  ");
                ok = ok && self.entry_ty(pl.entry, VP_RET, "__sc_s", o);
                o.format_into(" = {};\n", call.as_str());
            } else if vp.res == VR_FOLD {
                o.push_str("  __sc_s = ");
                self.entry_name(vp.cadd as u32, o);
                o.format_into("(__sc_s, {});\n", call.as_str());
            } else if vp.nsteps > 0 {
                calls.push(call.clone());
            } else if vp.res == VR_LANES {
                o.format_into("  {}_{} = {};\n", d, k, call.as_str());
            } else if vp.res == VR_UNIT {
                o.format_into("  {};\n", call.as_str());
            } else if vp.res == VR_ALL && !split {
                o.format_into("  {} = {} ? {}u : 0;\n", d, call.as_str(), vp.ones);
            } else if vp.res >= VR_ANY && split {
                // The chunks' tests in lane order: the first that decides ends the chain.
                o.format_into("  __sc_m = __sc_m {} {};\n", mbe::if_s(vp.res == VR_ALL, "&&", "||"), call.as_str());
            } else if !split {
                o.format_into("  {} = {};\n", d, call.as_str());
            } else if vp.res == VR_MASK {
                o.format_into("  __sc_m |= (uint64_t){} << {};\n", call.as_str(), lo);
            } else if rin {
                o.format_into("  {}.c[{}] = {};\n", d, k, call.as_str());
            } else {
                o.format_into("  __sc_kr[{}] = {};\n", k, call.as_str());
            }
        }
        if vp.nsteps > 0 {
            ok = ok && self.emit_narrow(o, vp, d, &mut calls);
        }
        if vp.res == VR_FOLD && vp.ones == 0 {
            o.format_into("  {} = ", d);
            self.entry_name(vp.cred as u32, o);
            o.push_str("(__sc_s);\n");
        } else if vp.res == VR_FOLD {
            // Each active lane is all ones (-1): the sum's negation, in the lane type, is the count.
            o.format_into("  {} = (0 - (uint64_t)", d);
            self.entry_name(vp.cred as u32, o);
            o.format_into("(__sc_s)) & {}u;\n", vp.ones);
        } else if split && vp.res == VR_VEC && !rin {
            o.format_into("  memcpy(&{}, __sc_kr, sizeof(__sc_kr));\n", d);
        } else if split && (vp.res == VR_MASK || vp.res == VR_ANY) {
            o.format_into("  {} = __sc_m;\n", d);
        } else if split && vp.res == VR_ALL {
            o.format_into("  {} = __sc_m ? {}u : 0;\n", d, vp.ones);
        }
        o.push_str("  }\n");
        return ok;
    }

    // The narrowing steps (`narrow_plan`) of the comparison calls `calls` into the temps `<d>_<k>`, one
    // expression each: a pair of chunks is the cast's wider operand, a compound literal of its chunks
    // (`c`), or of their lanes when it is one C vector (`Mangler::vec_chunked`).
    fn emit_narrow(self: &mut Self, o: &mut String, vp: &VPlan, d: str, calls: &mut Vector<String>) bool {
        let mut ok = true;
        for s in 0..vp.nsteps {
            let e = vp.narrow[s as usize] as u32;
            let pair = (vp.npairs >> s & 1) != 0;
            let chunked = self.mg.vec_chunked(self.entry_bytes(e, 0), 16);
            let lanes = self.p().simd_table.at(e as usize).key >> 32;
            let mut next = Vector::<String>::new();
            for j in 0..pick(pair, calls.len() / 2, calls.len()) {
                let mut x = String::new();
                self.entry_name(e, &mut x);
                x.push_byte(b'(');
                if pair && chunked {
                    // The two chunks as the cast's wider operand.
                    x.push_byte(b'(');
                    ok = ok && self.entry_ty(e, 0, "", &mut x);
                    x.format_into("){{ .c = {{ {}, {} }} }}", calls.at(2 * j).as_str(), calls.at(2 * j + 1).as_str());
                } else if pair {
                    x.push_byte(b'(');
                    ok = ok && self.entry_ty(e, 0, "", &mut x);
                    x.format_into(
                        "){{ .l = __builtin_shufflevector(({}).l, ({}).l",
                        calls.at(2 * j).as_str(),
                        calls.at(2 * j + 1).as_str(),
                    );
                    for i in 0..lanes {
                        x.format_into(", {}", i);
                    }
                    x.push_str(") }");
                } else {
                    x.push_string(calls.at(j));
                }
                x.push_byte(b')');
                next.push(x);
            }
            *calls = next;
        }
        for j in 0..calls.len() {
            o.format_into("  {}_{} = {};\n", d, j, calls.at(j).as_str());
        }
        return ok;
    }

    // The plan of lane-wise vector statement `rv` (`emit_vec_lanes`) writing `place`, operands `ops`
    // (`lanes`: a vector), `n` lanes of `bt` and result lanes `rbt`: the entry of the operation, or of
    // its wrapping twin when the operation traps (the lane loop computes the failures first). A
    // comparison is a lane-mask comparison, then its conversion to bits, or lane-mask temps when the one
    // `choose` that reads it can take them (`lane_only`); `choose` reads such temps, else converts its
    // mask to lanes. False for the lane loop.
    fn vec_plan_of(
        self: &mut Self,
        b: &ir::CoreBody,
        place: ir::PlaceId,
        rv: &ir::Rvalue,
        c: u8,
        ops: &[u32; 3],
        lanes: &[bool; 3],
        n: i64,
        bt: BuiltinType,
        rbt: BuiltinType,
        vp: &mut VPlan,
    ) bool {
        let fl = bt == BuiltinType::BT_F32 || bt == BuiltinType::BT_F64;
        for i in 0..3usize {
            vp.kinds[i] = pick(lanes[i], VK_VEC, VK_SCALAR);
        }
        let mut op = ir::OP_COUNT;
        let mut r = bt;
        if rv.kind == ir::RV_BINARY {
            let k = tok_op(rv.c as tt::TokenType);
            if !lanes[1] {
                op = if k == ir::OP_SHL {
                    ir::OP_SHL_SCALAR
                } else if k == ir::OP_SHR {
                    ir::OP_SHR_SCALAR
                } else {
                    ir::OP_COUNT
                };
            } else if fl {
                op = pick(k <= ir::OP_DIV, k, ir::OP_COUNT);
            } else if k <= ir::OP_MUL {
                op = ir::OP_SIMD + ir::SIMD_WRAP_ADD as u32 + k;
            } else if k == ir::OP_SHL || k == ir::OP_SHR {
                op = ir::OP_SIMD + ir::SIMD_WRAP_SHL as u32 + k - ir::OP_SHL;
            } else {
                op = pick(k >= ir::OP_AND && k <= ir::OP_XOR, k, ir::OP_COUNT);
            }
        } else if rv.kind == ir::RV_UNARY {
            op = if rv.b != tt::TokenType::Minus as u32 {
                ir::OP_NOT
            } else if fl {
                ir::OP_NEG
            } else {
                ir::OP_SIMD + ir::SIMD_WRAP_NEG as u32
            };
        } else if rv.kind == ir::RV_CAST {
            op = ir::OP_CAST;
            r = rbt;
        } else if c >= ir::SIMD_CMP_EQ && c <= ir::SIMD_CMP_GE {
            // An entry that gives the mask itself (AVX-512's mask registers) needs no lane masks.
            vp.pl = self.vplan_quiet(ir::OP_SIMD + c as u32, bt, BuiltinType::BT_BOOL, n);
            if vp.pl.form != sp::PF_SCALAR {
                vp.res = VR_MASK;
                return true;
            }
            let u = lane_mask_bt(bt);
            vp.pl = self.vplan(ir::OP_CMP_LANES + (c - ir::SIMD_CMP_EQ) as u32, bt, u, n);
            if vp.pl.form == sp::PF_SCALAR {
                return false;
            }
            let l = b.place(place).base;
            let mut to = u;
            if b.place(place).proj_len == 0 && self.ml_lanes(b, l, &mut to) {
                let mut cl: u64 = 0;
                let mut ch = vp.pl.chunks;
                if to != u {
                    let pl = vp.pl;
                    let _ = self.narrow_plan(u, to, &pl, vp, &mut cl, &mut ch);
                }
                self.ml_chunks.set(l as usize, ch as u32);
                vp.res = VR_LANES;
                vp.top = self.ml_lf.len() != 0 && self.ml_lf[l as usize].state != LF_NONE;
                return true;
            }
            // The one read is `count`: the chunks' lane masks summed, then reduced (`count_kind`).
            if b.place(place).proj_len == 0 && self.count_kind(b, l) == CK_FOLD {
                let _ = self.count_plan(b, l, vp);
                vp.res = VR_FOLD;
                return true;
            }
            // The one test of the result by `any`, `none`, `all` or `!all`: a lane-mask reduction.
            let mut all = false;
            if b.place(place).proj_len == 0 && self.mask_red(b, l, n, &mut all) {
                vp.wres = self.ventry(
                    pick(all, ir::OP_ALL_LANES, ir::OP_ANY_LANES),
                    u,
                    BuiltinType::BT_BOOL,
                    vp.pl.chunk_lanes,
                );
                vp.res = pick(all, VR_ALL, VR_ANY);
                vp.ones = ~0u64 >> (64 - n) as u64;
                if vp.wres >= 0 {
                    return true;
                }
            }
            vp.wres = self.ventry(ir::OP_LANES_TO_MASK, u, BuiltinType::BT_BOOL, vp.pl.chunk_lanes);
            vp.res = VR_MASK;
            return vp.wres >= 0;
        } else if c == ir::SIMD_CHOOSE {
            vp.pl = self.vplan(ir::OP_CHOOSE_LANES, bt, bt, n);
            let mb = lf_local(b, ops[0]);
            if mb != ir::IR_NONE && self.ml_src(mb) != ir::IR_NONE && self.lf_choose(b, rv, mb) {
                vp.kinds[0] = VK_LANES;
                return true;
            }
            vp.kinds[0] = VK_MASK;
            // A stored mask: the entry that blends by the mask itself, else its lanes unpacked.
            let bp = self.vplan_quiet(ir::OP_SIMD + c as u32, bt, bt, n);
            if bp.form == sp::PF_SCALAR && vp.pl.form != sp::PF_SCALAR {
                let u = lane_mask_bt(bt);
                vp.warg = self.ventry(ir::OP_MASK_TO_LANES, u, u, vp.pl.chunk_lanes);
                if vp.warg >= 0 {
                    return true;
                }
            }
            vp.pl = self.vplan(ir::OP_SIMD + c as u32, bt, bt, n);
            return vp.pl.form != sp::PF_SCALAR;
        } else {
            op = ir::OP_SIMD + pick(c == ir::SIMD_ABS && !fl, ir::SIMD_WRAP_ABS, c) as u32;
            let rule = ir::simd_op(c).rule;
            if rule == ir::SR_MASK || rule == ir::SR_CHANGED {
                r = BT_BOOL;
                vp.res = VR_MASK;
                if rule == ir::SR_CHANGED {
                    // The key names the cast result's lanes (`tc_simd_shape`).
                    let mut cn: i64 = 0;
                    let _ = self.vec_ty(b, b.operand(ops[1]).ty, &mut cn, &mut r);
                }
            } else if rule == ir::SR_LANES {
                r = rbt;
            } else if rule != ir::SR_VEC {
                return false;
            }
        }
        if op == ir::OP_COUNT {
            if self.simd_trace {
                // No entry form: integer `/` and `%`, a trapping shift by a vector count.
                let k = if rv.kind == ir::RV_SIMD {
                    ir::OP_SIMD + c as u32
                } else {
                    tok_op(rv.c as tt::TokenType)
                };
                eprintln(
                    "simd: no entry form for {} on {}x{}: the lane loop",
                    ir::op_variant(k).as_str(),
                    bt_name(bt),
                    n,
                );
            }
            return false;
        }
        vp.pl = self.vplan(op, bt, r, n);
        return vp.pl.form != sp::PF_SCALAR;
    }

    // An index, run-time index or reduction operation of `emit_vec_ops` under the planner. A constant
    // index list is the C compiler's shuffle of the lanes, which it lowers to the target's shuffle
    // instructions (`i8x16.shuffle`): the indexes stay constants. A run-time index or a reduction
    // calls its entry, a reduction split into chunks first combining them by halves in its
    // definition's order. False when the planner chose the loop (nothing written).
    fn emit_vec_ops_planned(
        self: &mut Self,
        o: &mut String,
        b: &ir::CoreBody,
        rv: &ir::Rvalue,
        sp: &[String; 4],
        n: i64,
        bt: BuiltinType,
        rn: i64,
        rbt: BuiltinType,
        d: str,
    ) bool {
        let c = rv.c;
        let rule = ir::simd_op(c).rule;
        if rule == ir::SR_INDEX {
            if rv.item.node == ir::IR_NONE {
                return false;
            }
            o.format_into(
                "  {{\n  typedef {} __sc_gv __attribute__((vector_size({})));\n",
                mbe::bt_c_decl(bt),
                n as u64 * lane_bytes(bt),
            );
            let w = ir::simd_op(c).arity as usize;
            for i in 0..w {
                o.format_into("  __sc_gv __sc_g{};\n  memcpy(&__sc_g{}, &{}, sizeof(__sc_gv));\n", i, i, sp[i].as_str());
            }
            o.format_into("  __auto_type __sc_gr = __builtin_shufflevector(__sc_g0, __sc_g{}", w - 1);
            for i in 0..rn as u64 {
                o.format_into(", {}", ir::aux_lane(b, rv.item.node, i));
            }
            o.format_into(");\n  memcpy(&{}, &__sc_gr, sizeof(__sc_gr));\n  }}\n", d);
            return true;
        }
        // A dot product has no combining operation, and compress and expand move lanes across the whole
        // vector: one call over all the lanes, as a run-time index.
        let whole = rule == ir::SR_RT_INDEX || rule == ir::SR_DOT || rule == ir::SR_MASKED || rule == ir::SR_WIDEN_HALF || rule == ir::SR_DOT4;
        if !whole && rule != ir::SR_REDUCE || rule == ir::SR_RT_INDEX && rn != n {
            return false;
        }
        // A run-time index's key names the index lanes' type; dot4_add names operand 2's lane type.
        let mut r = pick(rule == ir::SR_RT_INDEX, bt, rbt);
        if rule == ir::SR_RT_INDEX {
            let mut xn: i64 = 0;
            let iop = pick(rv.b == 3, 2u32, 1u32);
            let _ = self.vec_ty(b, b.operand(b.oper_arg((rv.a + iop) as usize)).ty, &mut xn, &mut r);
        } else if rule == ir::SR_DOT4 {
            let mut xn: i64 = 0;
            let _ = self.vec_ty(b, b.operand(b.oper_arg((rv.a + 2) as usize)).ty, &mut xn, &mut r);
        }
        let pl = self.vplan(ir::simd_op_code(c), bt, r, n);
        if pl.form == sp::PF_SCALAR || whole && pl.form != sp::PF_NATIVE {
            return false;
        }
        let mut call = String::new();
        self.entry_name(pl.entry, &mut call);
        call.push_byte(b'(');
        if rule == ir::SR_MASKED {
            // The mask's bits as the entry's mask type.
            call.push_byte(b'(');
            if !self.entry_ty(pl.entry, 0, "", &mut call) {
                return false;
            }
            call.format_into(")({}), {}, {})", sp[0].as_str(), sp[1].as_str(), sp[2].as_str());
        } else if whole && rv.b == 1 {
            call.format_into("{})", sp[0].as_str());
        } else if whole && rv.b == 3 {
            call.format_into("{}, {}, {})", sp[0].as_str(), sp[1].as_str(), sp[2].as_str());
        } else if whole {
            call.format_into("{}, {})", sp[0].as_str(), sp[1].as_str());
        } else if pl.form == sp::PF_NATIVE {
            call.format_into("{})", sp[0].as_str());
        } else if self.entry_bytes(pl.entry, 0) == 16 && self.mg.vec_chunked(pl.chunks * 16, 16) {
            // The chunks in place, the upper half of them onto the lower half until one is left: one
            // expression.
            let mut cn = String::new();
            self.entry_name(pl.combine, &mut cn);
            let mut levels: u64 = 0;
            while 1u64 << levels < pl.chunks && levels < 6 {
                levels += 1;
            }
            reduce_tree(&mut call, &cn, &sp[0], pl.chunks, levels, 0);
            call.push_byte(b')');
        } else {
            // The chunks, then the upper half of them onto the lower half until one is left.
            o.push_str("  {\n");
            for k in 0..pl.chunks {
                o.push_str("  ");
                if !self.entry_ty(pl.entry, 0, format("__sc_q{}", k).as_str(), o) {
                    return false;
                }
                o.format_into(
                    ";\n  memcpy(&__sc_q{}, (char *)&{} + {}, sizeof(__sc_q{}));\n",
                    k,
                    sp[0].as_str(),
                    k * pl.chunk_lanes * lane_bytes(bt),
                    k,
                );
            }
            let mut cn = String::new();
            self.entry_name(pl.combine, &mut cn);
            let mut h = pl.chunks / 2;
            while h >= 1 {
                for i in 0..h {
                    o.format_into("  __sc_q{} = {}(__sc_q{}, __sc_q{});\n", i, cn.as_str(), i, i + h);
                }
                h /= 2;
            }
            o.format_into("  {} = {}__sc_q0);\n  }}\n", d, call.as_str());
            return true;
        }
        o.format_into("  {} = {};\n", d, call.as_str());
        return true;
    }

    // The local whose lane-mask temps local `l` reads (itself, or the comparison result it copies),
    // or IR_NONE when it reads none.
    const fn ml_src(self: &Self, l: u32) u32 {
        if self.ml_chunks.len() == 0 {
            return ir::IR_NONE;
        }
        let x = self.ml_root(l);
        return pick(self.ml_chunks[x as usize] != 0, x, ir::IR_NONE);
    }

    // The comparison result a chain of whole copies ends at from local `l` (`ml_alias`), or `l` itself.
    const fn ml_root(self: &Self, l: u32) u32 {
        let mut x = l;
        for _ in 0..self.ml_alias.len() {
            let a = self.ml_alias[x as usize];
            if a == ir::IR_NONE {
                return x;
            }
            x = a;
        }
        return x;
    }

    // Tally one reachable operand read (and any dynamic index operand in its projections) in `ml_cnt`.
    fn ml_note_op(self: &mut Self, b: &ir::CoreBody, opid: u32) {
        if opid == ir::IR_NONE {
            return;
        }
        let x = b.operand(opid);
        if x.kind != ir::OP_CONST {
            let k = b.place(x.data).base as usize;
            self.ml_cnt.set(k, self.ml_cnt[k] + 1);
            self.ml_note_place_ops(b, x.data);
        }
    }

    // Tally any dynamic index operands inside place `pid`'s projections in `ml_cnt`.
    fn ml_note_place_ops(self: &mut Self, b: &ir::CoreBody, pid: u32) {
        if pid == ir::IR_NONE {
            return;
        }
        let pl = b.place(pid);
        for j in 0..pl.proj_len {
            let pj = b.proj(pl.proj_start + j);
            if pj.kind == ir::PJ_INDEX_OP {
                self.ml_note_op(b, pj.data);
            }
        }
    }

    // The statement of the one `choose` that reads mask local `l` as its mask, after the comparison
    // that writes `l` in the same block, when nothing else names `l`; IR_NONE otherwise. The body's
    // uses are counted on the first ask.
    fn lane_only(self: &mut Self, b: &ir::CoreBody, l: u32) u32 {
        if self.ml_ch.len() == 0 {
            let nl = b.locals_len();
            self.ml_cnt.resize_default(nl);
            self.ml_def.resize_default(nl);
            let mut cp = self.uget(); // per local: the statement that copies it whole
            cp.resize_default(nl);
            let mut sb = self.uget(); // per statement: its block
            sb.resize_default(b.stmts_len());
            self.ml_ch.resize_default(nl);
            self.ml_chunks.resize_default(nl);
            self.ml_alias.resize_default(nl);
            self.ml_use.resize_default(nl);
            for i in 0..nl {
                self.ml_ch.set(i, ir::IR_NONE);
                self.ml_alias.set(i, ir::IR_NONE);
                self.ml_use.set(i, ir::IR_NONE);
                self.ml_def.set(i, ir::IR_NONE);
                cp.set(i, ir::IR_NONE);
            }
            // Walk only reachable blocks so dead arms and skipped contract chains (`ir::skip_site`)
            // do not inflate `ml_cnt` or clobber `ml_def`/`ml_use`.
            let cf = unsafe &*self.ml_cf;
            for oi in 0..cf.order.len() {
                let bi = *cf.order.at(oi);
                let bb = b.block(bi);
                for si in bb.stmt_start..bb.stmt_start + bb.stmt_len {
                    sb.set(si as usize, bi);
                    let st = b.stmt(si);
                    if st.kind != ir::ST_ASSIGN {
                        continue;
                    }
                    let k = b.place(st.place).base as usize;
                    self.ml_def.set(k, pick(self.ml_def[k] == ir::IR_NONE, si, ir::IR_NONE - 1));
                    self.ml_note_place_ops(b, st.place);
                    let rv = b.rvalue(st.rvalue);
                    if rv.kind == ir::RV_USE || rv.kind == ir::RV_UNARY || rv.kind == ir::RV_CAST || rv.kind == ir::RV_DYN {
                        self.ml_note_op(b, rv.a);
                    } else if rv.kind == ir::RV_BINARY || rv.kind == ir::RV_REPEAT {
                        self.ml_note_op(b, rv.a);
                        self.ml_note_op(b, rv.b);
                    } else if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR {
                        let rk = b.place(rv.a).base as usize;
                        self.ml_cnt.set(rk, self.ml_cnt[rk] + 2);
                        self.ml_note_place_ops(b, rv.a);
                    } else if rv.kind == ir::RV_LEN || rv.kind == ir::RV_DISCRIMINANT {
                        let rk = b.place(rv.a).base as usize;
                        self.ml_cnt.set(rk, self.ml_cnt[rk] + 1);
                        self.ml_note_place_ops(b, rv.a);
                    } else if rv.kind == ir::RV_SLICE {
                        let rk = b.place(rv.a).base as usize;
                        self.ml_cnt.set(rk, self.ml_cnt[rk] + 1);
                        self.ml_note_place_ops(b, rv.a);
                        self.ml_note_op(b, rv.b);
                        self.ml_note_op(b, rv.item.node);
                    } else if ir::has_op_range(&rv) {
                        for j in 0..rv.b {
                            self.ml_note_op(b, b.oper_arg((rv.a + j) as usize));
                        }
                    }
                    if rv.kind == ir::RV_USE || rv.kind == ir::RV_CAST || rv.kind == ir::RV_UNARY || rv.kind == ir::RV_BINARY {
                        for x in [rv.a, pick(rv.kind == ir::RV_BINARY, rv.b, rv.a)] {
                            let xo = b.operand(x);
                            if xo.kind != ir::OP_CONST && b.place(xo.data).proj_len == 0 {
                                self.ml_use.set(b.place(xo.data).base as usize, si);
                            }
                        }
                    }
                    if rv.kind == ir::RV_SIMD && rv.c == ir::SIMD_CHOOSE {
                        let m = b.operand(b.oper_arg(rv.a as usize));
                        if m.kind != ir::OP_CONST && b.place(m.data).proj_len == 0 {
                            self.ml_ch.set(b.place(m.data).base as usize, si);
                        }
                    }
                    if rv.kind == ir::RV_USE && b.place(st.place).proj_len == 0 {
                        let x = b.operand(rv.a);
                        if x.kind != ir::OP_CONST && b.place(x.data).proj_len == 0 {
                            cp.set(b.place(x.data).base as usize, si);
                        }
                    }
                }
                let t = bb.term;
                if t.kind == ir::TM_SWITCH || t.kind == ir::TM_ASSERT {
                    self.ml_note_op(b, t.a);
                } else if t.kind == ir::TM_DROP {
                    self.ml_note_place_ops(b, t.a);
                    if t.args_len == 1 {
                        let fk = t.args_start as usize;
                        self.ml_cnt.set(fk, self.ml_cnt[fk] + 1);
                    }
                } else if t.kind == ir::TM_CALL {
                    if t.callee.node == NODE_NONE {
                        self.ml_note_op(b, t.a);
                    }
                    for j in 0..t.args_len {
                        self.ml_note_op(b, b.oper_arg((t.args_start + j) as usize));
                    }
                    if self.popcount_call(&t) {
                        let x = b.operand(b.oper_arg(t.args_start as usize));
                        if x.kind != ir::OP_CONST && b.place(x.data).proj_len == 0 {
                            self.ml_use.set(b.place(x.data).base as usize, ML_POP);
                        }
                    }
                    for j in 0..t.dests_len {
                        let dp = b.dest_arg((t.dests_start + j) as usize);
                        self.ml_note_place_ops(b, dp);
                        let k = b.place(dp).base as usize;
                        self.ml_cnt.set(k, self.ml_cnt[k] + 2);
                    }
                }
            }
            for i in 0..nl {
                let ci = self.ml_ch[i];
                let di = self.ml_def[i];
                if ci == ir::IR_NONE || self.ml_cnt[i] != 1 || di >= ir::IR_NONE - 1 || !straight(
                    b,
                    cf,
                    sb[di as usize],
                    sb[ci as usize],
                    di,
                    ci,
                ) {
                    self.ml_ch.set(i, ir::IR_NONE);
                }
            }
            // A local whose one read is a whole copy into such a local: the copy's `choose` reads it. A
            // chain of copies (an inlined function's result, then its binding) grows one copy a round,
            // each alias naming the next local back (`ml_root`).
            for _ in 0..nl {
                let mut grew = false;
                for i in 0..nl {
                    let ci = cp[i];
                    let di = self.ml_def[i];
                    if self.ml_ch[i] != ir::IR_NONE || ci == ir::IR_NONE || self.ml_cnt[i] != 1 || di >= ir::IR_NONE - 1 {
                        continue;
                    }
                    let t = b.place(b.stmt(ci).place).base as usize;
                    let ch = self.ml_ch[t];
                    if ch != ir::IR_NONE && self.ml_def[t] == ci && straight(
                        b,
                        cf,
                        sb[di as usize],
                        sb[ci as usize],
                        di,
                        ci,
                    ) {
                        self.ml_ch.set(i, ch);
                        self.ml_alias.set(t, i as u32);
                        grew = true;
                    }
                }
                if !grew {
                    break;
                }
            }
            self.uput(cp);
            self.uput(sb);
        }
        return self.ml_ch[l as usize];
    }

    // Whether local `l` is a mask.
    fn lf_mask(self: &Self, b: &ir::CoreBody, l: u32) bool {
        let t = b.local(l).ty;
        return t != TYPE_NONE && self.rty_y(b, t).kind == TypeKind::TYPE_MASK;
    }

    // Whether `rv` is a mask operator: `&`, `|`, `^` or `!` with a mask result.
    fn lf_op(self: &Self, b: &ir::CoreBody, rv: &ir::Rvalue) bool {
        let t = (pick(rv.kind == ir::RV_UNARY, rv.b, rv.c) as u8) as tt::TokenType;
        let op = rv.kind == ir::RV_BINARY && (t == tt::TokenType::Ampersand || t == tt::TokenType::Pipe || t == tt::TokenType::Caret) || rv.kind == ir::RV_UNARY && t == tt::TokenType::Tilde;
        return op && rv.target != TYPE_NONE && self.rty_y(b, rv.target).kind == TypeKind::TYPE_MASK;
    }

    // The lane-mask form of mask local `l` by its one definition (`lf_scan`): a comparison with a
    // lane-mask plan and no mask-register entry, a mask operator whose operands have one form and
    // whose entry splits as they do, or a whole copy; LF_NONE without one (or before its operands
    // have theirs).
    fn lf_def(self: &mut Self, b: &ir::CoreBody, l: u32) LfMask {
        let none = lf_none();
        let mut f = none;
        let rv = b.rvalue(b.stmt(self.ml_def[l as usize]).rvalue);
        if rv.kind == ir::RV_SIMD && rv.c >= ir::SIMD_CMP_EQ && rv.c <= ir::SIMD_CMP_GE {
            let mut bt = BuiltinType::BT_VOID;
            let _ = self.vec_ty(b, b.operand(b.oper_arg(rv.a as usize)).ty, &mut f.n, &mut bt);
            f.u = lane_mask_bt(bt);
            if self.vplan_quiet(ir::OP_SIMD + rv.c as u32, bt, BuiltinType::BT_BOOL, f.n).form != sp::PF_SCALAR {
                return none;
            }
            f.pl = self.vplan_quiet(ir::OP_CMP_LANES + (rv.c - ir::SIMD_CMP_EQ) as u32, bt, f.u, f.n);
            let bits = self.ventry(ir::OP_LANES_TO_MASK, f.u, BuiltinType::BT_BOOL, f.pl.chunk_lanes);
            f.state = pick(f.pl.form != sp::PF_SCALAR && bits >= 0, LF_LANES, LF_NONE);
            return f;
        }
        if rv.kind != ir::RV_USE && !self.lf_op(b, &rv) {
            return none;
        }
        for i in 0..pick(rv.kind == ir::RV_BINARY, 2u32, 1u32) {
            let x = lf_local(b, pick(i == 0, rv.a, rv.b));
            if x == ir::IR_NONE || self.ml_lf[x as usize].state == LF_NONE {
                return none;
            }
            let g = self.ml_lf[x as usize];
            if i == 0 {
                f = g;
            } else if g.u != f.u || g.n != f.n || g.pl.form != f.pl.form || g.pl.chunk_lanes != f.pl.chunk_lanes {
                return none;
            }
        }
        f.state = LF_LANES;
        if rv.kind != ir::RV_USE {
            let p = self.vplan_quiet(
                pick(rv.kind == ir::RV_UNARY, ir::OP_NOT, tok_op(rv.c as tt::TokenType)),
                f.u,
                f.u,
                f.n,
            );
            if p.form != f.pl.form || p.chunk_lanes != f.pl.chunk_lanes {
                return none;
            }
        }
        return f;
    }

    // Whether `choose` `rv` takes the lane masks of form `f` chunk for chunk.
    fn lf_takes(self: &Self, b: &ir::CoreBody, rv: &ir::Rvalue, f: &LfMask) bool {
        let mut cn: i64 = 0;
        let mut cbt = BuiltinType::BT_VOID;
        let _ = self.vec_ty(b, b.operand(b.oper_arg((rv.a + 1) as usize)).ty, &mut cn, &mut cbt);
        let cp = self.vplan_quiet(ir::OP_CHOOSE_LANES, cbt, cbt, cn);
        return lane_mask_bt(cbt) == f.u && cn == f.n && cp.form == f.pl.form && cp.chunk_lanes == f.pl.chunk_lanes;
    }

    // Whether `choose` `rv` reads mask local `x`'s lane masks: `x` (or the root of its copies) is not
    // a `lf_scan` local, or one whose form the `choose` takes.
    fn lf_choose(self: &Self, b: &ir::CoreBody, rv: &ir::Rvalue, x: u32) bool {
        let r = self.ml_root(x);
        if self.ml_lf.len() == 0 || self.ml_lf[r as usize].state == LF_NONE {
            return true;
        }
        let f = self.ml_lf[r as usize];
        return self.lf_takes(b, rv, &f);
    }

    // Read `x` (an operand of statement `k` of block `bi`, or of its terminator at `k` = its statement
    // count) for `lf_scan`: counted in `seen`, and `bad` for its local unless the local's one
    // definition (`dblk`, `dk`) dominates it.
    const fn lf_read(
        b: &ir::CoreBody,
        cf: &cfl::CFlow,
        x: u32,
        bi: u32,
        k: u32,
        seen: &mut Vector<u32>,
        bad: &mut Vector<u32>,
        dblk: &Vector<u32>,
        dk: &Vector<u32>,
    ) {
        if x == ir::IR_NONE {
            return;
        }
        let o = b.operand(x);
        if o.kind != ir::OP_COPY && o.kind != ir::OP_MOVE {
            return;
        }
        let l = b.place(o.data).base as usize;
        seen.set(l, seen[l] + 1);
        let d = dblk[l];
        if !(d == bi && dk[l] < k && cf.dominates(bi, bi) || d != bi && cf.dominates(d, bi)) {
            bad.set(l, 1);
        }
    }

    // The mask locals held as lane masks beyond `lane_only`'s one `choose` (`ml_lf`): defined once by
    // a lane-mask comparison, a mask operator over such locals or a whole copy of one, every read
    // reachable and dominated by that definition, and at least one read a `choose`, operator or copy
    // that takes the lanes. Their temps declare up front, so a read need not be the next one in the
    // text; a local read otherwise too keeps its bits, from its lanes after its definition (LF_BITS).
    fn lf_scan(self: &mut Self, b: &ir::CoreBody, cf: &cfl::CFlow) {
        self.ml_lf.clear();
        if !self.simd_on || !self.vec_prog {
            return;
        }
        let nl = b.locals_len();
        let mut masks = false;
        for l in b.returns as usize..nl {
            masks = masks || self.lf_mask(b, l as u32);
        }
        if !masks {
            return;
        }
        let _ = self.lane_only(b, 0);
        for _ in 0..nl {
            self.ml_lf.push(lf_none());
        }
        // Per local: its operand reads (`cnt`), those met below (`seen`; a read only `cnt` counts
        // disqualifies it), its definition's block and index (`dblk`, `dk`), and `bad`: a read the
        // definition does not dominate or behind a projection, a reference, a call's destination.
        let mut cnt = self.uget();
        let mut seen = self.uget();
        let mut bad = self.uget();
        let mut dblk = self.uget();
        let mut dk = self.uget();
        let mut lane = self.uget();
        cnt.resize_default(nl);
        seen.resize_default(nl);
        bad.resize_default(nl);
        dblk.resize_default(nl);
        dk.resize_default(nl);
        lane.resize_default(nl);
        for i in 0..b.operands_len() {
            let x = b.operand(i as u32);
            if x.kind == ir::OP_COPY || x.kind == ir::OP_MOVE {
                let p = b.place(x.data);
                cnt.set(p.base as usize, cnt[p.base as usize] + 1);
                if p.proj_len != 0 {
                    bad.set(p.base as usize, 1);
                }
            }
        }
        for bi in 0..b.blocks_len() {
            let bb = b.block(bi as u32);
            for k in 0..bb.stmt_len {
                let s = b.stmt(bb.stmt_start + k);
                if s.kind != ir::ST_ASSIGN {
                    continue;
                }
                let p = b.place(s.place);
                dblk.set(p.base as usize, bi as u32);
                dk.set(p.base as usize, k);
                let rv = b.rvalue(s.rvalue);
                if p.proj_len != 0 {
                    bad.set(p.base as usize, 1);
                }
                if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR || rv.kind == ir::RV_LEN || rv.kind == ir::RV_DISCRIMINANT || rv.kind == ir::RV_SLICE {
                    bad.set(b.place(rv.a).base as usize, 1);
                }
            }
            let t = bb.term;
            for j in 0..pick(t.kind == ir::TM_CALL, t.dests_len, 0u32) {
                bad.set(b.place(b.dest_arg((t.dests_start + j) as usize)).base as usize, 1);
            }
            if t.kind == ir::TM_DROP {
                bad.set(b.place(t.a).base as usize, 1);
            }
        }
        for bi in 0..b.blocks_len() {
            let bb = b.block(bi as u32);
            let bu = bi as u32;
            for k in 0..bb.stmt_len {
                let s = b.stmt(bb.stmt_start + k);
                if s.kind != ir::ST_ASSIGN {
                    continue;
                }
                let rv = b.rvalue(s.rvalue);
                let r = rv.kind;
                if r == ir::RV_USE || r == ir::RV_UNARY || r == ir::RV_CAST || r == ir::RV_DYN || r == ir::RV_BINARY || r == ir::RV_REPEAT {
                    CEmit::lf_read(b, cf, rv.a, bu, k, &mut seen, &mut bad, &dblk, &dk);
                }
                if r == ir::RV_BINARY || r == ir::RV_REPEAT || r == ir::RV_SLICE {
                    CEmit::lf_read(b, cf, rv.b, bu, k, &mut seen, &mut bad, &dblk, &dk);
                }
                if r == ir::RV_SLICE {
                    CEmit::lf_read(b, cf, rv.item.node, bu, k, &mut seen, &mut bad, &dblk, &dk);
                }
                for j in 0..pick(ir::has_op_range(&rv), rv.b, 0u32) {
                    CEmit::lf_read(b, cf, b.oper_arg((rv.a + j) as usize), bu, k, &mut seen, &mut bad, &dblk, &dk);
                }
            }
            let t = bb.term;
            let k = bb.stmt_len;
            if t.kind == ir::TM_SWITCH || t.kind == ir::TM_ASSERT || t.kind == ir::TM_CALL && t.callee.node == NODE_NONE {
                CEmit::lf_read(b, cf, t.a, bu, k, &mut seen, &mut bad, &dblk, &dk);
            }
            for j in 0..pick(t.kind == ir::TM_CALL || t.kind == ir::TM_ASSERT, t.args_len, 0u32) {
                CEmit::lf_read(b, cf, b.oper_arg((t.args_start + j) as usize), bu, k, &mut seen, &mut bad, &dblk, &dk);
            }
        }
        // The candidates by definition: a round settles one more link of an operator or copy chain.
        let ret = b.returns as usize;
        for _ in 0..64 {
            let mut grew = false;
            for l in ret..nl {
                let d = self.ml_def[l];
                if self.ml_lf[l].state != LF_NONE || bad[l] != 0 || seen[l] != cnt[l] || d >= ir::IR_NONE - 1 || !self.lf_mask(
                    b,
                    l as u32,
                ) {
                    continue;
                }
                // A comparison one `choose` reads is `lane_only`'s.
                if self.ml_ch[l] != ir::IR_NONE && b.rvalue(b.stmt(d).rvalue).kind == ir::RV_SIMD {
                    continue;
                }
                let f = self.lf_def(b, l as u32);
                if f.state != LF_NONE {
                    self.ml_lf.set(l, f);
                    grew = true;
                }
            }
            if !grew {
                break;
            }
        }
        // Then keep those a `choose`, operator or copy reads as lanes, and whose operands stay lanes:
        // a round drops at least one local, at most 64 rounds, else none stays.
        let mut settled = false;
        for _ in 0..64 {
            for l in 0..nl {
                lane.set(l, 0);
            }
            for i in 0..b.stmts_len() {
                let s = b.stmt(i as u32);
                if s.kind != ir::ST_ASSIGN {
                    continue;
                }
                let rv = b.rvalue(s.rvalue);
                if rv.kind == ir::RV_SIMD && rv.c == ir::SIMD_CHOOSE {
                    let x = lf_local(b, b.oper_arg(rv.a as usize));
                    if x != ir::IR_NONE && self.ml_lf[x as usize].state != LF_NONE {
                        let f = self.ml_lf[x as usize];
                        if self.lf_takes(b, &rv, &f) {
                            lane.set(x as usize, lane[x as usize] + 1);
                        }
                    }
                    continue;
                }
                let p = b.place(s.place);
                if p.proj_len != 0 || self.ml_lf[p.base as usize].state == LF_NONE || self.ml_def[p.base as usize] != i as u32 {
                    continue;
                }
                // An operator's or copy's operands (a comparison's are vectors).
                for j in 0..pick(rv.kind == ir::RV_SIMD, 0u32, pick(rv.kind == ir::RV_BINARY, 2u32, 1u32)) {
                    let x = lf_local(b, pick(j == 0, rv.a, rv.b));
                    if x != ir::IR_NONE {
                        lane.set(x as usize, lane[x as usize] + 1);
                    }
                }
            }
            let mut cut = false;
            for l in 0..nl {
                if self.ml_lf[l].state == LF_NONE {
                    continue;
                }
                let rv = b.rvalue(b.stmt(self.ml_def[l]).rvalue);
                let mut drop = lane[l] == 0;
                for j in 0..pick(rv.kind == ir::RV_SIMD, 0u32, pick(rv.kind == ir::RV_BINARY, 2u32, 1u32)) {
                    let x = lf_local(b, pick(j == 0, rv.a, rv.b));
                    drop = drop || x == ir::IR_NONE || self.ml_lf[x as usize].state == LF_NONE;
                }
                if drop {
                    self.ml_lf.set(l, lf_none());
                    cut = true;
                }
            }
            if !cut {
                settled = true;
                break;
            }
        }
        for l in 0..nl {
            if !settled {
                self.ml_lf.set(l, lf_none());
            } else if self.ml_lf[l].state != LF_NONE && seen[l] > lane[l] {
                self.lf_keep_bits(l);
            }
        }
        // A local sharing such a local's C variable (`sx_coal`) reads its bits; so does a copy keeping
        // bits (it emits as a copy), up its chain of copies.
        for l in 0..nl {
            let c = (*self.sx_coal.at(l)) as usize;
            if c != l && self.ml_lf[l].state == LF_NONE && self.ml_lf[c].state == LF_LANES {
                self.lf_keep_bits(c);
            }
        }
        for l in 0..nl {
            if self.ml_lf[l].state != LF_BITS {
                continue;
            }
            let mut x = l as u32;
            for _ in 0..nl {
                let rv = b.rvalue(b.stmt(self.ml_def[x as usize]).rvalue);
                if rv.kind != ir::RV_USE {
                    break;
                }
                x = lf_local(b, rv.a);
                if self.ml_lf[x as usize].state == LF_BITS {
                    break;
                }
                self.lf_keep_bits(x as usize);
            }
        }
        for l in 0..nl {
            if self.ml_lf[l].state == LF_NONE {
                continue;
            }
            let rv = b.rvalue(b.stmt(self.ml_def[l]).rvalue);
            if rv.kind == ir::RV_USE {
                self.ml_alias.set(l, lf_local(b, rv.a));
            } else {
                self.ml_chunks.set(l, self.ml_lf[l].pl.chunks as u32);
            }
            // Its definition writes lanes: a value it keeps declares up front.
            self.sx_inline.set(l, ir::IR_NONE);
            self.sx_fuse.set(l, false);
        }
        self.uput(cnt);
        self.uput(seen);
        self.uput(bad);
        self.uput(dblk);
        self.uput(dk);
        self.uput(lane);
    }

    // Lane-mask local `l` keeps its bits too (LF_BITS).
    const fn lf_keep_bits(self: &mut Self, l: usize) {
        let f = self.ml_lf[l];
        self.ml_lf.set(l, LfMask { state: LF_BITS, u: f.u, n: f.n, pl: f.pl });
    }

    // Mask operator `rv` into lane-mask local `s.place` (`ml_lf`): its entry over its operands' lane
    // masks, then its bits when it keeps them.
    fn emit_lf_op(self: &mut Self, o: &mut String, b: &ir::CoreBody, s: &ir::Statement, rv: &ir::Rvalue) bool {
        let l = b.place(s.place).base;
        let f = self.ml_lf[l as usize];
        let un = rv.kind == ir::RV_UNARY;
        let mut vp = vplan_none();
        vp.pl = self.vplan(pick(un, ir::OP_NOT, tok_op(rv.c as tt::TokenType)), f.u, f.u, f.n);
        vp.kinds = [VK_LANES, VK_LANES, VK_SCALAR];
        vp.res = VR_LANES;
        vp.top = true;
        let mut psp: [String; 3] = [String::new(), String::new(), String::new()];
        let na = pick(un, 1u32, 2u32);
        for i in 0..na {
            psp[i as usize].format_into("__sc_ml{}", self.ml_root(lf_local(b, pick(i == 0, rv.a, rv.b))));
        }
        let ok = self.emit_planned(o, &vp, &psp, na, format("__sc_ml{}", l).as_str());
        return ok && self.lf_bits(o, b, s.place);
    }

    // The bits of lane-mask local `p` (whole) after its definition, when it keeps them (LF_BITS):
    // each chunk's lane bits shifted into place.
    fn lf_bits(self: &mut Self, o: &mut String, b: &ir::CoreBody, p: ir::PlaceId) bool {
        let l = b.place(p).base;
        if self.ml_lf.len() == 0 || b.place(p).proj_len != 0 || self.ml_lf[l as usize].state != LF_BITS {
            return true;
        }
        let f = self.ml_lf[l as usize];
        let e = self.ventry(ir::OP_LANES_TO_MASK, f.u, BuiltinType::BT_BOOL, f.pl.chunk_lanes);
        let mut d = self.sget();
        let ok = self.emit_place(b, p, &mut d);
        o.format_into("  {} = ", d.as_str());
        for k in 0..f.pl.chunks {
            o.push_str(pick(k == 0, "(uint64_t)", " | (uint64_t)"));
            self.entry_name(e as u32, o);
            o.format_into("(__sc_ml{}_{}) << {}", l, k, k * f.pl.chunk_lanes);
        }
        o.push_str(";\n");
        self.sput(d);
        return ok;
    }

    // Whether comparison result `l` lives in lane-mask temporaries (`__sc_ml<l>_<k>`): its one read
    // is a `choose` (`lane_only`) whose plan takes them chunk for chunk. Its variable then holds
    // nothing, so it is not declared, nor the copy the `choose` reads it through.
    fn ml_lanes(self: &mut Self, b: &ir::CoreBody, l: u32, to: &mut BuiltinType) bool {
        if !self.simd_on {
            return false;
        }
        if self.ml_lf.len() != 0 && self.ml_lf[l as usize].state != LF_NONE {
            *to = self.ml_lf[l as usize].u;
            return true;
        }
        let ci = self.lane_only(b, l);
        let d = pick(ci == ir::IR_NONE, ir::IR_NONE, self.ml_def[l as usize]);
        if d >= ir::IR_NONE - 1 {
            return false;
        }
        let rv = b.rvalue(b.stmt(d).rvalue);
        if rv.kind != ir::RV_SIMD || rv.c < ir::SIMD_CMP_EQ || rv.c > ir::SIMD_CMP_GE {
            return false;
        }
        let mut n: i64 = 0;
        let mut bt = BuiltinType::BT_VOID;
        let _ = self.vec_ty(b, b.operand(b.oper_arg(rv.a as usize)).ty, &mut n, &mut bt);
        // A comparison into mask bits (AVX-512) writes the mask itself, as `vec_plan_of` plans it.
        if self.vplan_quiet(ir::OP_SIMD + rv.c as u32, bt, BuiltinType::BT_BOOL, n).form != sp::PF_SCALAR {
            return false;
        }
        let cr = b.rvalue(b.stmt(ci).rvalue);
        let mut cn: i64 = 0;
        let mut cbt = BuiltinType::BT_VOID;
        let _ = self.vec_ty(b, b.operand(b.oper_arg((cr.a + 1) as usize)).ty, &mut cn, &mut cbt);
        let u = lane_mask_bt(bt);
        let pk = self.p();
        let pl = sp::plan(
            &pk.simd_table,
            self.fs,
            ir::OP_CMP_LANES + (rv.c - ir::SIMD_CMP_EQ) as u32,
            bt,
            u,
            n as u64,
            pk.simd_width,
        );
        let cp = sp::plan(&pk.simd_table, self.fs, ir::OP_CHOOSE_LANES, cbt, cbt, cn as u64, pk.simd_width);
        *to = lane_mask_bt(cbt);
        if pl.form == sp::PF_SCALAR || cp.form == sp::PF_SCALAR || cn != n {
            return false;
        }
        if *to == u {
            return cp.form == pl.form && cp.chunk_lanes == pl.chunk_lanes;
        }
        // A `choose` of narrower lanes takes the lane masks narrowed to its chunks.
        let mut vp = vplan_none();
        let mut cl: u64 = 0;
        let mut ch: u64 = 0;
        return lane_bytes(*to) < lane_bytes(u) && self.narrow_plan(u, *to, &pl, &mut vp, &mut cl, &mut ch) && cl == cp.chunk_lanes && ch == cp.chunks;
    }

    // The steps that narrow lane masks of `from` over the chunks of plan `pl` to lanes of `to` (into
    // `vp`), each the truncating cast entry over a pair of chunks into one, else over one chunk; the
    // final chunk lanes in `cl` and chunk count in `ch`. False when a step has no entry.
    const fn narrow_plan(
        self: &Self,
        from: BuiltinType,
        to: BuiltinType,
        pl: &sp::Plan,
        vp: &mut VPlan,
        cl: &mut u64,
        ch: &mut u64,
    ) bool {
        *cl = pl.chunk_lanes;
        *ch = pl.chunks;
        vp.nsteps = 0;
        vp.npairs = 0;
        let mut t = from;
        // Each step halves the lane width: three at most (8 bytes to 1).
        for s in 0..3u32 {
            if lane_bytes(t) == lane_bytes(to) {
                break;
            }
            let h = mask_bt_of(lane_bytes(t) / 2);
            // A pair step's operand is two 16-byte chunks (`Mangler::vec_def`'s `c`).
            let pe = pick(*ch % 2 == 0 && *cl * lane_bytes(t) == 16, self.ventry(ir::OP_CAST, t, h, *cl * 2), -1);
            let e = pick(pe >= 0, pe, self.ventry(ir::OP_CAST, t, h, *cl));
            if e < 0 {
                return false;
            }
            vp.narrow[s as usize] = e;
            if pe >= 0 {
                vp.npairs |= 1u32 << s;
                *cl *= 2;
                *ch /= 2;
            }
            vp.nsteps = s + 1;
            t = h;
        }
        return lane_bytes(t) == lane_bytes(to);
    }

    // Whether comparison result `l` (`n` lanes) reaches only one test, `x != 0` or `x == 0` (`any`,
    // Follow whole copies and at most one cast to u64 from mask local `l` (`stop_pop` stops at
    // `ML_POP`, else stops at `RV_BINARY`). Returns `(local, use_stmt, saw_cast)`, or `IR_NONE`.
    fn mask_walk(self: &mut Self, b: &ir::CoreBody, l: u32, stop_pop: bool) (u32, u32, bool) {
        let _ = self.lane_only(b, l);
        let mut x = l;
        let mut cast = false;
        for _ in 0..10 {
            let u = self.ml_use[x as usize];
            if self.ml_cnt[x as usize] != 1 || self.ml_def[x as usize] >= ir::IR_NONE - 1 || u > ML_POP || u == ML_POP && (!stop_pop || !cast) {
                return (ir::IR_NONE, ir::IR_NONE, false);
            }
            if stop_pop && u == ML_POP {
                return (x, u, cast);
            }
            let st = b.stmt(u);
            let rv = b.rvalue(st.rvalue);
            if !stop_pop && rv.kind == ir::RV_BINARY {
                return (x, u, cast);
            }
            let y = b.place(st.place).base;
            let to_u64 = rv.kind == ir::RV_CAST && !cast && self.rty_y(b, rv.target).builtin() == BuiltinType::BT_U64;
            if b.place(st.place).proj_len != 0 || self.ml_def[y as usize] != u || rv.kind != ir::RV_USE && !to_u64 {
                return (ir::IR_NONE, ir::IR_NONE, false);
            }
            cast = cast || to_u64;
            x = y;
        }
        return (ir::IR_NONE, ir::IR_NONE, false);
    }

    // `none`) or, with `all`, `x == ` or `x != ` the `n` low bits (`all`, `!all`), of its cast to u64,
    // through whole copies: each local of the chain defined once and read once. The comparison may
    // then write any value the test reads the same: 1 or 0 for `any`, the `n` bits or 0 for `all`.
    fn mask_red(self: &mut Self, b: &ir::CoreBody, l: u32, n: i64, all: &mut bool) bool {
        let (x, u, cast) = self.mask_walk(b, l, false);
        if x == ir::IR_NONE || !cast {
            return false;
        }
        let rv = b.rvalue(b.stmt(u).rvalue);
        let t = rv.c as tt::TokenType;
        let ka = b.operand(rv.a);
        let k = pick(ka.kind != ir::OP_CONST && b.place(ka.data).base == x, rv.b, rv.a);
        let mut v: u64 = 0;
        if t != tt::TokenType::EqualEqual && t != tt::TokenType::BangEqual || !self.const_u64(b, k, &mut v, 0) {
            return false;
        }
        *all = v != 0;
        return v == 0 || v == ~0u64 >> (64 - n) as u64;
    }

    // The argument local of the one `sc_popcount64` call (`count`) that comparison result `l` reaches,
    // through whole copies and one cast to u64, each local of the chain defined once and read once;
    // IR_NONE otherwise. The comparison may then write its lane count, and the call pass it through.
    fn mask_count(self: &mut Self, b: &ir::CoreBody, l: u32) u32 {
        return self.mask_walk(b, l, true).0;
    }

    // The count plan of comparison result `l` (`mask_count`): its lane-mask plan, the wrapping `+`
    // entry over its chunks (when several) and the `reduce_add` entry. False when one is missing.
    fn count_plan(self: &mut Self, b: &ir::CoreBody, l: u32, vp: &mut VPlan) bool {
        let d = self.ml_def[l as usize];
        let rv = b.rvalue(b.stmt(d).rvalue);
        if rv.kind != ir::RV_SIMD || rv.c < ir::SIMD_CMP_EQ || rv.c > ir::SIMD_CMP_GE {
            return false;
        }
        let mut n: i64 = 0;
        let mut bt = BuiltinType::BT_VOID;
        let _ = self.vec_ty(b, b.operand(b.oper_arg(rv.a as usize)).ty, &mut n, &mut bt);
        let u = lane_mask_bt(bt);
        vp.pl = self.vplan(ir::OP_CMP_LANES + (rv.c - ir::SIMD_CMP_EQ) as u32, bt, u, n);
        let cl = vp.pl.chunk_lanes;
        vp.cred = self.ventry(ir::OP_SIMD + ir::SIMD_REDUCE_ADD as u32, u, u, cl);
        vp.cadd = pick(vp.pl.chunks > 1, self.ventry(ir::OP_SIMD + ir::SIMD_WRAP_ADD as u32, u, u, cl), -1);
        vp.ones = ~0u64 >> 64 - lane_bytes(u) * 8;
        return vp.pl.form != sp::PF_SCALAR && vp.cred >= 0 && (vp.pl.chunks == 1 || vp.cadd >= 0);
    }

    // How comparison result `l` gives `count` its lane count: its bits for the population count
    // (CK_BITS); the entries' lane masks summed (CK_FOLD, `count_plan`) on aarch64, whose Neon has no
    // lane-bits instruction, or over several chunks (one chunk's bits, as wasm's `bitmask`, are
    // shorter); without a plan, the lane loop's sum (CK_SUM). Not CK_BITS only when `count` alone
    // reads it (`mask_count`).
    fn count_kind(self: &mut Self, b: &ir::CoreBody, l: u32) u8 {
        if self.mask_count(b, l) == ir::IR_NONE {
            return CK_BITS;
        }
        let mut vp = vplan_none();
        let fold = self.count_plan(b, l, &mut vp);
        if !self.simd_on || vp.pl.form == sp::PF_SCALAR {
            return CK_SUM;
        }
        return pick(fold && (self.isa().mask_fold || vp.pl.chunks > 1), CK_FOLD, CK_BITS);
    }

    // Whether call `t` is the `sc_popcount64` of a comparison's `count` that the comparison already
    // counted (`mask_count`, `count_plan`): the call then only converts its argument.
    fn counted_call(self: &mut Self, b: &ir::CoreBody, t: &ir::Terminator) bool {
        if !self.popcount_call(t) {
            return false;
        }
        let x = b.operand(b.oper_arg(t.args_start as usize));
        if x.kind == ir::OP_CONST || b.place(x.data).proj_len != 0 {
            return false;
        }
        let a = b.place(x.data).base;
        let _ = self.lane_only(b, a);
        let mut y = a;
        // Back through the copies and the cast to the comparison: ten steps at most, as `mask_count`.
        for _ in 0..10 {
            let d = self.ml_def[y as usize];
            if d >= ir::IR_NONE - 1 {
                return false;
            }
            let rv = b.rvalue(b.stmt(d).rvalue);
            if rv.kind == ir::RV_SIMD {
                return self.mask_count(b, y) == a && self.count_kind(b, y) != CK_BITS;
            }
            let o = b.operand(rv.a);
            if rv.kind != ir::RV_USE && rv.kind != ir::RV_CAST || o.kind == ir::OP_CONST || b.place(o.data).proj_len != 0 {
                return false;
            }
            y = b.place(o.data).base;
        }
        return false;
    }

    // Whether `t` calls core's `sc_popcount64` with one argument.
    const fn popcount_call(self: &Self, t: &ir::Terminator) bool {
        if t.kind != ir::TM_CALL || t.args_len != 1 || t.callee.node == NODE_NONE || t.callee.module != self.p().core_module {
            return false;
        }
        let a = self.p().module_ast_const(t.callee.module);
        let f = a.at_const(t.callee.node);
        if f.kind != NodeKind::NODE_FUNCTION {
            return false;
        }
        let sp = a.at_const(a.ext_name(t.callee.node)).as_data.name.text;
        return self.p().modules.at(t.callee.module as usize).source.as_str().slice(sp.start as usize, sp.end as usize) == "sc_popcount64";
    }

    // The value of operand `opid`: an integer constant, or a single-use temporary (`sx_inline`) of
    // an unsigned type computing one with `~`, `+`, `-`, `<<`, `>>` or a cast, in its type's width.
    fn const_u64(self: &Self, b: &ir::CoreBody, opid: ir::OperandId, out: &mut u64, depth: u32) bool {
        let op = b.operand(opid);
        if op.kind == ir::OP_CONST {
            let c = b.constant(op.data);
            *out = c.val as u64;
            return c.kind == ir::CK_INT;
        }
        if depth > 8 || op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE {
            return false;
        }
        let pl = b.place(op.data);
        if pl.proj_len != 0 || *self.sx_inline.at(pl.base as usize) == ir::IR_NONE {
            return false;
        }
        let y = self.rty_y(b, b.local(pl.base).ty);
        let bt = y.builtin();
        if y.kind != TypeKind::TYPE_BUILTIN || !bt_is_unsigned(bt) {
            return false;
        }
        let w = bt_int_width(bt, lay::target_for(self.p().arch).ptr == 4) as u64;
        let rv = b.rvalue(*self.sx_inline.at(pl.base as usize));
        let mut a: u64 = 0;
        let mut c: u64 = 0;
        if !self.const_u64(b, rv.a, &mut a, depth + 1) {
            return false;
        }
        let t = rv.c as tt::TokenType;
        if rv.kind == ir::RV_USE || rv.kind == ir::RV_CAST {
            *out = a;
        } else if rv.kind == ir::RV_UNARY && rv.b == tt::TokenType::Tilde as u32 {
            *out = ~a;
        } else if rv.kind != ir::RV_BINARY || !self.const_u64(b, rv.b, &mut c, depth + 1) {
            return false;
        } else if t == tt::TokenType::Plus || t == tt::TokenType::Minus {
            *out = pick(t == tt::TokenType::Plus, a.wrapping_add(c), a.wrapping_sub(c));
        } else if (t == tt::TokenType::LeftShift || t == tt::TokenType::RightShift) && c < w {
            *out = pick(t == tt::TokenType::LeftShift, a.wrapping_shl(c as u32), (a & ~0u64 >> 64 - w) >> c);
        } else {
            return false;
        }
        *out = *out & ~0u64 >> 64 - w;
        return true;
    }

    // One lane loop of `emit_vec_lanes` over template `t`, its result lanes in `d`. `pre` computes
    // the lanes of merged operands first (`vec_fusion`); operand `j` with `fz[j]` reads the lane
    // `sp[j]` names, another vector operand its storage lane.
    fn vec_loop(
        self: &Self,
        o: &mut String,
        t: str,
        d: str,
        sp: &[String; 3],
        lanes: &[bool; 3],
        n: i64,
        bt: BuiltinType,
        rbt: BuiltinType,
        c: u8,
        mask: bool,
        pre: str,
        fz: &[bool; 3],
    ) {
        // A loop of 8 lanes or more that updates an operand in place (an accumulator) with more than an
        // operator on its lanes unrolls by eight at most (`__SC_LANES`): the accumulators stay in
        // memory, not in a register per lane (a JIT such as wasmtime's spills them). Another unrolls
        // whole, so one that packs or reads mask bits has constant shifts.
        let bits = mask || c == ir::SIMD_CHOOSE && !fz[0];
        let acc = lanes[0] && !fz[0] && sp[0].as_str() == d || lanes[1] && !fz[1] && sp[1].as_str() == d;
        let work = fz[0] || fz[1] || fz[2] || t.len() > 40;
        o.format_into(
            "  {}for (uint32_t __sc_i = 0; __sc_i < {}; __sc_i++) {{ {}",
            pick(n >= 8 && !bits && acc && work, "__SC_LANES ", ""),
            n,
            pre,
        );
        // Each vector operand's lane in a local: one read, and no self-comparison when two operands
        // are one variable.
        let mut a: [String; 3] = [String::new(), String::new(), String::new()];
        let lnames: [str; 3] = ["a", "b", "c"];
        for j in 0..3usize {
            if lanes[j] && fz[j] {
                a[j].push_string(&sp[j]); // a merged operand's lane, already in a local
            } else if lanes[j] {
                let ty = lane_c(pick(j == 1 && c == ir::SIMD_CAST_CHANGED, rbt, bt));
                o.format_into("{} __sc_{} = {}.l[__sc_i]; ", ty, lnames[j], sp[j].as_str());
                a[j].format_into("__sc_{}", lnames[j]);
            } else {
                a[j].push_string(&sp[j]);
            }
        }
        let dx = format("{}{}", d, pick(mask, "", ".l[__sc_i]"));
        // A `choose` of a merged comparison reads the lane's truth, not its bit.
        let ct = pick(c == ir::SIMD_CHOOSE && fz[0], "$d = $a ? $b : $c;", t);
        self.tpl_expand(o, ct, &dx, &a, bt, rbt);
        o.push_str(" }\n");
    }

    // Template `t` of a lane operation over lanes of `bt` (result lanes `rbt`) with `$d` spelled `dx`
    // and operands `$a`, `$b`, `$c` spelled `a`.
    fn tpl_expand(self: &Self, o: &mut String, t: str, dx: str, a: &[String; 3], bt: BuiltinType, rbt: BuiltinType) {
        let w = self.int_bits(bt);
        // The integer side of a conversion between a float and an integer: its exact float range.
        let ib = pick(bt == BuiltinType::BT_F32 || bt == BuiltinType::BT_F64, rbt, bt);
        let iw = self.int_bits(ib) - pick(int_signed(ib), 1i64, 0i64);
        let mut i: usize = 0;
        while i < t.len() {
            let ch = t.byte_at(i);
            i += 1;
            if ch != b'$' {
                o.push_byte(ch);
                continue;
            }
            let k = t.byte_at(i);
            i += 1;
            if k >= b'a' && k <= b'c' {
                o.push_string(&a[(k - b'a') as usize]);
            } else if k == b'd' {
                o.push_str(dx);
            } else if k == b'T' || k == b'R' {
                o.push_str(lane_c(pick(k == b'T', bt, rbt)));
            } else if k == b'U' || k == b'P' {
                o.push_str(
                    if w == 8 && k == b'U' {
                        "uint8_t"
                    } else if w == 16 && k == b'U' {
                        "uint16_t"
                    } else if w <= 32 {
                        "uint32_t"
                    } else {
                        "uint64_t"
                    },
                );
            } else if k == b'W' {
                o.push_u64(w as u64);
            } else if k == b'X' || k == b'Y' {
                o.push_str(lane_limit(bt, k == b'Y'));
            } else if k == b'x' || k == b'y' {
                o.push_str(lane_limit(rbt, k == b'y'));
            } else if k == b'L' {
                o.push_str(mbe::if_s(int_signed(ib), "-0x1p", "0"));
                if int_signed(ib) {
                    o.push_u64(iw as u64);
                }
            } else if k == b'H' {
                o.format_into("0x1p{}", iw);
            } else if k == b'N' {
                o.push_str(bt_name(rbt));
            } else if k == b'F' {
                o.push_str(mbe::if_s(bt == BuiltinType::BT_F32, "f", ""));
            }
        }
    }

    // `[T; N]` to `Simd<T, N>` or back (`CAST_SIMD_ARRAY`): the vector's compound literal for an
    // array literal or repeat (`vec_literals`), else a lane loop, as C assigns no array.
    fn emit_vec_cast_store(self: &mut Self, o: &mut String, b: &ir::CoreBody, s: &ir::Statement, rv: &ir::Rvalue) bool {
        let to_vec = self.rty_y(b, rv.target).kind == TypeKind::TYPE_SIMD;
        let x = b.operand(rv.a);
        if to_vec && x.kind != ir::OP_CONST && *self.sx_inline.at(b.place(x.data).base as usize) != ir::IR_NONE {
            let lv = b.rvalue(*self.sx_inline.at(b.place(x.data).base as usize));
            let mut n: i64 = 0;
            let mut bt = BuiltinType::BT_VOID;
            let _ = self.vec_ty(b, rv.target, &mut n, &mut bt);
            o.push_str("  ");
            let mut ok = self.emit_place(b, s.place, o);
            o.push_str(" = (");
            ok = ok && self.ty_c(b.module, rv.target, "", o);
            o.push_str("){ .l = { ");
            let mut e = self.sget();
            for i in 0..n as u32 {
                if i != 0 {
                    o.push_str(", ");
                }
                if lv.kind == ir::RV_REPEAT && i == 0 {
                    ok = ok && self.emit_operand(b, lv.a, &mut e);
                } else if lv.kind != ir::RV_REPEAT {
                    e.clear();
                    ok = ok && self.emit_operand(b, b.oper_arg((lv.a + i) as usize), &mut e);
                }
                o.push_string(&e);
            }
            self.sput(e);
            o.push_str(" } };\n");
            return ok;
        }
        let mut n: i64 = 0;
        let mut bt = BuiltinType::BT_VOID;
        let _ = self.vec_ty(b, pick(to_vec, rv.target, x.ty), &mut n, &mut bt);
        let mut a = self.sget();
        let mut ok = if x.kind == ir::OP_COPY || x.kind == ir::OP_MOVE {
            self.emit_place(b, x.data, &mut a)
        } else {
            self.emit_operand(b, rv.a, &mut a)
        };
        o.format_into("  for (uint32_t __sc_i = 0; __sc_i < {}; __sc_i++) ", n);
        ok = ok && self.emit_place(b, s.place, o);
        o.format_into(
            "{} = {}{};\n",
            pick(to_vec, ".l[__sc_i]", "[__sc_i]"),
            a.as_str(),
            pick(to_vec, "[__sc_i]", ".l[__sc_i]"),
        );
        self.sput(a);
        return ok;
    }

    // `memcpy(&dst, src, sizeof(T[n]));` for fixed-array place `src`. The source is spelled without
    // `&` and sized by its type, not by `sizeof(src)`: an array parameter is a pointer in C. The
    // type is the source's: a designated literal's temp holds only the spelled elements, and the
    // caller zero-fills the rest of `dst`.
    fn emit_array_copy(self: &mut Self, o: &mut String, b: &ir::CoreBody, dst: &String, src: ir::PlaceId) bool {
        o.push_str("  memcpy(&");
        o.push_string(dst);
        o.push_str(", ");
        let mut ok = self.emit_place(b, src, o);
        o.push_str(", sizeof(");
        if self.arr_n(b, b.place(src).ty) > 0 {
            ok = ok && self.ty_c(b.module, b.place(src).ty, "", o);
        } else {
            o.push_string(dst);
        }
        o.push_str("));\n");
        return ok;
    }

    // `[v; N]` with a small constant count unrolls to element stores (the count operand id rides
    // rv.b); larger repeats stay unfrozen.
    fn emit_repeat_stores(self: &mut Self, o: &mut String, b: &ir::CoreBody, s: &ir::Statement, rv: &ir::Rvalue) bool {
        let cnt = b.operand(rv.b);
        let mut cv: i64 = 0 - 1;
        if cnt.kind == ir::OP_CONST {
            let c0 = b.constant(cnt.data);
            if c0.kind == ir::CK_INT && c0.val >= 0 {
                cv = c0.val;
            }
        }
        if cv < 0 {
            // A symbolic count (a named const or const-generic): the DESTINATION's array length
            // IS the count by typing.
            let nR = self.arr_n(b, b.place(s.place).ty);
            if nR > 0 {
                cv = nR;
            }
        }
        if cv < 0 {
            return self.fail("repeat-count");
        }
        let mut base = self.sget();
        let mut el = self.sget();
        let mut ok = self.emit_place(b, s.place, &mut base);
        // C cannot assign an array: an array element (`[[v; M]; N]`) is copied into each slot.
        let eop = b.operand(rv.a);
        if (eop.kind == ir::OP_COPY || eop.kind == ir::OP_MOVE) && self.arr_n(b, b.place(eop.data).ty) > 0 {
            let lim = if cv <= 16 {
                cv
            } else {
                1
            };
            if cv > 16 {
                o.push_str("  for (size_t __ri = 0; __ri < ");
                o.push_i64(cv);
                o.push_str("; __ri++) {\n");
            }
            for i in 0..lim {
                el.clear();
                el.push_string(&base);
                el.push_str("[");
                if cv <= 16 {
                    el.push_u64(i as u64);
                } else {
                    el.push_str("__ri");
                }
                el.push_str("]");
                ok = ok && self.emit_array_copy(o, b, &el, eop.data);
            }
            if cv > 16 {
                o.push_str("  }\n");
            }
            self.sput(base);
            self.sput(el);
            return ok;
        }
        ok = ok && self.emit_operand(b, rv.a, &mut el);
        if ok && cv <= 16 {
            for i in 0..cv {
                o.push_str("  ");
                o.push_string(&base);
                o.push_str("[");
                o.push_u64(i as u64);
                o.push_str("] = ");
                o.push_string(&el);
                o.push_str(";\n");
            }
        } else if ok {
            o.push_str("  for (size_t __ri = 0; __ri < ");
            o.push_i64(cv);
            o.push_str("; __ri++) { ");
            o.push_string(&base);
            o.push_str("[__ri] = ");
            o.push_string(&el);
            o.push_str("; }\n");
        }
        self.sput(base);
        self.sput(el);
        return ok;
    }

    // Step `(rm, rt)` through up to 4 pointer/reference levels while the pointee resolves; returns the
    fn peel_refs_in(self: &Self, rm: &mut ModuleId, rt: &mut TypeId, fallback: bool) u32 {
        let mut levels: u32 = 0;
        while levels < 4 {
            let y = *self.p().module_ast_const(*rm).type_at(*rt);
            if y.kind != TypeKind::TYPE_POINTER && y.kind != TypeKind::TYPE_REFERENCE {
                break;
            }
            let mut nm = *rm;
            let mut nt = y.as_data.elem;
            if self.mg.resolve(*rm, y.as_data.elem, &mut nm, &mut nt) {
                *rm = nm;
                *rt = nt;
            } else if fallback {
                *rt = y.as_data.elem;
            } else {
                break;
            }
            levels += 1;
        }
        return levels;
    }

    // levels peeled.
    fn peel_refs(self: &Self, rm: &mut ModuleId, rt: &mut TypeId) u32 {
        return self.peel_refs_in(rm, rt, false);
    }

    // Peel pointer/reference indirection of the resolved type `(rm, rt)` ahead of a member access,
    // leaving it at the aggregate. Returns true when at least one level was peeled, so the caller
    // spells the final access with `->` (which folds in that last dereference); the outer levels
    // wrap as `(*..)`. False -> a direct value member spelled with `.`.
    fn place_field_arrow(self: &Self, rm: &mut ModuleId, rt: &mut TypeId, dst: &mut String, mk: usize) bool {
        let levels = self.peel_refs_in(rm, rt, true);
        if levels == 0 {
            return false;
        }
        for _k in 0..levels - 1 {
            dst.insert_str(mk, "(*");
            dst.push_str(")");
        }
        return true;
    }

    // True when local `l` spells as its own declared C local (not a forwarded call, a static, or
    // a captured-environment member).
    const fn plain_local(self: &Self, b: &ir::CoreBody, l: u32) bool {
        return !*self.sx_call_fwd.at(l as usize) && b.local(l).storage != ir::LS_STATIC_REF && !(self.cap_on && l >= self.cap_base && l as usize < self.cap_base as usize + self.cap_off.len());
    }

    fn emit_place(self: &mut Self, b: &ir::CoreBody, pid: ir::PlaceId, dst: &mut String) bool {
        return self.emit_place_lim(b, pid, b.place(pid).proj_len, dst);
    }

    // Local `l`'s forwarded call text (see sx_call_fwd).
    fn call_str_spell(self: &Self, l: u32, dst: &mut String) {
        let off = self.sx_cs_off[l as usize] as usize;
        let ln = self.sx_cs_len[l as usize] as usize;
        dst.push_str(self.sx_cs_pool.as_str().slice(off, off + ln));
    }

    // The base spelling of local `base` straight into `dst`: forwarded-call parens, static/const
    // symbols (with the demand-time stub record), captured-env members, or the local's C name.
    fn emit_place_base(self: &mut Self, b: &ir::CoreBody, base: u32, dst: &mut String) bool {
        let d0 = dst.len();
        if *self.sx_call_fwd.at(base as usize) {
            self.fwd_spelled += 1;
            dst.push_str("(");
            self.call_str_spell(base, dst);
            dst.push_str(")");
        } else if b.local(base).storage == ir::LS_STATIC_REF {
            let item = b.local(base).item;
            // Its `extern` declaration names an incomplete type; a value use needs the definition.
            self.mg.need_ty(b.module, b.local(base).ty);
            // A CONST-GENERIC parameter bound by the active instantiation is a literal, not a symbol.
            let mut cv8: i64 = 0;
            let mut bt8 = BuiltinType::BT_COUNT;
            let folded = self.mg.fold_param(item.module, item.node, &mut cv8, &mut bt8);
            if folded {
                // i64::MIN has no C literal, and a u64 argument above i64::MAX is stored negative.
                if bt_is_unsigned(bt8) && cv8 < 0 {
                    dst.push_u64(cv8 as u64);
                    dst.push_str("ULL");
                } else if cv8 as u64 == 0x8000000000000000u64 {
                    dst.push_str("(-9223372036854775807LL - 1)");
                } else {
                    dst.push_i64(cv8);
                }
            }
            if !folded && (item.node == NODE_NONE || !self.mg.const_sym(item.module, item.node, dst)) {
                return self.fail("static-sym");
            }
            if self.collect_demand && !folded {
                let h = self.stat_key(fnv(dst.as_str().slice(d0, dst.len())), item);
                if self.mg.is_zst(b.module, b.local(base).ty) {
                    // Zero-sized const/static: no stub and no definition entry queue (value reads
                    // are erased; an address binds to the sentinel before this spelling is reached).
                } else {
                    let fresh = !self.stat_seen.contains(&h);
                    if self.mg.rec_on && self.mg.rec_dup_once(h ^ 8) {
                        let mut ev = mbe::RecEv::blank(mbe::RK_STAT);
                        ev.h = h;
                        ev.a = b.module;
                        ev.b = item.module;
                        ev.c = item.node;
                        ev.d = b.local(base).ty;
                        ev.s1.push_str(dst.as_str().slice(d0, dst.len()));
                        self.mg.rec.push(ev);
                    }
                    if fresh {
                        let mut symb = self.sget();
                        symb.push_str(dst.as_str().slice(d0, dst.len()));
                        let none = Vector::<mbe::MSub>::new();
                        let ok = self.stat_demand(h, b.module, item, b.local(base).ty, &symb, &none);
                        self.sput(symb);
                        if !ok && self.is_tls(item) {
                            return self.fail("tls-accessor");
                        }
                    }
                }
            }
            if !folded && self.is_tls(item) {
                // A thread-local is reached through its accessor (`tls_accessor`).
                dst.insert_str(d0, "(*");
                dst.push_str("__tls())");
            }
        } else if self.cap_on && base >= self.cap_base && base as usize < self.cap_base as usize + self.cap_off.len() {
            let k = base - self.cap_base;
            let cs = (*self.cap_off.at(k as usize)) as usize;
            let mutated = (self.cap_mut >> k as u64 & 1u64) != 0;
            dst.push_str(mbe::if_s(mutated, "(*__env->", "__env->"));
            dst.push_str(self.cap_pool.as_str().slice(cs, cs + (*self.cap_len.at(k as usize)) as usize));
            dst.push_str(mbe::if_s(mutated, ")", ""));
        } else {
            self.lspell(base, dst);
        }
        return true;
    }

    // Emit a place applying only its first `lim` projections. `&*p` collapses to `p` by emitting the
    // dereferenced place with its trailing deref dropped (lim = proj_len - 1), which the address-of
    // rvalue then spells without the `&`.
    fn emit_place_lim(self: &mut Self, b: &ir::CoreBody, pid: ir::PlaceId, lim: u32, dst: &mut String) bool {
        let pl = b.place(pid);
        // A folded address local (`fold_addresses`): its dereference is the place it addresses.
        let fa = self.folded_address(b, pl.base);
        if lim == 0 {
            if fa != ir::IR_NONE {
                // The address itself (`&*p`'s `p`).
                dst.push_str("(");
                let oka = self.emit_rvalue(b, *self.sx_inline.at((*self.sx_coal.at(pl.base as usize)) as usize), dst);
                dst.push_str(")");
                return oka;
            }
            // No projections, no wraps: the base spells straight into the destination.
            return self.emit_place_base(b, pl.base, dst);
        }
        // Wraps (`(*..)`, `(&..)`) insert their opener at `mk`: the place text so far is the tail
        // of the destination, short enough to shift.
        let mk = dst.len();
        let mut i0: u32 = 0;
        let mut pre = b.local(pl.base).ty;
        if fa != ir::IR_NONE {
            if !self.emit_place(b, fa, dst) {
                return false;
            }
            i0 = 1;
            pre = b.proj(pl.proj_start).ty;
        } else if !self.emit_place_base(b, pl.base, dst) {
            return false;
        }
        let mut ok = true;
        let mut pend_arrow = false; // a deferred deref whose member access folds it into `->`
        for i in i0..lim {
            if !ok {
                break;
            }
            let pj = b.proj(pl.proj_start + i);
            if pj.kind == ir::PJ_DEREF {
                // `(*p).f` reads worse than `p->f`: when this deref feeds directly into a member
                // access, defer it so the field/downcast spells the arrow instead of wrapping `(*..)`.
                let nxt = if i + 1 < lim {
                    b.proj(pl.proj_start + i + 1).kind
                } else {
                    0 as u8
                };
                if nxt == ir::PJ_FIELD || nxt == ir::PJ_DOWNCAST {
                    pend_arrow = true;
                } else {
                    self.mg.need_ty(b.module, pj.ty);
                    dst.insert_str(mk, "(*");
                    dst.push_str(")");
                    if self.mg.ptr_wraps(b.module, pj.ty) {
                        // The pointer names the array's wrapper struct (`Mangler::ptr_wraps`).
                        dst.push_str(".e");
                    }
                }
            } else if pj.kind == ir::PJ_FIELD || pj.kind == ir::PJ_DOWNCAST {
                let mut arrow = pend_arrow;
                pend_arrow = false;
                let mut fm = b.module;
                let mut ft = pre;
                self.rty(b, pre, &mut fm, &mut ft);
                if !arrow {
                    arrow = self.place_field_arrow(&mut fm, &mut ft, dst, mk);
                }
                // A member access needs the complete aggregate: a declared local's declaration
                // and an enclosing member's definition already give it, everything else records it.
                if arrow || i == 0 && !self.plain_local(b, pl.base) {
                    self.mg.need_ty(fm, ft);
                }
                dst.push_str(mbe::if_s(arrow, "->", "."));
                if pj.kind == ir::PJ_DOWNCAST {
                    dst.push_str("payload.");
                }
                if pj.sub == NODE_NONE {
                    // Positional payload/tuple member: the emitted C names it `_<index>`.
                    dst.push_str("_");
                    dst.push_u64(pj.data);
                } else {
                    let am = self.agg_module_res(fm, ft);
                    let fa = self.p().module_ast_const(am);
                    let sn = fa.at_const(pj.sub);
                    if pj.kind == ir::PJ_DOWNCAST {
                        self.mg.ident(am, fa.at_const(sn.as_data.variant.name).as_data.name.text, dst);
                    } else {
                        self.mg.field_ident(am, pj.sub, dst);
                    }
                }
            } else if pj.kind == ir::PJ_INDEX_CONST || pj.kind == ir::PJ_INDEX_OP {
                // Container instances index through their storage member: Array wraps a C array
                // in `data`, Vector/Slice/SliceMut hold a `ptr`; indexing auto-derefs references.
                let mut rm2 = b.module;
                let mut rt2 = pre;
                self.rty(b, pre, &mut rm2, &mut rt2);
                let mut g2 = 0;
                while g2 < 4 {
                    let py2 = *self.p().module_ast_const(rm2).type_at(rt2);
                    if py2.kind == TypeKind::TYPE_POINTER {
                        // Raw pointers ARE element storage: C subscripts them directly.
                        break;
                    }
                    if py2.kind != TypeKind::TYPE_REFERENCE {
                        break;
                    }
                    let el2 = py2.as_data.elem;
                    let mut nm2 = rm2;
                    let mut nt2 = el2;
                    if !self.mg.resolve(rm2, el2, &mut nm2, &mut nt2) {
                        break;
                    }
                    let ek2 = self.p().module_ast_const(nm2).type_at(nt2).kind;
                    let mut hop = ek2 == TypeKind::TYPE_ARRAY || ek2 == TypeKind::TYPE_SIMD;
                    if ek2 == TypeKind::TYPE_INSTANCE {
                        let a3 = self.p().module_ast_const(nm2);
                        let it3 = *a3.instance(a3.type_at(nt2).as_data.inst);
                        hop = self.is_prelude(it3.module, it3.decl, "Array") || self.is_prelude(
                            it3.module,
                            it3.decl,
                            "Vector",
                        ) || self.is_prelude(it3.module, it3.decl, "Slice") || self.is_prelude(
                            it3.module,
                            it3.decl,
                            "SliceMut",
                        );
                    }
                    if !hop {
                        // Raw pointer arithmetic subscripts the pointer itself.
                        break;
                    }
                    dst.insert_str(mk, "(*");
                    dst.push_str(")");
                    rm2 = nm2;
                    rt2 = nt2;
                    g2 += 1;
                }
                // Subscripting scales by the complete element type.
                self.mg.need_ty(b.module, pj.ty);
                if self.mg.is_zst(rm2, rt2) && !self.mg.is_zst(b.module, pj.ty) {
                    // A zero-length array has no storage: the subscript (never executed, the bounds
                    // check fails first) addresses its element type at the sentinel.
                    dst.truncate(mk);
                    dst.push_str("((");
                    ok = self.ty_c(b.module, pj.ty, "*", dst);
                    dst.push_str(")");
                    ok = ok && self.zst_sentinel_ref(rm2, rt2, dst);
                    dst.push_str(")[");
                    if pj.kind == ir::PJ_INDEX_CONST {
                        dst.push_u64(pj.data);
                    } else {
                        ok = ok && self.emit_operand(b, pj.data, dst);
                    }
                    dst.push_str("]");
                    pre = pj.ty;
                    continue;
                }
                // Checks are explicit Core IR operations (IN_BOUNDS); the emitter only addresses.
                let a2 = self.p().module_ast_const(rm2);
                // Pointer storage (a raw pointer, `.ptr`) of arrays names their wrapper struct.
                let mut wrapped = a2.type_at(rt2).kind == TypeKind::TYPE_POINTER;
                if a2.type_at(rt2).kind == TypeKind::TYPE_INSTANCE {
                    let it2 = *a2.instance(a2.type_at(rt2).as_data.inst);
                    let arr_st = self.is_prelude(it2.module, it2.decl, "Array");
                    dst.push_str(mbe::if_s(arr_st, ".data", ".ptr"));
                    wrapped = !arr_st;
                } else if self.is_str_ty(rm2, rt2) {
                    dst.push_str(".ptr");
                } else if a2.type_at(rt2).kind == TypeKind::TYPE_SIMD {
                    // `((T *)&v)[i]`: a lane of a register-sized vector has no address of its own.
                    let mut pre = String::from_str("((");
                    ok = self.ty_c(b.module, pj.ty, "*", &mut pre);
                    pre.push_str(")&");
                    dst.insert_str(mk, &pre);
                    dst.push_str(")");
                }
                dst.push_str("[");
                if pj.kind == ir::PJ_INDEX_CONST {
                    dst.push_u64(pj.data);
                } else {
                    ok = self.emit_operand(b, pj.data, dst);
                }
                dst.push_str("]");
                if wrapped && self.mg.ptr_wraps(b.module, pj.ty) {
                    dst.push_str(".e");
                }
            } else {
                ok = self.fail("projection");
            }
            pre = pj.ty;
        }
        return ok;
    }

    fn emit_operand(self: &mut Self, b: &ir::CoreBody, opid: ir::OperandId, dst: &mut String) bool {
        if self.sx_nest == RENDER_NEST_MAX {
            return self.fail("nesting");
        }
        self.sx_nest += 1;
        let ok = self.emit_operand_i(b, opid, dst);
        self.sx_nest -= 1;
        return ok;
    }

    fn emit_operand_i(self: &mut Self, b: &ir::CoreBody, opid: ir::OperandId, dst: &mut String) bool {
        let op = b.operand(opid);
        if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
            let pl = b.place(op.data);
            if pl.proj_len == 0 && *self.sx_inline.at(pl.base as usize) != ir::IR_NONE {
                return self.emit_rvalue(b, *self.sx_inline.at(pl.base as usize), dst);
            }
            if pl.proj_len == 0 && *self.sx_call_fwd.at(pl.base as usize) {
                self.fwd_spelled += 1;
                self.call_str_spell(pl.base, dst);
                return true;
            }
            return self.emit_place(b, op.data, dst);
        }
        if op.kind != ir::OP_CONST {
            return self.fail("operand");
        }
        return self.emit_const(b, op.data, dst);
    }

    // Resolve a binary operand's VALUE type, peeling one reference (operator position auto-derefs;
    // the C operand is then a pointer). True = a reference was peeled.
    fn bin_op_ty(self: &mut Self, b: &ir::CoreBody, opid: ir::OperandId, rm: &mut ModuleId, rt: &mut TypeId) bool {
        let op = b.operand(opid);
        *rm = b.module;
        *rt = op.ty;
        self.rty(b, op.ty, rm, rt);
        let y = *self.p().module_ast_const(*rm).type_at(*rt);
        if y.kind == TypeKind::TYPE_REFERENCE {
            let em = *rm;
            let mut nm = em;
            let mut nt = y.as_data.elem;
            if self.mg.resolve(em, y.as_data.elem, &mut nm, &mut nt) {
                *rm = nm;
                *rt = nt;
                return true;
            }
        }
        return false;
    }

    fn emit_op_d(self: &mut Self, b: &ir::CoreBody, opid: ir::OperandId, deref: bool, dst: &mut String) bool {
        if deref {
            dst.push_str("(*");
            let ok = self.emit_operand(b, opid, dst);
            dst.push_str(")");
            return ok;
        }
        return self.emit_operand(b, opid, dst);
    }

    // The function that computes scalar binary `rv` where the C operator lacks the language's meaning,
    // or "". A float `%` is `fmod`/`fmodf` (the sign of the dividend, as the language defines it). An
    // integer operation returns its super_rt.h helper `__sc_<op>_<bt>` and sets `bt`: `+ - *` (overflow
    // traps or wraps by build), signed `<<` (C leaves shifting into the sign undefined), narrow
    // unsigned `<<` (C computes it in int, the helper truncates), and `/ % >>` and wide unsigned `<<`
    // unless a constant right operand rules their trap out (a nonzero divisor other than a signed -1, a
    // count below the width).
    // The total-order key function of comparison `rv` of a type parameter's values (`ir::generic_cmp`)
    // that are floats (`rm`, `rt`: their type in the instance), else "".
    fn total_key_fn(self: &Self, rv: &ir::Rvalue, rm: ModuleId, rt: TypeId) str<'static> {
        if !ir::generic_cmp(rv) {
            return "";
        }
        let y = *self.p().module_ast_const(rm).type_at(rt);
        if y.kind != TypeKind::TYPE_BUILTIN {
            return "";
        }
        let bt = y.builtin();
        return if bt == BuiltinType::BT_F32 {
            "__sc_tkey_f32"
        } else if bt == BuiltinType::BT_F64 {
            "__sc_tkey_f64"
        } else {
            ""
        };
    }

    fn arith_fn(self: &mut Self, b: &ir::CoreBody, rv: &ir::Rvalue, bt: &mut BuiltinType) str<'static> {
        let mut rm = b.module;
        let mut rt = TYPE_NONE;
        let _ = self.bin_op_ty(b, rv.a, &mut rm, &mut rt);
        let t = rv.c as tt::TokenType;
        let y = *self.p().module_ast_const(rm).type_at(rt);
        if y.kind != TypeKind::TYPE_BUILTIN {
            return "";
        }
        *bt = y.builtin();
        if t != tt::TokenType::LeftShift && t != tt::TokenType::RightShift && t != tt::TokenType::LeftShiftEqual && t != tt::TokenType::RightShiftEqual {
            // An operand the checker widened (`i32 * i64`) computes at the result's width: a shift
            // keeps its left operand's type, every other scalar operator has the result's.
            let ty = self.rty_y(b, rv.target);
            if ty.kind == TypeKind::TYPE_BUILTIN {
                *bt = ty.builtin();
            }
        }
        let op = switch t {
            Plus | PlusEqual => "add",
            Minus | MinusEqual => "sub",
            Star | StarEqual => "mul",
            Slash | SlashEqual => "div",
            Percent | PercentEqual => "rem",
            LeftShift | LeftShiftEqual => "shl",
            RightShift | RightShiftEqual => "shr",
            _ => "",
        };
        if op == "rem" && (*bt == BuiltinType::BT_F32 || *bt == BuiltinType::BT_F64) {
            return mbe::if_s(*bt == BuiltinType::BT_F32, "fmodf", "fmod");
        }
        let signed = int_signed(*bt);
        let narrow = *bt == BuiltinType::BT_U8 || *bt == BuiltinType::BT_U16;
        if op.len() == 0 || !signed && !bt_is_unsigned(*bt) {
            return "";
        }
        if op == "add" || op == "sub" || op == "mul" || op == "shl" && (signed || narrow) {
            return op;
        }
        let ro = b.operand(rv.b);
        if ro.kind == ir::OP_CONST {
            // The exact value (`val` holds only a plain decimal spelling): a hex `0x40` shift count
            // must reach the checked helper.
            let c = b.constant(ro.data);
            let mut v: i64 = 0;
            if c.kind == ir::CK_INT && c.int_value(self.const_src(b, &c), &mut v) {
                if op == "div" || op == "rem" {
                    if v != 0 && !(signed && v == -1) {
                        return "";
                    }
                } else if v >= 0 && v < self.int_bits(*bt) {
                    return "";
                }
            }
        }
        return op;
    }

    // The width in bits of integer builtin `bt` on the target.
    const fn int_bits(self: &Self, bt: BuiltinType) i64 {
        return switch bt {
            BT_I8 | BT_U8 => 8,
            BT_I16 | BT_U16 => 16,
            BT_I32 | BT_U32 => 32,
            BT_ISIZE | BT_USIZE => lay::target_for(self.p().arch).ptr as i64 * 8,
            _ => 64,
        };
    }

    // Set `s` to every value of integer builtin `bt` and its C type after integer promotion (a type
    // narrower than `int` promotes to `int`); false when `bt` is no integer. `char` is unsigned.
    const fn cmp_side_ty(self: &Self, bt: BuiltinType, s: &mut CmpSide) bool {
        let uns = bt_is_unsigned(bt) || bt == BuiltinType::BT_CHAR;
        if !uns && !int_signed(bt) {
            return false;
        }
        let w = if bt == BuiltinType::BT_CHAR {
            8
        } else {
            self.int_bits(bt)
        };
        s.uns = uns;
        s.konst = false;
        if uns {
            s.lo = 0;
            s.hi = if w == 64 {
                0 - 1
            } else {
                (1i64 << w) - 1
            };
        } else if w == 64 {
            // Spelled without i64::MIN/MAX: the released compiler that bootstraps this source has no
            // builtin limits.
            s.hi = 0x7FFFFFFFFFFFFFFF;
            s.lo = 0 - s.hi - 1;
        } else {
            s.lo = 0 - (1i64 << w - 1);
            s.hi = (1i64 << w - 1) - 1;
        }
        s.c_uns = uns && w >= 32;
        s.c_w = if w < 32 {
            32u32
        } else {
            w as u32
        };
        return true;
    }

    // Integer comparison operand `opid` as C reads it (CmpSide); false when it is no integer. A
    // constant spelling (a literal, a bound const-generic parameter, an inlined copy of either) has
    // one value in the C type of its spelling. Any other operand ranges over its type, seen through
    // inlined copies and value-preserving numeric casts, as the C compiler sees through them.
    fn cmp_side(self: &mut Self, b: &ir::CoreBody, opid: ir::OperandId, s: &mut CmpSide) bool {
        let op = b.operand(opid);
        if op.kind == ir::OP_CONST {
            let c = b.constant(op.data);
            if c.kind != ir::CK_INT || c.ty != TYPE_NONE && self.rty_y(b, c.ty).kind != TypeKind::TYPE_BUILTIN {
                return false;
            }
            // The spelling of emit_int: `(char)` below int, a parenthesized long long MIN, or the
            // suffix of int_suffix.
            let bt = self.int_builtin(b, c.ty);
            let uns = bt_is_unsigned(bt) || bt == BuiltinType::BT_CHAR;
            if bt != BuiltinType::BT_VOID && !uns && !int_signed(bt) {
                return false;
            }
            let mut v: i64 = 0;
            if !c.int_value(self.const_src(b, &c), &mut v) {
                return false;
            }
            let sfx = self.int_suffix(bt);
            s.konst = true;
            s.lo = v;
            s.hi = v;
            s.uns = uns;
            s.c_uns = sfx != "LL";
            s.c_w = pick(sfx == "U" || bt == BuiltinType::BT_CHAR && v > 127, 32u32, 64u32);
            return true;
        }
        let pl = b.place(op.data);
        if pl.proj_len == 0 && !*self.sx_call_fwd.at(pl.base as usize) {
            let ri = *self.sx_inline.at(pl.base as usize);
            if ri != ir::IR_NONE {
                let rv = b.rvalue(ri);
                if rv.kind == ir::RV_USE {
                    return self.cmp_side(b, rv.a, s);
                }
                if rv.kind == ir::RV_UNARY && (rv.b as u8) as tt::TokenType == tt::TokenType::Tilde {
                    // `~c` at a type C computes it at (`~0usize` is `~0ULL`); a narrow unsigned `~`
                    // spells a helper call.
                    let ub = self.int_builtin(b, b.operand(rv.a).ty);
                    let spelled = int_signed(ub) || bt_is_unsigned(ub) && self.int_bits(ub) >= 32;
                    if spelled && self.cmp_side(b, rv.a, s) && s.konst {
                        s.lo = if s.uns && self.int_bits(ub) == 32 {
                            ~s.lo & 0xFFFFFFFFi64
                        } else {
                            ~s.lo
                        };
                        s.hi = s.lo;
                        return true;
                    }
                }
                if rv.kind == ir::RV_LEN {
                    let n = self.arr_n(b, b.place(rv.a).ty);
                    if n >= 0 {
                        s.set_dec(n, true);
                        return true;
                    }
                }
                if rv.kind == ir::RV_CAST && rv.b == ir::CAST_NUMERIC {
                    let tb = self.int_builtin(b, rv.target);
                    if !self.cmp_side_ty(tb, s) {
                        return false;
                    }
                    let mut src = *s;
                    if !self.cmp_side(b, rv.a, &mut src) {
                        return true;
                    }
                    if src.konst {
                        // C converts a constant to the target type: its value modulo 2^width, read
                        // in the target's signedness.
                        let w = if tb == BuiltinType::BT_CHAR {
                            8
                        } else {
                            self.int_bits(tb)
                        };
                        s.set_val(wrap_to(src.lo, w, s.uns));
                    } else if exact_cmp(s.lo, s.uns, src.lo, src.uns) <= 0 && exact_cmp(src.hi, src.uns, s.hi, s.uns) <= 0 {
                        s.lo = src.lo;
                        s.hi = src.hi;
                        s.uns = src.uns;
                    }
                    return true;
                }
                if rv.kind == ir::RV_BINARY {
                    // A C operator over two constants (`~0ULL >> 1`) is a constant too. arith_fn
                    // spells `+`, `-`, `*` and every division or shift C could leave undefined as a
                    // helper call instead.
                    let mut ab = BuiltinType::BT_VOID;
                    let mut l = *s;
                    let mut r = *s;
                    if self.arith_fn(b, &rv, &mut ab).len() == 0 && self.cmp_side(b, rv.a, &mut l) && l.konst && self.cmp_side(
                        b,
                        rv.b,
                        &mut r,
                    ) && r.konst && c_const_op(rv.c as tt::TokenType, &l, &r, s) {
                        return true;
                    }
                }
            } else if b.local(pl.base).storage == ir::LS_STATIC_REF {
                let item = b.local(pl.base).item;
                let mut v: i64 = 0;
                let mut vbt = BuiltinType::BT_COUNT;
                if self.mg.fold_param(item.module, item.node, &mut v, &mut vbt) {
                    s.set_dec(v, bt_is_unsigned(vbt));
                    return true;
                }
            }
        }
        let mut rm = b.module;
        let mut rt = TYPE_NONE;
        let _ = self.bin_op_ty(b, opid, &mut rm, &mut rt);
        let y = *self.p().module_ast_const(rm).type_at(rt);
        return y.kind == TypeKind::TYPE_BUILTIN && self.cmp_side_ty(y.builtin(), s);
    }

    // The result of integer comparison `rv` when the range of one operand's C type decides it
    // against the other, a constant (`u < 0` is false, `i8 >= -128` is true): 1 or 0, else -1. `x`
    // receives the other operand. Folds only where C compares exact values (no negative value
    // converts to an unsigned common type), so the result is the one C computes.
    fn cmp_fold(self: &mut Self, b: &ir::CoreBody, rv: &ir::Rvalue, x: &mut ir::OperandId) i32 {
        let mut t = rv.c as tt::TokenType;
        if t != tt::TokenType::LessThan && t != tt::TokenType::LessThanEqual && t != tt::TokenType::GreaterThan && t != tt::TokenType::GreaterThanEqual && t != tt::TokenType::EqualEqual && t != tt::TokenType::BangEqual {
            return -1;
        }
        let mut xs = CmpSide { lo: 0, hi: 0, uns: false, c_uns: false, c_w: 0, konst: false };
        let mut cs = xs;
        if !self.cmp_side(b, rv.a, &mut xs) || !self.cmp_side(b, rv.b, &mut cs) {
            return -1;
        }
        *x = rv.a;
        if !xs.konst && !cs.konst {
            // One integer read on both sides (an inlined call that passes one value for two parameters):
            // C would compare the variable with itself.
            let ra = self.read_root(b, rv.a);
            if ra == ir::IR_NONE || ra != self.read_root(b, rv.b) {
                return -1;
            }
            return fold_result(
                t == tt::TokenType::LessThanEqual || t == tt::TokenType::GreaterThanEqual || t == tt::TokenType::EqualEqual,
                true,
            );
        }
        if xs.konst == cs.konst {
            return -1;
        }
        if xs.konst {
            // `c op x` is `x op' c` with the operands swapped.
            let tmp = xs;
            xs = cs;
            cs = tmp;
            *x = rv.b;
            t = (switch t {
                LessThan => tt::TokenType::GreaterThan,
                LessThanEqual => tt::TokenType::GreaterThanEqual,
                GreaterThan => tt::TokenType::LessThan,
                GreaterThanEqual => tt::TokenType::LessThanEqual,
                _ => t,
            });
        }
        let common_uns = if xs.c_uns == cs.c_uns {
            xs.c_uns
        } else if xs.c_uns {
            xs.c_w >= cs.c_w
        } else {
            cs.c_w >= xs.c_w
        };
        if common_uns && (!xs.uns && xs.lo < 0 || !cs.uns && cs.lo < 0) {
            return -1;
        }
        let lo = exact_cmp(xs.lo, xs.uns, cs.lo, cs.uns);
        let hi = exact_cmp(xs.hi, xs.uns, cs.lo, cs.uns);
        return switch t {
            LessThan => fold_result(hi < 0, lo >= 0),
            LessThanEqual => fold_result(hi <= 0, lo > 0),
            GreaterThan => fold_result(lo > 0, hi <= 0),
            GreaterThanEqual => fold_result(lo >= 0, hi < 0),
            EqualEqual => fold_result(lo == 0 && hi == 0, lo > 0 || hi < 0),
            _ => fold_result(lo > 0 || hi < 0, lo == 0 && hi == 0),
        };
    }

    // The local whose whole value operand `opid` reads, seen through inlined copies; IR_NONE for any other
    // operand.
    const fn read_root(self: &Self, b: &ir::CoreBody, opid: ir::OperandId) u32 {
        let mut o = opid;
        // Each step follows one inlined copy to an earlier definition; the locals bound the chain.
        for _ in 0..b.locals_len() + 1 {
            let op = b.operand(o);
            if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE {
                return ir::IR_NONE;
            }
            let pl = b.place(op.data);
            if pl.proj_len != 0 {
                return ir::IR_NONE;
            }
            let ri = *self.sx_inline.at(pl.base as usize);
            if ri == ir::IR_NONE || *self.sx_call_fwd.at(pl.base as usize) || b.rvalue(ri).kind != ir::RV_USE {
                return pl.base;
            }
            o = b.rvalue(ri).a;
        }
        return ir::IR_NONE;
    }

    // Spell comparison result `r` for operand `x`, still evaluated (it names the reads C would
    // otherwise report unused): `((void)(x), true)`.
    fn emit_cmp_const(self: &mut Self, b: &ir::CoreBody, x: ir::OperandId, r: bool, dst: &mut String) bool {
        dst.push_str("((void)(");
        let ok = self.emit_operand(b, x, dst);
        dst.push_str(mbe::if_s(r, "), true)", "), false)"));
        return ok;
    }

    // The source a constant's span indexes: an inlined constant's (item marks it) foreign module, else
    // the body's module.
    const fn const_src<'a>(self: &Self, b: &ir::CoreBody, c: &ir::Constant) str<'a> {
        let m = if c.item.node != NODE_NONE {
            c.item.module
        } else {
            b.module
        };
        return self.p().modules.at(m as usize).source.as_str();
    }

    fn emit_const(self: &mut Self, b: &ir::CoreBody, cid: u32, dst: &mut String) bool {
        let c = b.constant(cid);
        if c.kind == ir::CK_INT || c.kind == ir::CK_BOOL {
            if c.kind == ir::CK_INT && c.ty != TYPE_NONE {
                let kz = self.rty_y(b, c.ty).kind;
                if kz == TypeKind::TYPE_STRUCT || kz == TypeKind::TYPE_INSTANCE {
                    // An integer constant carrying an aggregate type is the zeroed value.
                    if self.erased(b, c.ty) {
                        // Erased destinations suppress the store.
                        return self.fail("zst-zero");
                    }
                    dst.push_str("(");
                    let okz = self.ty_c(b.module, c.ty, "", dst);
                    dst.push_str("){");
                    dst.push_str("0");
                    dst.push_str("}");
                    return okz;
                }
            }
            return self.emit_int(b, &c, dst);
        }
        if c.kind == ir::CK_FLOAT {
            // An inlined constant spans a FOREIGN module's source (item marks it, the CK_STR convention).
            let srcf = self.const_src(b, &c);
            push_c_float_lit(srcf.slice(c.raw.start as usize, c.raw.end as usize), self.is_f32(b, c.ty), dst);
            return true;
        }
        if c.kind == ir::CK_FBITS {
            push_c_float_bits(c.val as u64, self.is_f32(b, c.ty), dst);
            return true;
        }
        if c.kind == ir::CK_STR || c.kind == ir::CK_BYTES {
            let mut lit = self.sget();
            let ok = self.emit_str_const(b, cid, &mut lit, dst);
            self.sput(lit);
            return ok;
        }
        if c.kind == ir::CK_ITEM {
            if c.targ_len() != 0 && self.p().module_ast_const(c.item.module).at_const(c.item.node).kind == NodeKind::NODE_CONST {
                return self.assoc_const_ref(b, &c, dst);
            }
            if self.collect_demand {
                // An extern function named as a value needs its declaration as a call does.
                self.collect_extern_proto(c.item);
            }
            return self.callee_sym(
                b,
                c.item,
                c.targ_start(),
                c.targ_len(),
                TYPE_NONE,
                TYPE_NONE,
                TYPE_NONE,
                TYPE_NONE,
                dst,
            );
        }
        if c.kind == ir::CK_WIDE {
            // the frozen wide-int shape: `((T){ .bits = { .limbs = { 0x..ULL, ... } } })`.
            let a0 = self.p().module_ast_const(b.module);
            let w = *a0.wide_lits.at(c.val as usize);
            // The CONTEXTUAL type wins (`let mx: i128 = <lit>` spells Int__128, not the default),
            // but only when it resolves to a big-int instance (operand-position literals type
            // as the SCALAR the checker later widens).
            let mut ct = w.ty;
            if c.ty != TYPE_NONE {
                if self.rty_y(b, c.ty).kind == TypeKind::TYPE_INSTANCE {
                    ct = c.ty;
                }
            }
            dst.push_str("((");
            if !self.ty_c(b.module, ct, "", dst) {
                return false;
            }
            dst.push_str("){ .bits = { .limbs = { ");
            let mut last: usize = 0;
            for i in 0..16 {
                if w.limbs[i as usize] != 0 {
                    last = i as usize;
                }
            }
            for i in 0..last + 1 {
                if i != 0 {
                    dst.push_str(", ");
                }
                dst.push_str("0x");
                dst.push_hex(w.limbs[i], false);
                dst.push_str("ULL");
            }
            dst.push_str(" } } })");
            return true;
        }
        return self.fail("constant");
    }

    // A string constant spelled for its typed context. `lit` (pooled scratch: it spells twice, as
    // the data and inside `sizeof`) holds the C string literal of its bytes, or past STR_LIT_MAX
    // bytes the name of the body-scope static array holding them (long_lit).
    fn emit_str_const(self: &mut Self, b: &ir::CoreBody, cid: u32, lit: &mut String, dst: &mut String) bool {
        let c = b.constant(cid);
        let mut bytes = self.sget();
        if c.kind == ir::CK_BYTES {
            // A folded `const fn` call's: the body holds them.
            for k in 0..c.val & 0xFFFFFFFF {
                bytes.push_byte(b.bytes[((c.val >> 32) + k) as usize]);
            }
        } else {
            // Reflection `name` constants span a FOREIGN module's source (item marks it).
            let src = self.const_src(b, &c);
            let mut tmp = self.sget();
            str_const_bytes(src.slice(c.raw.start as usize, c.raw.end as usize), c.val, &mut tmp, &mut bytes);
            self.sput(tmp);
        }
        let mut ok = true;
        if bytes.len() > STR_LIT_MAX {
            ok = self.long_lit(cid, &bytes, lit);
        } else {
            lit.push_str("\"");
            push_c_escaped(&bytes, lit);
            lit.push_str("\"");
        }
        self.sput(bytes);
        if !ok {
            return false;
        }
        if c.ty != TYPE_NONE {
            let mut rmS = b.module;
            let mut rtS = c.ty;
            self.rty(b, c.ty, &mut rmS, &mut rtS);
            if self.p().module_ast_const(rmS).type_at(rtS).kind == TypeKind::TYPE_POINTER {
                // A C-string context: the bare data, cast to the target pointer type.
                dst.push_str("(");
                if !self.ty_c(b.module, c.ty, "", dst) {
                    return false;
                }
                dst.push_str(")");
                dst.push_string(lit);
                return true;
            }
        }
        let is_slice = c.ty != TYPE_NONE && self.p().module_ast_const(b.module).type_at(c.ty).kind == TypeKind::TYPE_INSTANCE;
        dst.push_str("(");
        if c.ty == TYPE_NONE {
            // Untyped string tests (switch patterns) are `str` views.
            self.mg.need_name(fnv("str"), true);
            dst.push_str("str");
        } else if !self.ty_c(b.module, c.ty, "", dst) {
            return false;
        }
        if is_slice {
            dst.push_str("){ .ptr = (const uint8_t *)");
            dst.push_string(lit);
            dst.push_str(", .len = sizeof(");
            dst.push_string(lit);
            dst.push_str(") - 1 }");
        } else {
            dst.push_str(")");
            push_c_str_view(lit.as_str(), dst);
        }
        return true;
    }

    // Spell `__sc_lit<cid>`, the body-scope static array holding string constant `cid`'s bytes
    // (`bytes`, past STR_LIT_MAX) and a terminating 0, declared once per body; static storage keeps
    // a view of it valid after the body returns. Only a body declares one (lit_on).
    fn long_lit(self: &mut Self, cid: u32, bytes: str, dst: &mut String) bool {
        if !self.lit_on {
            return self.fail("long-string");
        }
        dst.push_str("__sc_lit");
        dst.push_u64(cid);
        for i in 0..self.lit_ids.len() {
            if self.lit_ids[i] == cid {
                return true;
            }
        }
        self.lit_ids.push(cid);
        self.lit_decls.push_str("  static const uint8_t __sc_lit");
        self.lit_decls.push_u64(cid);
        self.lit_decls.push_str("[] = {");
        push_c_byte_list(bytes, &mut self.lit_decls);
        self.lit_decls.push_str("  };\n");
        return true;
    }

    fn emit_int(self: &mut Self, b: &ir::CoreBody, c: &ir::Constant, dst: &mut String) bool {
        // Integer spellings re-render from the span when present (hex etc. stay exact); the decimal
        // fast path covers synthesized constants. A bool renders from `val`: its span is never
        // read, so an inlined bool (whose span indexes the callee's source) cannot pick up digits.
        let sp = c.raw;
        let mut spelled = false;
        if c.kind == ir::CK_INT {
            // An inlined constant spans a FOREIGN module's source (item marks it).
            let s0 = self.const_src(b, c);
            if sp.end > sp.start && sp.end as usize <= s0.len() {
                let txt = s0.slice(sp.start as usize, sp.end as usize);
                let b0 = txt.byte_at(0);
                if b0 >= 48 && b0 <= 57 {
                    push_c_number(txt, dst);
                    spelled = true;
                }
            }
        }
        if spelled {
            dst.push_str(self.int_suffix(self.int_builtin(b, c.ty)));
            return true;
        }
        if c.kind == ir::CK_BOOL {
            if c.val != 0 {
                dst.push_str("true");
            } else {
                dst.push_str("false");
            }
            return true;
        }
        let bt = self.int_builtin(b, c.ty);
        // A char literal above 127 ('\xe9', 'é') is a byte value; the cast states the narrowing C
        // otherwise warns about.
        if bt == BuiltinType::BT_CHAR && c.val > 127 {
            dst.push_str("(char)");
        }
        if c.val as u64 == 0x8000000000000000u64 && !bt_is_unsigned(bt) {
            // `-9223372036854775808LL` negates a literal too wide for `long long`: it is unsigned.
            dst.push_str("(-9223372036854775807LL - 1)");
            return true;
        }
        if c.val < 0 && bt_is_unsigned(bt) && self.int_suffix(bt) == "ULL" {
            dst.push_u64(c.val as u64); // a 64-bit value past i64::MAX, not a negated literal
        } else {
            dst.push_i64(c.val);
        }
        dst.push_str(self.int_suffix(bt));
        return true;
    }

    // The suffix of an integer literal of builtin `bt`. An unsigned literal has its type's width,
    // since the literal's type decides the width C computes at and unsigned arithmetic wraps at
    // the type's width: `x - 1` on a `u32` is `x - 1U` (a type narrower than `unsigned` has no
    // literal and takes `unsigned`; `usize` follows the target's pointer width). A signed literal
    // is `long long`, which holds every value, so an intermediate never overflows `int`.
    const fn int_suffix(self: &Self, bt: BuiltinType) str<'static> {
        if bt == BuiltinType::BT_U8 || bt == BuiltinType::BT_U16 || bt == BuiltinType::BT_U32 || bt == BuiltinType::BT_USIZE && lay::target_for(
            self.p().arch,
        ).ptr == 4 {
            return "U";
        }
        return mbe::if_s(bt_is_unsigned(bt), "ULL", "LL");
    }

    // Spell integer constant `opid`, the argument of a C function parameter of builtin type `bt`, as an
    // `int` literal, the parameter's C type, when `bt` is `i8`, `i16` or `i32`: the `long long` literal
    // `emit_const` spells would be a wider argument (`abs(-3LL)`, which clang's -Wabsolute-value
    // reports). False for any other operand or parameter.
    fn emit_int_arg(self: &mut Self, b: &ir::CoreBody, opid: ir::OperandId, bt: BuiltinType, dst: &mut String) bool {
        let op = b.operand(opid);
        if op.kind != ir::OP_CONST || bt != BuiltinType::BT_I8 && bt != BuiltinType::BT_I16 && bt != BuiltinType::BT_I32 {
            return false;
        }
        let c = b.constant(op.data);
        if c.kind != ir::CK_INT {
            return false;
        }
        if c.val == -2147483648 {
            dst.push_str("(-2147483647 - 1)"); // `-2147483648` negates a literal too wide for `int`
        } else {
            dst.push_i64(c.val);
        }
        return true;
    }

    // An argument past a variadic callee's parameters. C reads it as its promoted C type, so an
    // integer constant is cast to its declared type (an `i32` literal is `long long`, `int64_t` is
    // `long` on LP64 Linux); only a `u32` literal (`unsigned`) already has it.
    fn emit_vararg(self: &mut Self, b: &ir::CoreBody, opid: ir::OperandId, dst: &mut String) bool {
        let op = b.operand(opid);
        if op.kind == ir::OP_CONST {
            let c = b.constant(op.data);
            let bt = self.int_builtin(b, c.ty);
            if c.kind == ir::CK_INT && bt != BuiltinType::BT_VOID && bt != BuiltinType::BT_U32 {
                dst.push_str("(");
                if !self.ty_c(b.module, c.ty, "", dst) {
                    return false;
                }
                dst.push_str(")");
            }
        }
        return self.emit_operand(b, opid, dst);
    }

    // Close unsuffixed float literal operand `opid` (just spelled) as a C `float` when its peer
    // operand `(pm, pt)` is `f32`: a `double` literal computes the operation at double precision,
    // which rounds differently from the `f32` operation. A literal recorded `f32` has its suffix
    // already (push_c_float_lit).
    fn f32_lit_sfx(self: &Self, b: &ir::CoreBody, opid: ir::OperandId, pm: ModuleId, pt: TypeId, dst: &mut String) {
        let op = b.operand(opid);
        if op.kind != ir::OP_CONST || pt == TYPE_NONE {
            return;
        }
        let c = b.constant(op.data);
        if c.kind != ir::CK_FLOAT || self.is_f32(b, c.ty) {
            return; // an f32 literal is spelled with its suffix already
        }
        let py = *self.p().module_ast_const(pm).type_at(pt);
        if py.kind != TypeKind::TYPE_BUILTIN || py.builtin() != BuiltinType::BT_F32 {
            return;
        }
        let txt = self.const_src(b, &c).slice(c.raw.start as usize, c.raw.end as usize);
        let n = txt.len();
        if n > 3 && (txt.slice(n - 3, n) == "f32" || txt.slice(n - 3, n) == "f64") {
            return;
        }
        if !float_marked(txt) {
            dst.push_str(".0");
        }
        dst.push_str("f");
    }

    fn is_f32(self: &Self, b: &ir::CoreBody, t: TypeId) bool {
        return self.int_builtin(b, t) == BuiltinType::BT_F32;
    }

    // The builtin behind integer type `t`; BT_VOID when `t` is absent or not a builtin.
    fn int_builtin(self: &Self, b: &ir::CoreBody, t: TypeId) BuiltinType {
        if t == TYPE_NONE {
            return BT_VOID;
        }
        let y = self.rty_y(b, t);
        if y.kind != TypeKind::TYPE_BUILTIN {
            return BT_VOID;
        }
        return y.builtin();
    }

    // Peel references/pointers off `t` and answer the receiver instance when it instantiates the
    // generic decl `tgt`; TYPE_NONE-style miss = `it.decl == NODE_NONE`.
    fn recv_inst(self: &Self, b: &ir::CoreBody, t: TypeId, tgt: DefId, rpm: &mut ModuleId) TyInstance {
        let mut cm = b.module;
        let mut cur = t;
        let mut guard = 0;
        while cur != TYPE_NONE && guard < 8 {
            let mut rm = cm;
            let mut rt = cur;
            if !self.mg.resolve(cm, cur, &mut rm, &mut rt) {
                break;
            }
            cm = rm;
            cur = rt;
            let a = self.p().module_ast_const(cm);
            let y = *a.type_at(cur);
            if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE {
                cur = y.as_data.elem;
                guard += 1;
                continue;
            }
            let mut it = TyInstance {};
            if a.targs_of(cur, &mut it) && it.module == tgt.module && it.decl == tgt.node {
                *rpm = cm;
                return it;
            }
            break;
        }
        return TyInstance { decl: NODE_NONE };
    }

    // Journal one demand attempt (see mangle::RecEv). `gate`/`dom` name the dedup gate the live
    // site ran (dom 0 = ungated, 1 = demand_seen, 2 = glue_seen); gated dups journal once per
    // module so a vanished first claimant is still replayable.
    fn rec_demand(self: &mut Self, d9: &Demand, gate: u64, dom: u8) {
        if !self.mg.rec_on {
            return;
        }
        if dom != 0 && !self.mg.rec_dup_once(gate ^ 6) {
            return;
        }
        let mut ev = mbe::RecEv::blank(mbe::RK_DEMAND);
        ev.h = gate;
        ev.a = dom;
        ev.b = d9.def.module;
        ev.c = d9.def.node;
        ev.s1 = d9.sym.clone();
        ev.s2 = d9.sfx.clone();
        ev.subs = mbe::subs_copy(&d9.subs);
        if !cf::is_empty(d9.fs) {
            for w in d9.fs.w {
                ev.xs.push(w as u32);
                ev.xs.push((w >> 32) as u32);
            }
        }
        self.mg.rec.push(ev);
    }

    /// Journal replay for the emitter-owned event kinds: each runs the SAME dedup gate its live
    /// site runs, so replayed and re-emitted modules compose into the exact clean-build queues.
    /// The caller keeps rec_on off for the whole replay.
    pub(package) fn tuc_replay(self: &mut Self, ev: &mbe::RecEv) {
        if ev.kind == mbe::RK_DEMAND {
            if ev.a == 1 {
                if self.demand_seen.contains(&ev.h) {
                    return;
                }
                self.demand_seen.insert(ev.h);
            } else if ev.a == 2 {
                let hit = self.glue_seen.contains(&ev.h);
                if hit {
                    return;
                }
                self.glue_seen.insert(ev.h);
            }
            let snap = mbe::subs_copy(&ev.subs);
            let mut fs = cf::CpuFeatureSet { w: [0, 0] };
            if ev.xs.len() == 4 {
                fs.w = [ev.xs[0] as u64 | ev.xs[1] as u64 << 32, ev.xs[2] as u64 | ev.xs[3] as u64 << 32];
            }
            self.demand.push(
                Demand {
                    def: DefId { module: ev.b as ModuleId, node: ev.c },
                    sym: ev.s1.clone(),
                    subs: snap,
                    sfx: ev.s2.clone(),
                    fs: fs,
                },
            );
            return;
        }
        if ev.kind == mbe::RK_GLUE {
            let hit = self.glue_seen.contains(&ev.h);
            if hit {
                return;
            }
            self.glue_seen.insert(ev.h);
            let ge = GlueEnv { subs: mbe::subs_copy(&ev.subs) };
            self.glue_envs.push(ge);
            self.glue.push(
                StatRef {
                    em: ev.a as ModuleId,
                    def: DefId { module: 0, node: NODE_NONE },
                    sym: ev.s1.clone(),
                    ty: ev.d,
                    args: Vector::<mbe::MSub>::new(),
                },
            );
            return;
        }
        if ev.kind == mbe::RK_STAT {
            let _ = self.stat_demand(
                ev.h,
                ev.a as ModuleId,
                DefId { module: ev.b as ModuleId, node: ev.c },
                ev.d,
                &ev.s1,
                &ev.subs,
            );
            return;
        }
        if ev.kind == mbe::RK_EXT {
            let hit = self.extern_seen.contains(&ev.h);
            if hit {
                return;
            }
            self.extern_seen.insert(ev.h);
            self.extern_protos.push_string(&ev.s1);
            return;
        }
        if ev.kind == mbe::RK_DYNREQ {
            let _ = self.dyn_request(ev.a as ModuleId, ev.b);
            return;
        }
        if ev.kind == mbe::RK_DYNTAB {
            let mut pair9 = String::new();
            let mut am9: ModuleId = 0;
            let mut at9 = TYPE_NONE;
            if ev.subs.len() != 0 {
                am9 = ev.subs.at(0).am;
                at9 = ev.subs.at(0).at;
            }
            let _ = self.dyn_pair(ev.a as ModuleId, ev.b, ev.c as ModuleId, ev.d, ev.h != 0, am9, at9, &mut pair9);
            return;
        }
        if ev.kind == mbe::RK_TI {
            let mut mg9 = String::new();
            if !self.mg.type_m(ev.a as ModuleId, ev.b, &mut mg9) {
                return;
            }
            let mut sym = String::from_str("__sc_ti__");
            sym.push_string(&mg9);
            let h = fnv(&sym);
            let hit = self.ti_seen.contains(&h);
            if hit {
                return;
            }
            self.ti_seen.insert(h);
            self.ti_reqs.push(
                StatRef {
                    em: ev.a as ModuleId,
                    def: DefId { module: 0, node: NODE_NONE },
                    sym: sym,
                    ty: ev.b,
                    args: Vector::<mbe::MSub>::new(),
                },
            );
            return;
        }
        if ev.kind == mbe::RK_CA {
            if ev.xs.len() == 0 {
                return;
            }
            let h = fnv(&ev.s1);
            if self.ca_seen.contains(&h) {
                return;
            }
            self.ca_seen.insert(h);
            self.ca_reqs.push(
                CustomAttrReq {
                    em: ev.a as ModuleId,
                    def: DefId { module: ev.b as ModuleId, node: ev.c },
                    attr_ty: ev.xs[0],
                    res_ty: ev.d,
                    mode: ev.h as u8,
                    sym: ev.s1.clone(),
                },
            );
            return;
        }
        if ev.kind == mbe::RK_BLK {
            let _ = self.blk_wrapper(DefId { module: ev.a as ModuleId, node: ev.b });
            return;
        }
        if ev.kind == mbe::RK_AGG {
            self.mg.tuc_replay_agg(ev);
            return;
        }
        if ev.kind == mbe::RK_WRAP {
            self.mg.wrap_take(mbe::WrapReq { h: ev.h, elem: ev.s1.clone(), body: ev.s2.clone() });
            return;
        }
        if ev.kind == mbe::RK_PACK {
            self.mg.pack_take(mbe::WrapReq { h: ev.h, elem: ev.s1.clone(), body: ev.s2.clone() });
            return;
        }
        if ev.kind == mbe::RK_MDYN {
            self.mg.dyn_reqs.push(mbe::DynReq { pm: ev.a as ModuleId, t: ev.b });
            return;
        }
        if ev.kind == mbe::RK_EDEF {
            self.env_skip.insert(ev.h, 1);
            self.env_hashes.push(ev.h);
            return;
        }
        if ev.kind == mbe::RK_ZST {
            let mut sc9 = String::new();
            self.sentinel(ev.a, &mut sc9);
            return;
        }
    }

    /// Queue the definition of const or static `item` (symbol `sym`, type `ty` of module `em`) that a LIR
    /// body addresses, as a C reference does (`stat_demand`): C may fold the reads it makes. A zero-sized
    /// item has no storage.
    pub(package) fn lir_stat_need(self: &mut Self, em: ModuleId, item: DefId, ty: TypeId, sym: str) bool {
        if !self.p().native || self.mg.is_zst(em, ty) {
            return true;
        }
        let h = self.stat_key(fnv(sym), item);
        // Journaled as the renderer's reference is: a replayed module's statics are its lowering's too.
        if self.mg.rec_on && self.mg.rec_dup_once(h ^ 8) {
            let mut ev = mbe::RecEv::blank(mbe::RK_STAT);
            ev.h = h;
            ev.a = em;
            ev.b = item.module;
            ev.c = item.node;
            ev.d = ty;
            ev.s1.push_str(sym);
            self.mg.rec.push(ev);
        }
        let none = Vector::<mbe::MSub>::new();
        return self.stat_demand(h, em, item, ty, sym, &none);
    }

    /// Append the symbol of the type descriptor of `(rm, rt)` to `dst`, and queue its definition once:
    /// a body's reference, rendered or lowered. False when the type has no spelling.
    pub(package) fn ti_need(self: &mut Self, rm: ModuleId, rt: TypeId, dst: &mut String) bool {
        let mut sym = self.sget();
        sym.push_str("__sc_ti__");
        if !self.mg.type_m(rm, rt, &mut sym) {
            self.sput(sym);
            return false;
        }
        // The descriptor is declared by the type's owner module (`core` for builtins).
        let od9 = self.mg.owner_dep(rm, rt);
        self.mg.mark_used(
            if od9 >= 0 {
                od9 as ModuleId
            } else {
                self.p().core_module
            },
        );
        let h = fnv(&sym);
        let fresh = !self.ti_seen.contains(&h);
        // The type the symbol names: the stack's parameters substituted, as the descriptor's evaluation
        // and a replay read no stack.
        let mut gt = rt;
        if !self.mg.ground(rm, rt, rm, &mut gt) {
            gt = rt;
        }
        if self.mg.rec_on && self.mg.rec_dup_once(h ^ 12) {
            let mut ev = mbe::RecEv::blank(mbe::RK_TI);
            ev.a = rm;
            ev.b = gt;
            self.mg.rec.push(ev);
        }
        if fresh {
            self.ti_seen.insert(h);
            self.ti_reqs.push(
                StatRef {
                    em: rm,
                    def: DefId { module: 0, node: NODE_NONE },
                    sym: sym.clone(),
                    ty: gt,
                    args: Vector::<mbe::MSub>::new(),
                },
            );
            if self.sh_on {
                self.sh_ti_k.push(h);
                self.sh_ti_v.push(self.ti_reqs.len() as u32);
            }
        }
        dst.push_string(&sym);
        self.sput(sym);
        return true;
    }

    /// Append the symbol of a custom-attribute query static (`Option<A>` or `Slice<'static, A>`)
    /// for `(target, attr_ty)` and queue its definition once.
    pub(package) fn ca_need(
        self: &mut Self,
        em: ModuleId,
        target: DefId,
        attr_ty: TypeId,
        res_ty: TypeId,
        mode: u8,
        dst: &mut String,
    ) bool {
        let mut gt_at = attr_ty;
        if !self.mg.ground(em, attr_ty, em, &mut gt_at) {
            gt_at = attr_ty;
        }
        let mut gt_rt = res_ty;
        if !self.mg.ground(em, res_ty, em, &mut gt_rt) {
            gt_rt = res_ty;
        }
        let mut sym = self.sget();
        if mode == 0 {
            sym.push_str("__sc_ca__");
        } else if mode == 1 {
            sym.push_str("__sc_cas__");
        } else if mode == 2 {
            sym.push_str("__sc_ann__");
        } else {
            sym.push_str("__sc_annf__");
        }
        if mode == 0 || mode == 1 {
            if target.node != NODE_NONE {
                self.mg.modpfx(target.module, &mut sym);
                sym.push_u64(target.node);
            } else {
                sym.push_str("none");
            }
            sym.push_str("__");
        }
        if !self.mg.type_m(em, gt_at, &mut sym) {
            self.sput(sym);
            return false;
        }
        if mode == 3 {
            sym.push_str("__");
            if !self.mg.type_m(em, gt_rt, &mut sym) {
                self.sput(sym);
                return false;
            }
        }
        let own = if target.node != NODE_NONE {
            target.module
        } else {
            em
        };
        self.mg.mark_used(own);
        let h = fnv(&sym);
        let fresh = !self.ca_seen.contains(&h);
        if self.mg.rec_on && self.mg.rec_dup_once(h ^ 24) {
            let mut ev = mbe::RecEv::blank(mbe::RK_CA);
            ev.a = em;
            ev.b = target.module;
            ev.c = target.node;
            ev.d = gt_rt;
            ev.h = mode;
            ev.xs.push(gt_at);
            ev.s1.push_string(&sym);
            self.mg.rec.push(ev);
        }
        if fresh {
            self.ca_seen.insert(h);
            self.ca_reqs.push(
                CustomAttrReq { em: em, def: target, attr_ty: gt_at, res_ty: gt_rt, mode: mode, sym: sym.clone() },
            );
            if self.sh_on {
                self.sh_ca_k.push(h);
                self.sh_ca_v.push(self.ca_reqs.len() as u32);
            }
        }
        dst.push_string(&sym);
        self.sput(sym);
        return true;
    }

    // Queue the definition and the `extern` declaration of const or static `item` (symbol `sym`, its
    // hash `h`, type `ty` of module `em`, generic extend instance `args`) once; an extern-block
    // static's backing header declares it. False when its type has no C spelling.
    fn stat_demand(self: &mut Self, h: u64, em: ModuleId, item: DefId, ty: TypeId, sym: str, args: &Vector<mbe::MSub>) bool {
        if self.stat_seen.contains(&h) {
            return true;
        }
        self.stat_seen.insert(h);
        let hdr_owned = self.header_owned(item);
        if hdr_owned && self.is_tls(item) {
            // Its accessor is the item's one declaration: the header declares the object, and the
            // definition pass skips a header-owned item.
            let mut sd = String::new();
            if !self.tls_accessor(em, ty, sym, &mut sd) {
                return false;
            }
            self.stat_decls.push_string(&sd);
            self.stat_end.push(self.stat_decls.len() as u32);
            self.stat_items.push(
                StatRef { em: em, def: item, sym: String::from_str(sym), ty: ty, args: mbe::subs_copy(args) },
            );
        }
        if !hdr_owned {
            let mut sd = String::from_str("extern ");
            self.stat_specs(item, em, ty, &mut sd);
            if !self.ty_c(em, ty, sym, &mut sd) {
                return false;
            }
            sd.push_str(";\n");
            if self.is_tls(item) && !self.tls_accessor(em, ty, sym, &mut sd) {
                return false;
            }
            self.stat_decls.push_string(&sd);
            self.stat_end.push(self.stat_decls.len() as u32);
            self.stat_items.push(
                StatRef { em: em, def: item, sym: String::from_str(sym), ty: ty, args: mbe::subs_copy(args) },
            );
        }
        // A seed shard's demand reaches the master through its capture (`cemit_seed_merge_range`).
        if self.sh_on {
            self.sh_stat_k.push(h);
            self.sh_stat_v.push(self.stat_items.len() as u32);
        }
        return true;
    }

    /// Whether the C header of static `item`'s extern block declares it (`ext_backed`). A static of a
    /// header-less block takes a declaration like any static.
    fn header_owned(self: &Self, item: DefId) bool {
        let idn = self.p().module_ast_const(item.module).at_const(item.node);
        return idn.kind == NodeKind::NODE_CONST && idn.as_const_def().is_extern && self.ext_backs(
            &skey_mix(0, item.module as u64 << 32 | item.node as u64),
        );
    }

    /// The demand key of const or static `item`, `h` the hash of its C symbol. A binding and a definition can
    /// name one C object (wasm's `errno`: ffi binds it, `std::rt::libc` defines it; `environ`, which a
    /// program binds with no header), so a binding takes its own key: it never hides the definition.
    fn stat_key(self: &Self, h: u64, item: DefId) u64 {
        let idn = self.p().module_ast_const(item.module).at_const(item.node);
        if idn.kind == NodeKind::NODE_CONST && idn.as_const_def().is_extern {
            return h ^ 0x9e3779b97f4a7c15;
        }
        return h;
    }

    /// Whether static `item` is `@thread_local`.
    pub(package) fn is_tls(self: &Self, item: DefId) bool {
        return item.node != NODE_NONE && self.p().module_ast_const(item.module).attr_of(
            item.node,
            AttrKind::ATTR_THREAD_LOCAL,
        ) != null;
    }

    // The accessor of thread-local `sym` (type `ty` of pool `em`) into `out`: every use spells
    // `(*sym__tls())`. A coroutine resumes on any worker thread, and a C compiler may keep a
    // thread-local's address across a call, so each access computes the address again in a call
    // that is not inlined; the empty `asm` keeps the call from being folded with an earlier one. Each
    // unit defines its own copy, under a guard for a unity build that holds several units.
    fn tls_accessor(self: &mut Self, em: ModuleId, ty: TypeId, sym: str, out: &mut String) bool {
        out.format_into("#ifndef {}__tls_d\n#define {}__tls_d\nstatic __attribute__((noinline, unused)) ", sym, sym);
        let mut d = String::from_str("(*");
        d.push_str(sym);
        d.push_str("__tls(void))");
        if !self.ty_c(em, ty, &d, out) {
            return false;
        }
        out.format_into(" {\n  __asm__ volatile(\"\" ::: \"memory\");\n  return &{};\n}\n#endif\n", sym);
        return true;
    }

    /// The declaration specifiers of static `item` (its C object of type `ty`, pool `em`) before its
    /// type into `out`: `_Thread_local ` for `@thread_local`, then `_Alignas(N) ` for `@align(N)` above
    /// the type's own alignment (C rejects a weaker specifier), then `const ` for a read-only constant
    /// (`stat_ro`). The definition and every declaration spell the same specifiers.
    pub(package) fn stat_specs(self: &mut Self, item: DefId, em: ModuleId, ty: TypeId, out: &mut String) {
        let a = self.p().module_ast_const(item.module);
        if a.attr_of(item.node, AttrKind::ATTR_THREAD_LOCAL) != null {
            out.push_str("_Thread_local ");
        }
        if let Some(at) = a.attr_ref(item.node, AttrKind::ATTR_ALIGN) {
            let mut v = at.arg as u64;
            if at.expr {
                let av = a.attr_value(item.node, AttrKind::ATTR_ALIGN);
                assert(av.ok, "the checker folds every '@align' argument of an emitted static");
                v = av.v;
            }
            let l = self.mg.layout_sub(em, ty);
            assert(l.ok, "a static's type lays out");
            if v > l.align {
                out.format_into("_Alignas({}) ", v);
            }
        }
        if self.stat_ro(item, em, ty) {
            out.push_str("const ");
        }
    }

    // Whether static `item` of type `(em, ty)` is a read-only C object: a `const` (not a `static mut`,
    // not an extern block's) of a scalar, a payload-free enum, `str`, or an array of them. Such a type
    // holds no `UnsafeCell` and takes a leading `const`; any other constant stays writable C data (a
    // struct may hold an `UnsafeCell`, a pointer would spell a const pointee).
    pub(package) fn stat_ro(self: &Self, item: DefId, em: ModuleId, ty: TypeId) bool {
        let cd = self.p().module_ast_const(item.module).at_const(item.node);
        if cd.kind != NodeKind::NODE_CONST || cd.as_const_def().is_static_mut || cd.as_const_def().is_extern {
            return false;
        }
        let ea = self.p().module_ast_const(em);
        let mut t = ty;
        // Each step enters one array level of a finite type.
        while ea.type_at(t).kind == TypeKind::TYPE_ARRAY {
            t = ea.type_at(t).as_data.arr.elem;
        }
        let y = *ea.type_at(t);
        if y.kind == TypeKind::TYPE_BUILTIN {
            return y.builtin() != BuiltinType::BT_VOID && y.builtin() != BuiltinType::BT_VALIST;
        }
        if y.kind == TypeKind::TYPE_ENUM {
            return !self.p().module_ast_const(y.module).enum_has_payload(y.as_data.decl);
        }
        return self.is_str_ty(em, t);
    }

    // A generic extend's constant `c` spells `<module prefix><InstName>__<NAME>`, a generic function's
    // local constant `<its symbol>__<Args>` (`tc_local_const_env`): static data per instance, which
    // the declaring module defines by evaluating the initializer for that instance.
    pub(package) fn assoc_const_ref(self: &mut Self, b: &ir::CoreBody, c: &ir::Constant, dst: &mut String) bool {
        let tgt = self.mg.method_target(c.item.module, c.item.node);
        let n = c.targ_len();
        if n > 8 {
            return self.fail("assoc-const-inst");
        }
        let ta = self.p().module_ast_const(tgt.module);
        let tg = if tgt.node != NODE_NONE {
            ta.ext(tgt.node).aggregate.generics
        } else {
            NodeList { start: 0, len: 0 }
        };
        let mut rit = TyInstance { module: tgt.module, decl: tgt.node, n: n as u8 };
        let mut args = Vector::<mbe::MSub>::new();
        for k in 0..n {
            let t0 = b.targ_pool[(c.targ_start() + k) as usize];
            let y0 = *self.p().module_ast_const(b.module).type_at(t0);
            let mut at = TYPE_NONE;
            // A local constant's arguments are the parameters themselves; an extend constant's bind
            // the target's parameters in order.
            let local_ok = tgt.node == NODE_NONE && y0.kind == TypeKind::TYPE_GENERIC;
            if !local_ok && k >= tg.len || !self.mg.ground(b.module, t0, b.module, &mut at) {
                return self.fail("assoc-const-targ");
            }
            rit.args[k as usize] = at;
            let mut sb = mbe::MSub { pm: y0.module, pnode: y0.as_data.decl, am: b.module, at: at, lim: 0 };
            if !local_ok {
                sb.pm = tgt.module;
                sb.pnode = ta.list(tg)[k as usize];
            }
            args.push(sb);
        }
        let d0 = dst.len();
        if tgt.node == NODE_NONE {
            if !self.mg.const_sym(c.item.module, c.item.node, dst) || !self.mg.args_m(b.module, &rit, n as u8, dst) {
                return self.fail("assoc-const-inst");
            }
        } else {
            self.mg.modpfx(c.item.module, dst);
            if !self.mg.inst_name(b.module, &rit, dst) {
                return self.fail("assoc-const-inst");
            }
            dst.push_str("__");
            let ca = self.p().module_ast_const(c.item.module);
            self.mg.ident(
                c.item.module,
                ca.at_const(ca.at_const(c.item.node).as_data.const_def.name).as_data.name.text,
                dst,
            );
        }
        let tm = b.module;
        let mut tt = TYPE_NONE;
        if !self.mg.ground(b.module, c.ty, tm, &mut tt) {
            return self.fail("assoc-const-type");
        }
        if !self.collect_demand || self.mg.is_zst(tm, tt) {
            return true;
        }
        let mut sym = self.sget();
        sym.push_str(dst.as_str().slice(d0, dst.len()));
        let h = self.stat_key(fnv(&sym), c.item);
        if self.mg.rec_on && self.mg.rec_dup_once(h ^ 8) {
            let mut ev = mbe::RecEv::blank(mbe::RK_STAT);
            ev.h = h;
            ev.a = tm;
            ev.b = c.item.module;
            ev.c = c.item.node;
            ev.d = tt;
            ev.s1.push_string(&sym);
            ev.subs = mbe::subs_copy(&args);
            self.mg.rec.push(ev);
        }
        let ok = self.stat_demand(h, tm, c.item, tt, &sym, &args);
        self.sput(sym);
        return ok || self.fail("static-sym");
    }

    /// Queue item `item`, whose storage a constant's static data addresses, as a referenced const
    /// or static is: false when it has no storage of its own (zero-sized, or an associated const).
    pub(package) fn stat_item(self: &mut Self, item: DefId) bool {
        let ty = self.p().module_ast_const(item.module).type_of(item.node);
        if ty == TYPE_NONE || self.mg.method_target(item.module, item.node).node != NODE_NONE || self.mg.is_zst(
            item.module,
            ty,
        ) {
            return false;
        }
        let mut sym = String::new();
        let _ = self.mg.const_sym(item.module, item.node, &mut sym);
        let none = Vector::<mbe::MSub>::new();
        return self.stat_demand(self.stat_key(fnv(&sym), item), item.module, item, ty, &sym, &none);
    }

    // Demand the generic-extend impl method `method_by_name` resolved last (its `last_method_def`).
    // These resolve by receiver spelling alone (interface dispatch, switch `eq`, drop `free`),
    // so an unplanned instance receiver reaches them with no demanding call edge.
    fn demand_impl_in(self: &mut Self, rm6: ModuleId, rt6: TypeId, sym: &String, has_tg: bool, tg: IfTargs) {
        let idef = self.mg.last_method_def;
        if !self.collect_demand || idef.node == NODE_NONE || !has_tg && !self.mg.in_generic_extend(
            idef.module,
            idef.node,
        ) {
            return;
        }
        let mut rit = TyInstance {};
        let has_rit = self.p().module_ast_const(rm6).targs_of(rt6, &mut rit);
        if !has_tg && !has_rit {
            return;
        }
        let ia = self.p().module_ast_const(idef.module);
        let ifd = ia.at_const(idef.node);
        if ifd.kind != NodeKind::NODE_FUNCTION || ia.ext(idef.node).function.is_extern() || ia.ext(idef.node).function.body == NODE_NONE {
            return;
        }
        if !self.mg.rec_on {
            let dk0 = def_fp(idef);
            let k0 = if has_tg {
                skey_mix(4, skey_mix(dk0, fnv(sym.as_str())))
            } else {
                skey_mix(2, self.env_fp(dk0, rm6, &rit, true))
            };
            if self.demand_seen.contains(&k0) {
                return;
            }
            self.demand_seen.insert(k0);
        }
        let mut snap = mbe::subs_copy(&self.mg.subs);
        let env = snap.len() as u32;
        let mut sfx = String::new();
        if has_rit && (!has_tg || self.mg.in_generic_extend(idef.module, idef.node)) {
            let ext = self.mg.extend_of(idef.module, idef.node);
            self.bind_recv(&mut snap, idef.module, ext, rm6, &rit);
            if !self.mg.args_m(rm6, &rit, rit.n, &mut sfx) {
                return;
            }
        } else if !self.push_targs(tg, &mut sfx) {
            return;
        }
        if has_tg {
            self.bind_targs(&mut snap, idef.module, ia.ext(idef.node).function.generics, tg, env);
        }
        let d9 = Demand { def: idef, sym: sym.clone(), dk: 0, subs: snap, sfx: sfx };
        self.rec_demand(&d9, 0, 0);
        self.demand.push(d9);
    }

    fn demand_impl(self: &mut Self, rm6: ModuleId, rt6: TypeId, sym: &String) {
        let empty_t: []TypeId = [];
        self.demand_impl_in(rm6, rt6, sym, false, IfTargs { m: 0, at: empty_t });
    }

    // `demand_impl` for a generic implementation method called through its interface with the
    // call's arguments `tg`: its body under the receiver instance (a generic extend's) and its own
    // parameters bound to `tg` by position, named `sym`.
    fn demand_impl_targs(self: &mut Self, rm6: ModuleId, rt6: TypeId, sym: &String, tg: IfTargs) {
        self.demand_impl_in(rm6, rt6, sym, true, tg);
    }

    // `callee` (spelled with its open paren) applied to the `n` operands at `b.oper_arg(a..)`.
    fn emit_intrinsic_call(self: &mut Self, b: &ir::CoreBody, callee: str, a: u32, n: u32, dst: &mut String) bool {
        dst.push_str(callee);
        for i in 0..n {
            if i != 0 {
                dst.push_str(", ");
            }
            if !self.emit_operand(b, b.oper_arg((a + i) as usize), dst) {
                return false;
            }
        }
        dst.push_str(")");
        return true;
    }

    // Spell aggregate `(rm, rt)`'s operator method `mn` into `dst`: its own impl (demanded when
    // generic) or the interface default. False when neither exists.
    pub(package) fn agg_op_sym(self: &mut Self, rm: ModuleId, rt: TypeId, mn: str, dst: &mut String) bool {
        let mut s = self.sget();
        let ok = if self.mg.method_by_name(rm, rt, mn, &mut s) {
            self.demand_impl(rm, rt, &s);
            true
        } else {
            self.conf_default_sym(rm, rt, mn, &mut s)
        };
        if ok {
            dst.push_string(&s);
        }
        self.sput(s);
        return ok;
    }

    // `(&a, &b)`: an operator method's arguments, each operand by address.
    fn emit_ref_args(self: &mut Self, b: &ir::CoreBody, rv: &ir::Rvalue, aref: bool, bref: bool, dst: &mut String) bool {
        dst.push_str(
            if aref {
                "("
            } else {
                "(&"
            },
        );
        let mut ok = self.emit_operand(b, rv.a, dst);
        dst.push_str(
            if bref {
                ", "
            } else {
                ", &"
            },
        );
        if ok {
            ok = self.emit_operand(b, rv.b, dst);
        }
        dst.push_str(")");
        return ok;
    }

    // Aggregate operands that dispatch operators through methods: structs, instances, and
    // payload-carrying enums (their C value is a struct; bare enums compare as integers).
    pub(package) fn op_dispatch_agg(self: &mut Self, rm: ModuleId, rt: TypeId) bool {
        let y = *self.p().module_ast_const(rm).type_at(rt);
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_INSTANCE {
            return true;
        }
        if y.kind == TypeKind::TYPE_ENUM {
            return self.p().module_ast_const(y.module).enum_has_payload(y.as_data.decl);
        }
        return false;
    }

    // The interface-DEFAULT instance for `mname` on resolved receiver `(rm, rt)`: scan the decl's
    // conformances for an interface declaring `mname` with a default body, render + demand its
    // per-conformance symbol. False = no conformance supplies it.
    fn conf_default_sym(self: &mut Self, rm: ModuleId, rt: TypeId, mname: str, dst: &mut String) bool {
        let a = self.p().module_ast_const(rm);
        let y = *a.type_at(rt);
        let mut dm = y.module;
        let mut dd = NODE_NONE;
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            dd = y.as_data.decl;
        } else if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *a.instance(y.as_data.inst);
            dm = it.module;
            dd = it.decl;
        }
        if dd == NODE_NONE {
            return false;
        }
        let da = self.p().module_ast_const(dm);
        let items = da.at_const(da.root).as_data.program.items;
        for i in 0..items.len {
            let iid = da.list(items)[i as usize];
            let itn = da.at_const(iid);
            if itn.kind != NodeKind::NODE_EXTEND || self.p().is_gen_tmpl_ext(dm, iid) || da.ext(iid).extend_def.target_type == NODE_NONE || da.ext(
                iid,
            ).extend_def.interface_type == NODE_NONE {
                continue;
            }
            let tg = self.mg.ext_target(dm, iid);
            if tg.module != dm || tg.node != dd {
                continue;
            }
            let ifd = da.resolution_def(da.ext(iid).extend_def.interface_type);
            if ifd.node == NODE_NONE {
                continue;
            }
            let ia = self.p().module_ast_const(ifd.module);
            if ia.at_const(ifd.node).kind != NodeKind::NODE_INTERFACE {
                continue;
            }
            let ms = ia.ext(ifd.node).interface_def.items;
            let isrc = self.p().modules.at(ifd.module as usize).source.as_str();
            for j in 0..ms.len {
                let mid = ia.list(ms)[j as usize];
                let mn = ia.at_const(mid);
                if mn.kind != NodeKind::NODE_FUNCTION || ia.ext(mid).function.body == NODE_NONE {
                    continue;
                }
                let s2 = ia.at_const(ia.ext_name(mid)).as_data.name.text;
                if isrc.slice(s2.start as usize, s2.end as usize) == mname {
                    return self.iface_target_sym(
                        rm,
                        rt,
                        DefId { module: ifd.module, node: mid },
                        DefId { module: 0, node: NODE_NONE },
                        "",
                        IfTargs { m: rm, at: [] },
                        rm,
                        null,
                        dst,
                    );
                }
            }
        }
        return false;
    }

    // The symbol an interface-member call on RESOLVED receiver `(rm6, rt6)` dispatches to: a
    // CUSTOM impl when one exists (bound dispatch resolves per instantiation), else the
    // per-target default-method instantiation, whose body is demanded under `Self -> receiver`.
    // `conf`: the conformance extend the caller chose among several (`conf_for_args`), node
    // NODE_NONE for the method found by name; `csfx` then names that conformance (`<I>___<args>`),
    // and its default bodies spell `<Target>__<method>__<csfx>`: each conformance instantiates
    // them under its own interface arguments.
    // `want` (pool `wm`, null when unknown) is the interface instance the call goes through: it
    // solves a keyed conformance's parameters its target does not name.
    /// The method call `t` of `b`, of an interface method through a type parameter, dispatches to
    /// under the active env when the receiver's conformance by target defines it (of a generic
    /// interface, the conformance with the bound's arguments, `conf_for_args`), its receiver grounded
    /// into `b`'s pool in `recv`; node NONE for any other call, a keyed or blanket conformance's, or a
    /// default body. The bound variant of an instance calls it directly (`ir::inline::run` splices it).
    pub(package) fn bound_target(self: &mut Self, b: &ir::CoreBody, t: &ir::Terminator, recv: &mut TypeId) DefId {
        let none = DefId { module: 0, node: NODE_NONE };
        if t.kind != ir::TM_CALL || t.callee.node == NODE_NONE {
            return none;
        }
        let inode = self.mg.in_interface(t.callee.module, t.callee.node);
        if inode == NODE_NONE {
            return none;
        }
        let mut rt = t.recv;
        if rt == TYPE_NONE && t.args_len > 0 && self.p().self_typed_param0(t.callee) {
            rt = b.operand(b.oper_arg(t.args_start as usize)).ty;
        }
        let mut g = TYPE_NONE;
        if rt == TYPE_NONE || !self.mg.ground(b.module, rt, b.module, &mut g) {
            return none;
        }
        let ba = self.p().module_ast_const(b.module);
        for _ in 0..4 {
            let y = *ba.type_at(g);
            if y.kind != TypeKind::TYPE_POINTER && y.kind != TypeKind::TYPE_REFERENCE {
                break;
            }
            g = y.as_data.elem;
        }
        let mut em: ModuleId = 0;
        let mut ext = NODE_NONE;
        if t.iface != TYPE_NONE {
            let iit = *ba.instance(ba.type_at(t.iface).as_data.inst);
            let conf = self.conf_for_args(b.module, g, b.module, &iit);
            em = conf.module;
            ext = conf.node;
        }
        if ext == NODE_NONE {
            ext = self.mg.conform_ext(b.module, g, DefId { module: t.callee.module, node: inode }, &mut em);
        }
        let ea = self.p().module_ast_const(em);
        if ext == NODE_NONE || ext_keyed(ea, ext) {
            return none;
        }
        let ca = self.p().module_ast_const(t.callee.module);
        let mn = ca.at_const(ca.ext_name(t.callee.node)).as_data.name.text;
        let mname = self.p().modules.at(t.callee.module as usize).source.as_str().slice(
            mn.start as usize,
            mn.end as usize,
        );
        let esrc = self.p().modules.at(em as usize).source.as_str();
        let its = ea.ext(ext).extend_def.items;
        for j in 0..its.len {
            let iid = ea.list(its)[j as usize];
            let inn = ea.at_const(iid);
            if inn.kind != NodeKind::NODE_FUNCTION {
                continue;
            }
            let isp = ea.at_const(ea.ext_name(iid)).as_data.name.text;
            if esrc.slice(isp.start as usize, isp.end as usize) == mname {
                *recv = g;
                return DefId { module: em, node: iid };
            }
        }
        return none;
    }

    fn iface_target_sym(
        self: &mut Self,
        rm6: ModuleId,
        rt6: TypeId,
        callee: DefId,
        conf: DefId,
        csfx: str,
        tg: IfTargs,
        wm: ModuleId,
        want: *const TyInstance,
        dst: &mut String,
    ) bool {
        let mut sym = self.sget();
        let ok = self.iface_target_sym_i(rm6, rt6, callee, conf, csfx, tg, wm, want, &mut sym, dst);
        self.sput(sym);
        return ok;
    }

    // The binding of generic parameter `(pm, pnode)` in `snap` from `from` on (the latest), or -1.
    // Whether the bounds of keyed conformance `ext`'s (module `em`) parameters hold for the values
    // `snap` binds from `from` on (`Package::ext_bounds_concrete`, in pool `wm`): of conformances whose
    // interface arguments fit, the call takes the one whose bounds hold, as the checker does.
    fn keyed_bounds_hold(self: &mut Self, snap: &Vector<mbe::MSub>, from: u32, em: ModuleId, ext: NodeId, wm: ModuleId) bool {
        let ea = self.p().module_ast_const(em);
        let gens = ea.ext(ext).extend_def.generics;
        if gens.len > 8 {
            return true;
        }
        let mut lp: [DefId; 8] = [[0] = DefId { module: 0, node: NODE_NONE }];
        let mut la: [TypeId; 8] = [[0] = TYPE_NONE];
        for g in 0..gens.len {
            let gid = ea.list(gens)[g as usize];
            lp[g as usize] = DefId { module: em, node: gid };
            let k = CEmit::snap_find(snap, from, em, gid);
            if k >= 0 {
                let mut gt = TYPE_NONE;
                if self.mg.ground(snap.at(k as usize).am, snap.at(k as usize).at, wm, &mut gt) {
                    la[g as usize] = gt;
                }
            }
        }
        return self.p().ext_bounds_concrete(em, ext, &lp, &la, gens.len, wm, 0);
    }

    const fn snap_find(snap: &Vector<mbe::MSub>, from: u32, pm: ModuleId, pnode: NodeId) i64 {
        let mut i = snap.len();
        while i > from as usize {
            i -= 1;
            if snap.at(i).pm == pm && snap.at(i).pnode == pnode {
                return i as i64;
            }
        }
        return -1;
    }

    // Bind the parameters of keyed conformance `ext` (module `em`, `ext_keyed`) for receiver
    // `(rm, rt)` into `snap`: a generic extend's target parameter to the receiver, a target's own
    // through its instance (`bind_recv`), and the ones only the interface's arguments name by unifying
    // those with interface instance `want` (pool `wm`; null: none). False when one stays unbound.
    fn bind_keyed(
        self: &mut Self,
        snap: &mut Vector<mbe::MSub>,
        em: ModuleId,
        ext: NodeId,
        rm: ModuleId,
        rt: TypeId,
        wm: ModuleId,
        want: *const TyInstance,
    ) bool {
        let ea = self.p().module_ast_const(em);
        let ed = ea.ext_extend(ext);
        let l0 = snap.len() as u32;
        let b = ext_blanket(ea, ea.type_of(ed.target_type), ea, em, ext);
        if b >= 0 {
            self.push_bind(snap, em, ea.list(ed.generics)[b as usize], rm, rt, l0);
        } else {
            let mut it = TyInstance {};
            if self.p().module_ast_const(rm).targs_of(rt, &mut it) {
                self.bind_recv(snap, em, ext, rm, &it);
            }
        }
        let dt = ea.type_of(ed.interface_type);
        if want != null && dt != TYPE_NONE && ea.type_at(dt).kind == TypeKind::TYPE_DYN {
            let wv = *unsafe &*want;
            let di = *ea.instance(ea.type_at(dt).as_data.inst);
            let mut bp = Vector::<NodeId>::new();
            let mut bm = Vector::<ModuleId>::new();
            let mut bt = Vector::<TypeId>::new();
            let mut k: u8 = 0;
            while k < di.n && k < wv.n {
                self.unify_bind(
                    em,
                    di.args[k as usize],
                    wm,
                    wv.args[k as usize],
                    em,
                    ed.generics,
                    &mut bp,
                    &mut bm,
                    &mut bt,
                    0,
                );
                k += 1;
            }
            for i in 0..bp.len() {
                if CEmit::snap_find(snap, l0, em, bp[i]) < 0 {
                    self.push_bind(snap, em, bp[i], bm[i], bt[i], l0);
                }
            }
        }
        for g in 0..ed.generics.len {
            if CEmit::snap_find(snap, l0, em, ea.list(ed.generics)[g as usize]) < 0 {
                return false;
            }
        }
        if want == null || dt == TYPE_NONE || ea.type_at(dt).kind != TypeKind::TYPE_DYN {
            return true;
        }
        // The conformance's arguments, grounded under the bindings, are the interface instance's.
        for k in l0 as usize..snap.len() {
            self.mg.push_msub(snap[k]);
        }
        let wv2 = *unsafe &*want;
        let di = *ea.instance(ea.type_at(dt).as_data.inst);
        let mut same = di.n == wv2.n;
        let mut k: u8 = 0;
        while same && k < di.n {
            let mut g1 = TYPE_NONE;
            let mut g2 = TYPE_NONE;
            same = self.mg.ground(em, di.args[k as usize], wm, &mut g1) && self.mg.ground(
                wm,
                wv2.args[k as usize],
                wm,
                &mut g2,
            ) && g1 == g2;
            k += 1;
        }
        self.mg.pop_subs(snap.len() - l0 as usize);
        return same;
    }

    // The symbol of method `md` of keyed extend `ext` (module `md.module`) whose parameters `snap`
    // binds from `from` on, then the call's own arguments `tg`, into `sym` (`keyed_sym`, then each
    // argument); its instance is demanded under `snap`.
    fn keyed_call_sym(
        self: &mut Self,
        md: DefId,
        ext: NodeId,
        snap: Vector<mbe::MSub>,
        from: u32,
        tg: IfTargs,
        sym: &mut String,
    ) bool {
        let mut sn = snap;
        if !self.mg.keyed_sym(md.module, md.node, sym) {
            return self.fail("keyed-sym");
        }
        let st = sym.len();
        let ea = self.p().module_ast_const(md.module);
        let gens = ea.ext(ext).extend_def.generics;
        for g in 0..gens.len {
            let i = CEmit::snap_find(&sn, from, md.module, ea.list(gens)[g as usize]);
            if i < 0 {
                return self.fail("keyed-arg");
            }
            let b = *sn.at(i as usize);
            sym.push_str("__");
            if !self.mg.type_m(b.am, b.at, sym) {
                return self.fail("keyed-arg");
            }
        }
        if !self.push_targs(tg, sym) {
            return false;
        }
        self.mg.mark_used(md.module);
        if !self.collect_demand || ea.ext(md.node).function.is_extern() || ea.ext(md.node).function.body == NODE_NONE {
            return true;
        }
        if !self.mg.rec_on {
            let k0 = skey_mix(5, skey_mix(def_fp(md), fnv(sym.as_str())));
            if self.demand_seen.contains(&k0) {
                return true;
            }
            self.demand_seen.insert(k0);
        }
        self.bind_targs(&mut sn, md.module, ea.ext(md.node).function.generics, tg, from);
        let sfx = String::from_str(sym.as_str().slice(st, sym.len()));
        let d9 = Demand { def: md, sym: sym.clone(), dk: 0, subs: sn, sfx: sfx };
        self.rec_demand(&d9, 0, 0);
        self.demand.push(d9);
        return true;
    }

    // `__<arg>` for each of the call's generic arguments `tg`, spelled under the active env; false
    // when one does not spell.
    fn push_targs(self: &mut Self, tg: IfTargs, sym: &mut String) bool {
        for k in 0..tg.at.len() {
            sym.push_str("__");
            if !self.mg.type_m(tg.m, tg.at[k], sym) {
                return self.fail("callee-targ");
            }
        }
        return true;
    }

    // Bind generic parameters `gens` (module `fm`) to the call's arguments `tg` into `snap`, by
    // position: an implementation's parameters stand where the interface method's do. The arguments
    // name the caller's parameters: they resolve in the first `lim` bindings (the caller's env), never
    // in the callee's extend bindings pushed after it, which can bind the same parameters (a method of
    // `P<A, B>` calling another instance of `P`).
    fn bind_targs(self: &Self, snap: &mut Vector<mbe::MSub>, fm: ModuleId, gens: NodeList, tg: IfTargs, lim: u32) {
        let fa = self.p().module_ast_const(fm);
        let mut k: usize = 0;
        while k < gens.len as usize && k < tg.at.len() {
            self.push_bind(snap, fm, fa.list(gens)[k], tg.m, tg.at[k], lim);
            k += 1;
        }
    }

    fn iface_target_sym_i(
        self: &mut Self,
        rm6: ModuleId,
        rt6: TypeId,
        callee: DefId,
        conf: DefId,
        csfx: str,
        tg: IfTargs,
        wm: ModuleId,
        want: *const TyInstance,
        sym: &mut String,
        dst: &mut String,
    ) bool {
        {
            let ca8 = self.p().module_ast_const(callee.module);
            let msp8 = ca8.at_const(ca8.ext_name(callee.node)).as_data.name.text;
            let msrc8 = self.p().modules.at(callee.module as usize).source.as_str();
            let mname8 = msrc8.slice(msp8.start as usize, msp8.end as usize);
            // `sym` doubles as the impl spelling here; the default-body symbol below starts fresh. The
            // conformance's own method, never a same-named method another extend of the type defines:
            // without its own, the conformance runs the default.
            let mut cm8: ModuleId = 0;
            let mut ce8 = conf.node;
            let ifd8 = DefId { module: callee.module, node: self.mg.in_interface(callee.module, callee.node) };
            if ce8 != NODE_NONE {
                cm8 = conf.module;
            } else {
                ce8 = self.mg.conform_ext(rm6, rt6, ifd8, &mut cm8);
            }
            // A keyed conformance (`ext_keyed`): the one by target, else the generic conformance whose
            // parameters bind for this receiver and interface instance; its method spells every
            // argument of the extend.
            let mut ksnap = mbe::subs_copy(&self.mg.subs);
            let k0 = ksnap.len() as u32;
            let mut keyed8 = ce8 != NODE_NONE && ext_keyed(self.p().module_ast_const(cm8), ce8);
            if ce8 != NODE_NONE && !keyed8 && conf.node == NODE_NONE && want != null {
                // The conformance by target serves another interface instance: a generic one below.
                let mut chk = mbe::subs_copy(&self.mg.subs);
                if !self.bind_keyed(&mut chk, cm8, ce8, rm6, rt6, wm, want) {
                    ce8 = NODE_NONE;
                }
            }
            if keyed8 && !(self.bind_keyed(&mut ksnap, cm8, ce8, rm6, rt6, wm, want) && self.keyed_bounds_hold(
                &ksnap,
                k0,
                cm8,
                ce8,
                wm,
            )) {
                // Another keyed conformance of the receiver, its parameters bound by the interface
                // instance the call goes through.
                let mut kc = Vector::<DefId>::new();
                self.mg.keyed_confs(rm6, rt6, ifd8, &mut kc);
                ce8 = NODE_NONE;
                for i in 0..kc.len() {
                    ksnap.truncate(k0 as usize);
                    if self.bind_keyed(&mut ksnap, kc[i].module, kc[i].node, rm6, rt6, wm, want) && self.keyed_bounds_hold(
                        &ksnap,
                        k0,
                        kc[i].module,
                        kc[i].node,
                        wm,
                    ) {
                        cm8 = kc[i].module;
                        ce8 = kc[i].node;
                        break;
                    }
                }
                if ce8 == NODE_NONE {
                    // None by target: a generic conformance below.
                    keyed8 = false;
                    ksnap.truncate(k0 as usize);
                }
            }
            if ce8 == NODE_NONE {
                let mut bl = Vector::<DefId>::new();
                self.mg.blanket_confs(ifd8, &mut bl);
                for i in 0..bl.len() {
                    ksnap.truncate(k0 as usize);
                    if self.bind_keyed(&mut ksnap, bl[i].module, bl[i].node, rm6, rt6, wm, want) && self.keyed_bounds_hold(
                        &ksnap,
                        k0,
                        bl[i].module,
                        bl[i].node,
                        wm,
                    ) {
                        cm8 = bl[i].module;
                        ce8 = bl[i].node;
                        keyed8 = true;
                        break;
                    }
                }
            }
            if keyed8 {
                let mut km = DefId { module: 0, node: NODE_NONE };
                let ka8 = self.p().module_ast_const(cm8);
                let its = ka8.ext(ce8).extend_def.items;
                for j in 0..its.len {
                    let iid = ka8.list(its)[j as usize];
                    if ka8.at_const(iid).kind != NodeKind::NODE_FUNCTION {
                        continue;
                    }
                    let isp = ka8.at_const(ka8.ext_name(iid)).as_data.name.text;
                    if self.p().modules.at(cm8 as usize).source.as_str().slice(isp.start as usize, isp.end as usize) == mname8 {
                        km = DefId { module: cm8, node: iid };
                    }
                }
                if km.node != NODE_NONE {
                    if !self.keyed_call_sym(km, ce8, ksnap, k0, tg, sym) {
                        return false;
                    }
                    dst.push_string(sym);
                    return true;
                }
            }
            let found = if ce8 != NODE_NONE {
                self.mg.method_in_ext(rm6, rt6, cm8, ce8, mname8, sym)
            } else {
                self.mg.method_by_name(rm6, rt6, mname8, sym)
            };
            if found && (mname8 != "free" || self.user_free_covers(rm6, rt6)) {
                if tg.at.len() != 0 {
                    if !self.push_targs(tg, sym) {
                        return false;
                    }
                    self.demand_impl_targs(rm6, rt6, sym, tg);
                } else {
                    self.demand_impl(rm6, rt6, sym);
                }
                dst.push_string(sym);
                return true;
            }
            sym.clear();
            if mname8 == "free" {
                let interface_decl = self.mg.in_interface(callee.module, callee.node);
                assert(interface_decl != NODE_NONE);
                if self.is_prelude(callee.module, interface_decl, "Free") {
                    if !self.free_expr(rm6, rt6, sym) {
                        return false;
                    }
                    dst.push_string(sym);
                    return true;
                }
            }
        }
        let y7 = *self.p().module_ast_const(rm6).type_at(rt6);
        if y7.kind == TypeKind::TYPE_BUILTIN {
            self.mg.modpfx(callee.module, sym);
            if !self.mg.type_m(rm6, rt6, sym) {
                return self.fail("iface-default-recv");
            }
        } else if y7.kind == TypeKind::TYPE_INSTANCE {
            let it7 = *self.p().module_ast_const(rm6).instance(y7.as_data.inst);
            if !self.mg.inst_name(rm6, &it7, sym) {
                return self.fail("iface-default-inst");
            }
        } else {
            self.mg.modpfx(callee.module, sym);
            // The type's module keeps the copies for `a::T` and `b::T` apart.
            if y7.module != callee.module {
                self.mg.modpfx(y7.module, sym);
            }
            let da7 = self.p().module_ast_const(y7.module);
            self.mg.ident(y7.module, da7.at_const(da7.ext_name(y7.as_data.decl)).as_data.name.text, sym);
        }
        sym.push_str("__");
        let ca7 = self.p().module_ast_const(callee.module);
        self.mg.ident(callee.module, ca7.at_const(ca7.ext_name(callee.node)).as_data.name.text, sym);
        if conf.node != NODE_NONE {
            sym.push_str("__");
            sym.push_str(csfx);
        }
        if !self.push_targs(tg, sym) {
            return false;
        }
        // The default body's prototype lives in the interface's module.
        self.mg.mark_used(callee.module);
        // Demand the default BODY under `Self -> receiver` (the interface DECL NODE is Self's
        // binding key: the extend-frame convention).
        if self.collect_demand {
            let fd7 = ca7.at_const(callee.node);
            if fd7.kind == NodeKind::NODE_FUNCTION && !ca7.ext(callee.node).function.is_extern() && ca7.ext(callee.node).function.body != NODE_NONE {
                let idecl = self.mg.in_interface(callee.module, callee.node);
                let mut snap = mbe::subs_copy(&self.mg.subs);
                let l7 = snap.len() as u32;
                snap.push(mbe::MSub { pm: callee.module, pnode: idecl, am: rm6, at: rt6, lim: l7 });
                self.bind_conformance(&mut snap, rm6, rt6, DefId { module: callee.module, node: idecl }, conf);
                self.bind_targs(&mut snap, callee.module, ca7.ext(callee.node).function.generics, tg, l7);
                let d9 = Demand { def: callee, sym: sym.clone(), dk: 0, subs: snap, sfx: String::new() };
                self.rec_demand(&d9, 0, 0);
                self.demand.push(d9);
            }
        }
        dst.push_string(sym);
        return true;
    }

    // One vtable member declarator: `<ret> (*<name>)(void *self[, <param types>])`: parameter
    // types `ps` and results `rs` of pool `dm`, from `slot_types`.
    // The C return type of a dyn slot returning `rs` (pool `dm`) into `ret` and `rt`: `void` and
    // TYPE_NONE for no result or a zero-sized one (no C carrier), the result pack for several
    // (`Mangler::ret_pack`). False for an unspellable type.
    fn dyn_ret(self: &mut Self, dm: ModuleId, rs: &Vector<TypeId>, ret: &mut String, rt: &mut TypeId) bool {
        if rs.len() > 1 || rs.len() == 1 && self.mg.arr_result(dm, rs[0]) {
            return self.mg.ret_pack(dm, rs, ret);
        }
        if rs.len() == 1 && !self.mg.is_zst(dm, rs[0]) {
            *rt = rs[0];
            return self.mg.ret_ctype(dm, rs[0], "", ret);
        }
        ret.push_str("void");
        return true;
    }

    // The parameter types of a vtable slot from `start` (interfaces skip the receiver) and its
    // results, read from signature lists `ps`/`rs` of module `dm`.
    fn slot_types(
        self: &mut Self,
        dm: ModuleId,
        ps: NodeList,
        rs: NodeList,
        start: u32,
        tys: &mut Vector<TypeId>,
        rtys: &mut Vector<TypeId>,
    ) bool {
        let da = self.p().module_ast_const(dm);
        rtys.clear();
        for i in 0..rs.len {
            rtys.push(da.type_of(da.slot_type_node(da.list(rs)[i as usize])));
        }
        tys.clear();
        for i in start..ps.len {
            tys.push(da.type_of(da.list(ps)[i as usize]));
        }
        return true;
    }

    // `slot_types` of function-pointer type `sig` (pool `pm`), the signature of a `dyn fn`.
    fn sig_slot_types(self: &mut Self, pm: ModuleId, sig: TypeId, tys: &mut Vector<TypeId>, rtys: &mut Vector<TypeId>) bool {
        let a = self.p().module_ast_const(pm);
        let y = *a.type_at(sig);
        rtys.clear();
        for i in 0..a.sig_len(&y, true) {
            rtys.push(a.sig_at(&y, true, i));
        }
        tys.clear();
        for i in 0..a.sig_len(&y, false) {
            tys.push(a.sig_at(&y, false, i));
        }
        return true;
    }

    fn dyn_sig(self: &mut Self, dm: ModuleId, ps: &Vector<TypeId>, rs: &Vector<TypeId>, name: str, o: &mut String) bool {
        let mut ret = String::new();
        let mut rt = TYPE_NONE;
        let mut ok = self.dyn_ret(dm, rs, &mut ret, &mut rt);
        let mark = o.len();
        if ok {
            o.push_string(&ret);
            o.push_str(" (*");
            o.push_str(name);
            o.push_str(")(void *self");
            for i in 0..ps.len() {
                if !ok {
                    break;
                }
                if self.mg.is_zst(dm, ps[i]) {
                    // Zero-sized by-value params take no slot.
                    continue;
                }
                o.push_str(", ");
                ok = self.mg.param_ctype(dm, ps[i], "", o);
            }
            o.push_str(")");
            ok = ok && self.fn_decl(dm, rt, mark, mark + ret.len() + 1, o);
        }
        if !ok {
            return self.fail("dyn-sig");
        }
        return true;
    }

    /// Ensure the `SC_DYN_<stem>` typedef block (vtable struct + fat value + inline free) is in
    /// `dyn_defs`. Interface vtables carry `__free`/`tid` then every self-taking member in decl
    /// order (defaults included); structural `dyn fn` vtables carry `__free` then `call`.
    pub(package) fn dyn_request(self: &mut Self, pm: ModuleId, t: TypeId) bool {
        let y = *self.p().module_ast_const(pm).type_at(t);
        if y.kind != TypeKind::TYPE_DYN {
            return self.fail("dyn-req");
        }
        if self.mg.rec_on {
            let mut ev = mbe::RecEv::blank(mbe::RK_DYNREQ);
            ev.a = pm;
            ev.b = t;
            self.mg.rec.push(ev);
        }
        let mut stem = self.sget();
        if !self.mg.dyn_stem(pm, &y, &mut stem) {
            self.sput(stem);
            return self.fail("dyn-stem");
        }
        let h = fnv(&stem);
        if self.dyn_def_seen.contains(&h) {
            self.sput(stem);
            return true;
        }
        self.dyn_def_seen.insert(h);
        // The block goes to the forward header, which takes its includes from its own text: what it
        // spells is no use of the unit that requests it first (which one that is varies with the
        // workers).
        let ne = replace(&mut self.mg.no_edges, true);
        let a = self.p().module_ast_const(pm);
        let it = *a.instance(y.as_data.inst);
        let mut tys = Vector::<TypeId>::new();
        let mut rtys = Vector::<TypeId>::new();
        let r0 = self.mg.dyn_reqs.len();
        let mut o = String::new();
        o.push_str("#ifndef SC_DYN_");
        o.push_string(&stem);
        o.push_str("\n#define SC_DYN_");
        o.push_string(&stem);
        o.push_str("\ntypedef struct ");
        o.push_string(&stem);
        o.push_str("__vt {\n    void (*__free)(void *self);\n");
        let mut ok = true;
        if it.decl == NODE_NONE {
            o.push_str("    ");
            ok = self.sig_slot_types(pm, it.args[0], &mut tys, &mut rtys) && self.dyn_sig(
                pm,
                &tys,
                &rtys,
                "call",
                &mut o,
            );
            o.push_str(";\n");
        } else {
            o.push_str("    const char *tid;\n");
            ok = self.vt_fields(pm, &it, &mut tys, &mut rtys, &mut o);
            // Each superinterface's methods follow under the arguments the hierarchy gives it, then
            // one table pointer per superinterface for an upcast.
            let mut sup = Vector::<TypeId>::new();
            ok = ok && self.dyn_supers(pm, t, &mut sup);
            for si in 1..sup.len() {
                if !ok {
                    break;
                }
                let sit = *a.instance(a.type_at(sup[si]).as_data.inst);
                ok = self.vt_fields(pm, &sit, &mut tys, &mut rtys, &mut o);
            }
            for si in 1..sup.len() {
                if !ok {
                    break;
                }
                let sy = *a.type_at(sup[si]);
                let mut ss = String::new();
                ok = self.dyn_request(pm, sup[si]) && self.mg.dyn_stem(pm, &sy, &mut ss);
                o.push_str("    const ");
                o.push_string(&ss);
                o.push_str("__vt *__super_");
                o.push_string(&ss);
                o.push_str(";\n");
            }
        }
        o.push_str("} ");
        o.push_string(&stem);
        o.push_str("__vt;\ntypedef struct ");
        o.push_string(&stem);
        o.push_str("__dyn { void *data; const ");
        o.push_string(&stem);
        o.push_str("__vt *vt; } ");
        o.push_string(&stem);
        o.push_str("__dyn;\nstatic inline void ");
        o.push_string(&stem);
        o.push_str("__dyn_free(");
        o.push_string(&stem);
        o.push_str("__dyn *const d) { d->vt->__free(d->data); }\n#endif\n");
        self.sput(stem);
        // A dyn type the vtable's signatures name must be declared first: its block goes before
        // this one (the stem gate above ends the recursion).
        let mut ri = r0;
        while ok && ri < self.mg.dyn_reqs.len() {
            let rq = *self.mg.dyn_reqs.at(ri);
            ok = self.dyn_request(rq.pm, rq.t);
            ri += 1;
        }
        self.mg.no_edges = ne;
        if ok {
            self.dyn_defs.push_string(&o);
            if self.sh_on {
                self.sh_dyd_k.push(h);
                self.sh_dyd_e.push(self.dyn_defs.len() as u32);
            }
        }
        return ok;
    }

    // The vtable fields of interface instance `it` (pool `pm`): one function pointer per method that
    // takes a receiver, its signature read under the instance's arguments.
    fn vt_fields(
        self: &mut Self,
        pm: ModuleId,
        it: &TyInstance,
        tys: &mut Vector<TypeId>,
        rtys: &mut Vector<TypeId>,
        o: &mut String,
    ) bool {
        let da = self.p().module_ast_const(it.module);
        let nb = self.mg.push_generics(it.module, da.ext(it.decl).interface_def.generics, pm, it);
        let ms = da.ext(it.decl).interface_def.items;
        let mut ok = true;
        for i in 0..ms.len {
            if !ok {
                break;
            }
            let mid = da.list(ms)[i as usize];
            let mn = da.at_const(mid);
            if mn.kind != NodeKind::NODE_FUNCTION || da.ext(mid).function.params.len == 0 {
                // Receiver-less members never dyn-dispatch.
                continue;
            }
            o.push_str("    ");
            let mut nm = String::new();
            self.mg.ident(it.module, da.at_const(da.ext_name(mid)).as_data.name.text, &mut nm);
            ok = self.slot_types(it.module, da.ext(mid).function.params, da.ext(mid).function.returns, 1, tys, rtys) && self.dyn_sig(
                it.module,
                tys,
                rtys,
                &nm,
                o,
            );
            o.push_str(";\n");
        }
        self.mg.pop_subs(nb);
        return ok;
    }

    // The superinterface closure of dyn type `(pm, t)` into `out`: `t` first, then breadth first and
    // each interface once, the dyn type of the arguments its bound gives it (the checker records it
    // on the bound) grounded into pool `pm`. The checker's dyn-compatibility check bounds the
    // closure at 8 interfaces.
    fn dyn_supers(self: &mut Self, pm: ModuleId, t: TypeId, out: &mut Vector<TypeId>) bool {
        out.push(t);
        let a = self.p().module_ast_const(pm);
        let mut scan: usize = 0;
        while scan < out.len() {
            let it = *a.instance(a.type_at(out[scan]).as_data.inst);
            let da = self.p().module_ast_const(it.module);
            let nb = self.mg.push_generics(it.module, da.ext(it.decl).interface_def.generics, pm, &it);
            let bs = da.ext(it.decl).interface_def.bounds;
            let mut ok = true;
            for b in 0..bs.len {
                let bt = da.type_of(da.list(bs)[b as usize]);
                if bt == TYPE_NONE {
                    continue;
                }
                let mut g = TYPE_NONE;
                if !self.mg.ground(it.module, bt, pm, &mut g) {
                    ok = false;
                    break;
                }
                let gd = a.instance(a.type_at(g).as_data.inst).decl;
                let gm = a.instance(a.type_at(g).as_data.inst).module;
                let mut seen = false;
                for k in 0..out.len() {
                    let ki = a.instance(a.type_at(out[k]).as_data.inst);
                    seen = seen || ki.decl == gd && ki.module == gm;
                }
                if !seen {
                    out.push(g);
                }
            }
            self.mg.pop_subs(nb);
            if !ok {
                return self.fail("dyn-super");
            }
            scan += 1;
        }
        return true;
    }

    // Walk method slots of `sup` starting at 2; if `callee.node != NODE_NONE` returns `(slot, true)` on
    // match, else returns `(total_slots, false)`.
    fn vt_scan_slots(self: &Self, pm: ModuleId, sup: &Vector<TypeId>, callee: DefId, iface: NodeId) (u32, bool) {
        let a = self.p().module_ast_const(pm);
        let mut k: u32 = 2;
        for si in 0..sup.len() {
            let it = *a.instance(a.type_at(sup[si]).as_data.inst);
            let da = self.p().module_ast_const(it.module);
            let ms = da.ext(it.decl).interface_def.items;
            for i in 0..ms.len {
                let mid = da.list(ms)[i as usize];
                if da.at_const(mid).kind != NodeKind::NODE_FUNCTION || da.ext(mid).function.params.len == 0 {
                    continue;
                }
                if callee.node != NODE_NONE && it.module == callee.module && it.decl == iface && mid == callee.node {
                    return (k, true);
                }
                k += 1;
            }
        }
        return (k, false);
    }

    /// The vtable slot (in pointers) of interface method `callee` in the table of dyn type `(pm, t)`:
    /// `__free`, `tid`, then each interface's methods that take a receiver in the hierarchy's order.
    /// NONE when it has none; `Free::free` is slot 0.
    pub(package) fn vt_slot(self: &mut Self, pm: ModuleId, t: TypeId, callee: DefId) u32 {
        let ca = self.p().module_ast_const(callee.module);
        let mn = ca.at_const(ca.ext_name(callee.node)).as_data.name.text;
        if self.p().modules.at(callee.module as usize).source.as_str().slice(mn.start as usize, mn.end as usize) == "free" {
            return 0;
        }
        let iface = self.mg.in_interface(callee.module, callee.node);
        let mut sup = Vector::<TypeId>::new();
        if !self.dyn_supers(pm, t, &mut sup) {
            return 0xFFFFFFFF;
        }
        let (k, found) = self.vt_scan_slots(pm, &sup, callee, iface);
        return pick(found, k, 0xFFFFFFFF);
    }

    /// The vtable slot (in pointers) of the table pointer of superinterface dyn type `(dm, dt)` in the
    /// table of dyn type `(pm, t)`: after every method slot. NONE when it is no superinterface.
    pub(package) fn super_slot(self: &mut Self, pm: ModuleId, t: TypeId, dm: ModuleId, dt: TypeId) u32 {
        let mut sup = Vector::<TypeId>::new();
        if !self.dyn_supers(pm, t, &mut sup) {
            return 0xFFFFFFFF;
        }
        let (mut k, _) = self.vt_scan_slots(pm, &sup, DefId { module: 0, node: NODE_NONE }, NODE_NONE);
        let a = self.p().module_ast_const(pm);
        let dy = *self.p().module_ast_const(dm).type_at(dt);
        let dit = *self.p().module_ast_const(dm).instance(dy.as_data.inst);
        for si in 1..sup.len() {
            let it = *a.instance(a.type_at(sup[si]).as_data.inst);
            if it.module == dit.module && it.decl == dit.decl {
                return k;
            }
            k += 1;
        }
        return 0xFFFFFFFF;
    }

    // The instance of the interface that declares `callee` in the hierarchy of dyn type `(pm, t)`:
    // the dyn type's own, or a superinterface's under the arguments the hierarchy gives it.
    fn dyn_iface_inst(self: &mut Self, pm: ModuleId, t: TypeId, callee: DefId, out: &mut TyInstance) bool {
        let iface = self.mg.in_interface(callee.module, callee.node);
        let mut sup = Vector::<TypeId>::new();
        if !self.dyn_supers(pm, t, &mut sup) {
            return false;
        }
        let a = self.p().module_ast_const(pm);
        for k in 0..sup.len() {
            let it = *a.instance(a.type_at(sup[k]).as_data.inst);
            if it.module == callee.module && it.decl == iface {
                *out = it;
                return true;
            }
        }
        return self.fail("dyn-iface");
    }

    // The thunks and vtable slots of interface instance `it` (pool `pm`) for source type
    // `(srm, srt)`: each method dispatches to the conformance with the instance's arguments, a
    // default under the suffix `csfx`.
    fn vt_slots(
        self: &mut Self,
        pm: ModuleId,
        it: &TyInstance,
        srm: ModuleId,
        srt: TypeId,
        pair: &String,
        srcc: &String,
        csfx: &String,
        tys: &mut Vector<TypeId>,
        rtys: &mut Vector<TypeId>,
        tabs: &mut String,
        slots: &mut String,
    ) bool {
        let da = self.p().module_ast_const(it.module);
        // With several conformances to a generic interface, the one with the dyn type's arguments.
        let conf = if it.n != 0 {
            self.conf_for_args(srm, srt, pm, it)
        } else {
            DefId { module: 0, node: NODE_NONE }
        };
        let nb = self.mg.push_generics(it.module, da.ext(it.decl).interface_def.generics, pm, it);
        let ms = da.ext(it.decl).interface_def.items;
        let mut ok = true;
        for i in 0..ms.len {
            if !ok {
                break;
            }
            let mid = da.list(ms)[i as usize];
            let mn = da.at_const(mid);
            if mn.kind != NodeKind::NODE_FUNCTION || da.ext(mid).function.params.len == 0 {
                continue;
            }
            let mut nm = String::new();
            self.mg.ident(it.module, da.at_const(da.ext_name(mid)).as_data.name.text, &mut nm);
            ok = self.slot_types(it.module, da.ext(mid).function.params, da.ext(mid).function.returns, 1, tys, rtys) && self.dyn_thunk(
                it.module,
                mid,
                tys,
                rtys,
                1,
                &nm,
                pair.as_str(),
                srcc.as_str(),
                srm,
                srt,
                conf,
                csfx.as_str(),
                pm,
                it,
                tabs,
            );
            if ok {
                // The thunk body dispatches like a direct call would (custom impl or default).
                slots.push_str(", ");
                slots.push_string(pair);
                slots.push_str("__");
                slots.push_string(&nm);
            }
        }
        self.mg.pop_subs(nb);
        return ok;
    }

    // In a native build, the one type that conforms to the interface of dyn type `(pm, dt)`, a conformance
    // of no parameters to an interface of none: `(em, st)`. An erasure in this build needs a conformance
    // the interface's extends write (a superinterface's own block included), so this build's values of the
    // dyn type hold that type's table: a dyn call checks for it and then calls that type's thunk
    // (`sole_slot`, `lir::lower::Lower::guarded_call`); a value code built apart hands over goes through
    // its table. Logs the interface (`mbe::conf_key`): a conformance added, removed or changed anywhere
    // changes what the section read.
    fn sole_conformer(self: &mut Self, pm: ModuleId, dt: TypeId, em: &mut ModuleId, st: &mut TypeId) bool {
        let a = self.p().module_ast_const(pm);
        let y = *a.type_at(dt);
        if !self.p().native || y.kind != TypeKind::TYPE_DYN {
            return false;
        }
        let di = *a.instance(y.as_data.inst);
        if di.decl == NODE_NONE {
            return false;
        }
        let iface = DefId { module: di.module, node: di.decl };
        if self.mg.rec_on {
            self.mg.mlog.push(mbe::conf_key(self.p(), iface));
        }
        let row = self.p().sole_conformance(iface);
        if di.n != 0 || row == u64::MAX {
            return false;
        }
        *em = (row >> 32) as ModuleId;
        let ea = self.p().module_ast_const(*em);
        let ed = ea.ext_extend(row as NodeId);
        *st = ea.type_of(ed.target_type);
        return ed.generics.len == 0 && *st != TYPE_NONE;
    }

    /// When the interface of dyn type `(pm, dt)` has one conformance (`sole_conformer`): that type's table
    /// `<pair>__vtbl` into `tab` (`dyn_pair`) and the thunk it holds for interface method `callee` (a
    /// method slot of `vt_slot`, past `__free` and `tid`), `<pair>__<method>`, into `out`.
    pub(package) fn sole_slot(
        self: &mut Self,
        pm: ModuleId,
        dt: TypeId,
        callee: DefId,
        tab: &mut String,
        out: &mut String,
    ) bool {
        let mut em: ModuleId = 0;
        let mut st = TYPE_NONE;
        if !self.sole_conformer(pm, dt, &mut em, &mut st) {
            return false;
        }
        let e0 = self.err;
        if !self.dyn_pair(pm, dt, em, st, false, 0, TYPE_NONE, out) {
            self.err = e0;
            return false;
        }
        tab.push_string(out);
        tab.push_str("__vtbl");
        out.push_str("__");
        let ca = self.p().module_ast_const(callee.module);
        self.mg.ident(callee.module, ca.at_const(ca.ext_name(callee.node)).as_data.name.text, out);
        return true;
    }

    // Thunks + the vtable definition for one coercion pair (source type -> dyn stem); `own` makes
    // the vtable's `__free` destroy and deallocate the heap payload, through the allocator `(am, at)`
    // (TYPE_NONE: Global) its `Default` rebuilds. Appends `<pair>` to `pair`.
    pub(package) fn dyn_pair(
        self: &mut Self,
        pm: ModuleId,
        dt: TypeId,
        srm: ModuleId,
        srt: TypeId,
        own: bool,
        am: ModuleId,
        at: TypeId,
        pair: &mut String,
    ) bool {
        if self.mg.rec_on {
            let mut ev = mbe::RecEv::blank(mbe::RK_DYNTAB);
            ev.a = pm;
            ev.b = dt;
            ev.c = srm;
            ev.d = srt;
            ev.h = if own {
                1u64
            } else {
                0
            };
            if at != TYPE_NONE {
                ev.subs.push(mbe::MSub { pnode: NODE_NONE, at: at, lim: 0, pm: 0, am: am });
            }
            self.mg.rec.push(ev);
        }
        let y = *self.p().module_ast_const(pm).type_at(dt);
        if y.kind != TypeKind::TYPE_DYN || !self.dyn_request(pm, dt) {
            return self.fail("dyn-req");
        }
        let mut stem = self.sget();
        let mut src = self.sget();
        let mut ok9 = true;
        if !self.mg.dyn_stem(pm, &y, &mut stem) {
            ok9 = self.fail("dyn-stem");
        } else if !self.mg.type_m(srm, srt, &mut src) {
            ok9 = self.fail("dyn-src");
        } else {
            pair.push_string(&src);
            pair.push_str("__");
            pair.push_string(&stem);
            if own {
                // An owned erasure's table frees the payload, a borrowed one's cannot: two tables,
                // or whichever erasure came first would decide the `__free` slot for both.
                pair.push_str("__box");
            }
            if at != TYPE_NONE {
                // One table per allocator: its `__free` deallocates through that allocator.
                pair.push_str("__");
                ok9 = self.mg.type_m(am, at, pair);
            }
            let h = fnv(pair.as_str());
            if !self.dyn_tab_seen.contains(&h) {
                self.dyn_tab_seen.insert(h);
                // The table lands in the receiver type's instance shard (the interface's when the
                // receiver has no owner module): spell its thunks under that context.
                let od9 = self.mg.owner_dep(srm, srt);
                let own9 = if od9 >= 0 {
                    od9 as ModuleId
                } else {
                    self.p().module_ast_const(pm).instance(y.as_data.inst).module
                };
                if self.lir.is_none() && !self.mg.macro_on && (self.backends[own9 as usize] & BK_LIR) != 0 {
                    // A body's LIR lowering demands it: its LIR waits for the lowering (`lir_put`).
                    self.dyn_due.push(
                        DynDue {
                            pm: pm,
                            dt: dt,
                            srm: srm,
                            srt: srt,
                            own: own,
                            am: am,
                            at: at,
                            pair: pair.clone(),
                            stem: stem.clone(),
                            src: src.clone(),
                            h: h,
                            own9: own9,
                        },
                    );
                } else {
                    let ctx0 = self.mg.mark_ctx;
                    self.mg.mark_ctx = mbe::CTX_INST | own9 as i64;
                    ok9 = ok9 && self.dyn_pair_tabs(pm, dt, srm, srt, own, am, at, pair, &stem, &src, h, own9);
                    self.mg.mark_ctx = ctx0;
                }
            }
        }
        self.sput(src);
        self.sput(stem);
        return ok9;
    }

    fn dyn_pair_tabs(
        self: &mut Self,
        pm: ModuleId,
        dt: TypeId,
        srm: ModuleId,
        srt: TypeId,
        own: bool,
        am: ModuleId,
        at: TypeId,
        pair: &mut String,
        stem: &String,
        src: &String,
        h: u64,
        own9: ModuleId,
    ) bool {
        let sy = *self.p().module_ast_const(srm).type_at(srt);
        let is_clos = sy.kind == TypeKind::TYPE_FUNCTION;
        let saved = replace(&mut self.dyl, DynLir::new(own9, self.lir_on(own9)));
        let ok = self.dyn_pair_tabs_in(pm, dt, srm, srt, own, am, at, pair, stem, src, h, own9, is_clos);
        self.dyl = saved;
        return ok;
    }

    fn dyn_pair_tabs_in(
        self: &mut Self,
        pm: ModuleId,
        dt: TypeId,
        srm: ModuleId,
        srt: TypeId,
        own: bool,
        am: ModuleId,
        at: TypeId,
        pair: &mut String,
        stem: &String,
        src: &String,
        h: u64,
        own9: ModuleId,
        is_clos: bool,
    ) bool {
        let y = *self.p().module_ast_const(pm).type_at(dt);
        let mut srcc = String::new();
        let mut ok = self.mg.ctype(srm, srt, "", &mut srcc);
        let a = self.p().module_ast_const(pm);
        let it = *a.instance(y.as_data.inst);
        let mut tabs = String::new();
        let mut slots = String::new();
        let mut tys = Vector::<TypeId>::new();
        let mut rtys = Vector::<TypeId>::new();
        if ok && it.decl == NODE_NONE {
            // One `call` thunk into the hoisted closure body (env passed as the erased data).
            if !is_clos {
                ok = self.fail("dyn-fnval");
            }
            if ok {
                ok = self.sig_slot_types(pm, it.args[0], &mut tys, &mut rtys) && self.dyn_thunk(
                    pm,
                    NODE_NONE,
                    &tys,
                    &rtys,
                    0,
                    "call",
                    pair.as_str(),
                    &srcc,
                    srm,
                    srt,
                    DefId { module: 0, node: NODE_NONE },
                    "",
                    pm,
                    null,
                    &mut tabs,
                );
                slots.push_str(", ");
                slots.push_string(pair);
                slots.push_str("__call");
            }
        } else if ok {
            slots.push_str(", \"");
            slots.push_string(src);
            slots.push_str("\"");
            ok = self.vt_slots(pm, &it, srm, srt, pair, &srcc, stem, &mut tys, &mut rtys, &mut tabs, &mut slots);
            // Each superinterface's slots under its own conformance, then its table for an upcast
            // (owned like this one).
            let mut sup = Vector::<TypeId>::new();
            ok = ok && self.dyn_supers(pm, dt, &mut sup);
            for si in 1..sup.len() {
                if !ok {
                    break;
                }
                let sy = *a.type_at(sup[si]);
                let sit = *a.instance(sy.as_data.inst);
                let mut ss = String::new();
                ok = self.mg.dyn_stem(pm, &sy, &mut ss) && self.vt_slots(
                    pm,
                    &sit,
                    srm,
                    srt,
                    pair,
                    &srcc,
                    &ss,
                    &mut tys,
                    &mut rtys,
                    &mut tabs,
                    &mut slots,
                );
            }
            for si in 1..sup.len() {
                if !ok {
                    break;
                }
                let mut sp = String::new();
                ok = self.dyn_pair(pm, sup[si], srm, srt, own, am, at, &mut sp);
                slots.push_str(", &");
                slots.push_string(&sp);
                slots.push_str("__vtbl");
                sp.push_str("__vtbl");
                self.dyl.slots.push(sp);
                self.dyl.data.push(true);
            }
        }
        let mut fslot = String::from_str("0");
        if ok && own {
            fslot.truncate(0);
            fslot.push_string(pair);
            fslot.push_str("____free");
            tabs.push_str("static void ");
            tabs.push_string(&fslot);
            tabs.push_str("(void *__self) {\n");
            if self.is_destructible(srm, srt) {
                let mut fe = String::new();
                ok = self.free_expr(srm, srt, &mut fe);
                if ok {
                    tabs.push_str("    ");
                    tabs.push_string(&fe);
                    tabs.push_str("((");
                    tabs.push_string(&srcc);
                    tabs.push_str(" *)__self);\n");
                }
            }
            if self.mg.is_zst(srm, srt) {
                // A zero-sized value occupies no bytes: its box holds the sentinel, which was never allocated.
                tabs.push_str("    (void)__self;\n}\n");
            } else {
                tabs.push_str("    ");
                if at == TYPE_NONE {
                    tabs.push_str("Global__dealloc(");
                    self.push_global_arg(&mut tabs);
                } else if ok {
                    // The allocator the box was made with, rebuilt by its `Default` (the fat value
                    // carries no allocator state; the checker requires `Default`).
                    let mut ds = String::new();
                    ok = self.mg.method_by_name(am, at, "default", &mut ds) && self.mg.method_by_name(
                        am,
                        at,
                        "dealloc",
                        &mut tabs,
                    );
                    tabs.push_str("(");
                    if self.mg.is_zst(am, at) {
                        tabs.push_str("(");
                        tabs.push_string(&ds);
                        tabs.push_str("(), ");
                        ok = ok && self.zst_sentinel_ref(am, at, &mut tabs);
                        tabs.push_str(")");
                    } else {
                        tabs.push_str("&(");
                        ok = ok && self.mg.ctype(am, at, "[1]", &mut tabs);
                        tabs.push_str("){ ");
                        tabs.push_string(&ds);
                        tabs.push_str("() }[0]");
                    }
                }
                tabs.push_str(", __self, sizeof(");
                tabs.push_string(&srcc);
                tabs.push_str("), _Alignof(");
                tabs.push_string(&srcc);
                tabs.push_str("));\n}\n");
            }
            if ok && self.dyl.ok {
                let mut l = replace(&mut self.lir, Option::<Box<lw::Lower>>::None).unwrap();
                self.dyl.ok = l.deref_mut().dyn_free(self, srm, srt, am, at, &fslot, own9);
                self.lir_put(l);
            }
        }
        if ok {
            tabs.push_str("const ");
            tabs.push_string(stem);
            tabs.push_str("__vt ");
            tabs.push_string(pair);
            tabs.push_str("__vtbl = { ");
            tabs.push_string(&fslot);
            tabs.push_string(&slots);
            tabs.push_str(" };\n");
            self.dyn_tabs.push_string(&tabs);
            self.dyn_decls.push_str("extern const ");
            self.dyn_decls.push_string(stem);
            self.dyn_decls.push_str("__vt ");
            self.dyn_decls.push_string(pair);
            self.dyn_decls.push_str("__vtbl;\n");
            self.sh_dyt_k.push(h);
            self.sh_dyt_e.push(self.dyn_tabs.len() as u32);
            self.sh_dyt_e2.push(self.dyn_decls.len() as u32);
            self.dyt_own.push(own9);
            let mut vt = pair.clone();
            vt.push_str("__vtbl");
            if self.dyl.ok {
                let mut l = replace(&mut self.lir, Option::<Box<lw::Lower>>::None).unwrap();
                let fs = if own {
                    fslot.as_str()
                } else {
                    ""
                };
                let named = self.p().module_ast_const(pm).instance(y.as_data.inst).decl != NODE_NONE;
                let _ = l.deref_mut().dyn_table(
                    &vt,
                    fnv(stem.as_str()),
                    fs,
                    named,
                    src.as_str(),
                    &self.dyl.slots,
                    &self.dyl.data,
                    own9,
                );
                self.lir_put(l);
            }
            self.dyt_sym.push(vt);
        }
        return ok;
    }

    // The declared single return type of `fnid` (pool `m`), or TYPE_NONE.
    pub(package) const fn fn_ret_ty(self: &Self, m: ModuleId, fnid: NodeId) TypeId {
        let a = self.p().module_ast_const(m);
        let rs = a.ext(fnid).function.returns;
        if rs.len != 1 {
            return TYPE_NONE;
        }
        let r0 = a.list(rs)[0];
        let tn = a.slot_type_node(r0);
        return a.type_of(tn);
    }

    /// One `--test` wrapper: `void __sc_test_w_<m>_<node>(void *__genv)` constructing the fixture
    /// when the case wants one, calling the case, then tearing the fixture down (user teardown
    /// first, then the type's own free).
    pub(package) fn emit_test_wrapper(
        self: &mut Self,
        tm: ModuleId,
        func: NodeId,
        wants: u8,
        fx_init: NodeId,
        fx_free: NodeId,
        genv_m: ModuleId,
        genv_init: NodeId,
    ) bool {
        self.err = "";
        let mut fname = String::new();
        let tgt = self.mg.method_target(tm, func);
        if !self.mg.fn_sym(tm, func, tgt, &mut fname) {
            return self.fail("test-sym");
        }
        self.out.push_str("void __sc_test_w_");
        self.out.push_u64(tm);
        self.out.push_str("_");
        self.out.push_u64(func);
        self.out.push_str("(void *__genv) {\n  (void)__genv;\n");
        let mut ok = true;
        let mut fxt = TYPE_NONE;
        // The fixture's address: a zero-sized fixture has no storage (its init returns void), so it is the
        // ZST sentinel.
        let mut fxref = String::from_str("&__fx");
        if (wants & 1) != 0 {
            fxt = self.fn_ret_ty(tm, fx_init);
            if fxt == TYPE_NONE {
                ok = self.fail("test-fx");
            }
            let zst = ok && self.mg.is_zst(tm, fxt);
            let mut dl = String::new();
            if zst {
                fxref.clear();
                ok = self.zst_sentinel_ref(tm, fxt, &mut fxref);
            } else if ok {
                ok = self.mg.ctype(tm, fxt, "__fx", &mut dl);
            }
            if ok {
                let mut isym = String::new();
                ok = self.mg.fn_sym(tm, fx_init, self.mg.method_target(tm, fx_init), &mut isym);
                if ok {
                    self.out.push_str("  ");
                    if !zst {
                        self.out.push_string(&dl);
                        self.out.push_str(" = ");
                    }
                    self.out.push_string(&isym);
                    self.out.push_str("();\n");
                }
            }
        }
        if ok {
            self.out.push_str("  ");
            self.out.push_string(&fname);
            self.out.push_str("(");
            if (wants & 1) != 0 {
                self.out.push_string(&fxref);
            }
            if (wants & 2) != 0 {
                if (wants & 1) != 0 {
                    self.out.push_str(", ");
                }
                let gt = self.fn_ret_ty(genv_m, genv_init);
                let mut gc = String::new();
                ok = gt != TYPE_NONE && self.mg.ctype(genv_m, gt, "", &mut gc);
                if ok {
                    self.out.push_str("(const ");
                    self.out.push_string(&gc);
                    self.out.push_str(" *)__genv");
                } else {
                    let _ = self.fail("test-genv");
                }
            }
            self.out.push_str(");\n");
        }
        if ok && (wants & 1) != 0 && fx_free != NODE_NONE {
            let mut fsym = String::new();
            ok = self.mg.fn_sym(tm, fx_free, self.mg.method_target(tm, fx_free), &mut fsym);
            if ok {
                self.out.push_str("  ");
                self.out.push_string(&fsym);
                self.out.push_str("(");
                self.out.push_string(&fxref);
                self.out.push_str(");\n");
            }
        }
        if ok && (wants & 1) != 0 && self.is_destructible(tm, fxt) {
            let mut fe = String::new();
            ok = self.free_expr(tm, fxt, &mut fe);
            if ok {
                self.out.push_str("  ");
                self.out.push_string(&fe);
                self.out.push_str("(");
                self.out.push_string(&fxref);
                self.out.push_str(");\n");
            }
        }
        self.out.push_str("}\n");
        return ok;
    }

    /// The global-env hooks: `__sc_test_genv_init` keeps the env in a static cell; `_free` runs the
    /// user teardown then the type's own free.
    pub(package) fn emit_test_genv(self: &mut Self, gm: ModuleId, ginit: NodeId, gfree: NodeId) bool {
        self.err = "";
        let gt = self.fn_ret_ty(gm, ginit);
        if gt == TYPE_NONE {
            return self.fail("test-genv");
        }
        let mut gdecl = String::new();
        let mut gc = String::new();
        let mut isym = String::new();
        let mut ok = self.mg.ctype(gm, gt, "", &mut gc) && self.mg.fn_sym(
            gm,
            ginit,
            self.mg.method_target(gm, ginit),
            &mut isym,
        );
        // A zero-sized env has no storage (its init returns void): its address is the ZST sentinel.
        let zst = ok && self.mg.is_zst(gm, gt);
        let mut gref = String::new();
        if zst {
            ok = self.zst_sentinel_ref(gm, gt, &mut gref);
        } else if ok {
            ok = self.mg.ctype(gm, gt, "__sc_genv", &mut gdecl);
        }
        if ok {
            self.out.push_str("void *__sc_test_genv_init(void) { ");
            if zst {
                self.out.push_string(&isym);
                self.out.push_str("(); return ");
                self.out.push_string(&gref);
                self.out.push_str("; }\n");
            } else {
                self.out.push_str("static ");
                self.out.push_string(&gdecl);
                self.out.push_str("; __sc_genv = ");
                self.out.push_string(&isym);
                self.out.push_str("(); return &__sc_genv; }\n");
            }
            self.out.push_str("void __sc_test_genv_free(void *__p) {\n  (void)__p;\n");
            if gfree != NODE_NONE {
                let mut fsym = String::new();
                ok = self.mg.fn_sym(gm, gfree, self.mg.method_target(gm, gfree), &mut fsym);
                if ok {
                    self.out.push_str("  ");
                    self.out.push_string(&fsym);
                    self.out.push_str("((");
                    self.out.push_string(&gc);
                    self.out.push_str(" *)__p);\n");
                }
            }
            if ok && self.is_destructible(gm, gt) {
                let mut fe = String::new();
                ok = self.free_expr(gm, gt, &mut fe);
                if ok {
                    self.out.push_str("  ");
                    self.out.push_string(&fe);
                    self.out.push_str("((");
                    self.out.push_string(&gc);
                    self.out.push_str(" *)__p);\n");
                }
            }
            self.out.push_str("}\n");
        }

        if !ok && self.err.len() == 0 {
            return self.fail("test-genv");
        }
        return ok;
    }

    // One dispatch thunk: `static <ret> <pair>__<name>(void *__self, ...) { [return] <impl>((<srcc> *)__self, ...); }`.
    // Interface thunks number args by source param index (`_a1`...); `dyn fn` thunks from `_a0`.
    // `start` numbers the arguments: the receiver an interface slot takes is argument 0.
    fn dyn_thunk(
        self: &mut Self,
        dm: ModuleId,
        mid: NodeId,
        ps: &Vector<TypeId>,
        rs: &Vector<TypeId>,
        start: u32,
        name: str,
        pair: str,
        srcc: str,
        srm: ModuleId,
        srt: TypeId,
        conf: DefId,
        csfx: str,
        wm: ModuleId,
        want: *const TyInstance,
        tabs: &mut String,
    ) bool {
        let mut ret = String::new();
        let mut rt = TYPE_NONE;
        let mut ok = self.dyn_ret(dm, rs, &mut ret, &mut rt);
        let is_void = ret.as_str() == "void";
        let mut head = String::new();
        let mut hdecl: usize = 0;
        if ok {
            head.push_str("static ");
            head.push_string(&ret);
            head.push_str(" ");
            hdecl = head.len();
            head.push_str(pair);
            head.push_str("__");
            head.push_str(name);
            head.push_str("(void *__self");
            for i in 0..ps.len() {
                if !ok {
                    break;
                }
                if self.mg.is_zst(dm, ps[i]) {
                    // Zero-sized by-value params take no slot (forwarding skips them too).
                    continue;
                }
                head.push_str(", ");
                let mut an = String::from_str("_a");
                an.push_u64(start as u64 + i as u64);
                ok = self.mg.param_ctype(dm, ps[i], &an, &mut head);
            }
        }
        let sy = *self.p().module_ast_const(srm).type_at(srt);
        if ok {
            head.push_str(")");
            ok = self.fn_decl(dm, rt, hdecl - ret.len() - 1, hdecl, &mut head);
        }
        if ok {
            head.push_str(" { ");
            if !is_void {
                head.push_str("return ");
            }
            let mut env = true;
            let t0 = head.len();
            let mut t1 = t0;
            let sa = self.p().module_ast_const(sy.module);
            if sy.kind == TypeKind::TYPE_FUNCTION && sa.closure_fact_ref(sy.as_data.decl).is_none() {
                // A function item: its value names this one function, so no env is read.
                ok = self.mg.fn_sym(
                    sy.module,
                    sy.as_data.decl,
                    self.mg.method_target(sy.module, sy.as_data.decl),
                    &mut head,
                );
                t1 = head.len();
                head.push_str("(");
                env = false;
            } else if sy.kind == TypeKind::TYPE_FUNCTION {
                let mut cs = String::new();
                if !self.mg.closure_sym_ty(srm, &sy, &mut cs) {
                    ok = self.fail("dyn-thunk");
                }
                head.push_string(&cs);
                t1 = head.len();
                head.push_str("(");
                // A closure without captures has no env: its value names this one function.
                env = self.p().module_ast_const(sy.module).closure_fact_ref(sy.as_data.decl).unwrap().ncaps != 0;
                if env {
                    // The closure's env param is NON-const (the body frees its captures on call).
                    head.push_str("(");
                    head.push_str(srcc);
                    head.push_str(" *)__self");
                }
            } else if mid == NODE_NONE {
                ok = self.fail("dyn-thunk");
            } else {
                ok = self.iface_target_sym(
                    srm,
                    srt,
                    DefId { module: dm, node: mid },
                    conf,
                    csfx,
                    IfTargs { m: dm, at: [] },
                    wm,
                    want,
                    &mut head,
                );
                t1 = head.len();
                head.push_str("((");
                head.push_str(srcc);
                head.push_str(" *)__self");
                // The method takes `self` by reference: the table's data pointer.
                let ma = self.p().module_ast_const(dm);
                let fp = ma.ext(mid).function.params;
                let k0 = ma.type_at(ma.type_of(ma.list(fp)[0])).kind;
                self.dyl.ok = self.dyl.ok && (k0 == TypeKind::TYPE_REFERENCE || k0 == TypeKind::TYPE_POINTER);
            }
            if ok && self.dyl.ok {
                let mut ts = String::from_str(pair);
                ts.push_str("__");
                ts.push_str(name);
                let tg = String::from_str(head.as_str().slice(t0, t1));
                let mut l = replace(&mut self.lir, Option::<Box<lw::Lower>>::None).unwrap();
                self.dyl.ok = l.deref_mut().dyn_thunk(self, dm, ps, rs, &ts, &tg, env, self.dyl.unit);
                self.lir_put(l);
                self.dyl.slots.push(ts);
                self.dyl.data.push(false);
            }
            for i in 0..ps.len() {
                if self.mg.is_zst(dm, ps[i]) {
                    continue;
                }
                if env {
                    head.push_str(", ");
                }
                env = true;
                head.push_str("_a");
                head.push_u64(start as u64 + i as u64);
            }
            head.push_str("); }\n");
        }
        if ok {
            tabs.push_string(&head);
        }
        return ok;
    }

    // Structural bind: match declared type `(dm, dt)` against concrete `(am, at)`, binding any
    // generic PARAM OF `gens` it names (refs/pointers peel in lockstep; instances match decls and
    // recurse arguments). Bindings append as (param node, pool, type).
    fn unify_bind(
        self: &mut Self,
        dm: ModuleId,
        dt: TypeId,
        am0: ModuleId,
        at0: TypeId,
        gm: ModuleId,
        gens: NodeList,
        out_p: &mut Vector<NodeId>,
        out_m: &mut Vector<ModuleId>,
        out_t: &mut Vector<TypeId>,
        depth: u32,
    ) {
        if depth > 8 || dt == TYPE_NONE || at0 == TYPE_NONE {
            return;
        }
        let mut am = am0;
        let mut at = at0;
        let _ = self.mg.resolve(am0, at0, &mut am, &mut at);
        let dy = *self.p().module_ast_const(dm).type_at(dt);
        let ay = *self.p().module_ast_const(am).type_at(at);
        if dy.kind == TypeKind::TYPE_GENERIC {
            let ga = self.p().module_ast_const(gm);
            for i in 0..gens.len {
                if dy.module == gm && dy.as_data.decl == ga.list(gens)[i as usize] {
                    out_p.push(dy.as_data.decl);
                    out_m.push(am);
                    out_t.push(at);
                    return;
                }
            }
            return;
        }
        if dy.kind == TypeKind::TYPE_REFERENCE || dy.kind == TypeKind::TYPE_POINTER {
            // One-sided peel: a by-ref param matches a VALUE argument (the call spelling adds `&`).
            let mut at2 = at;
            if ay.kind == TypeKind::TYPE_REFERENCE || ay.kind == TypeKind::TYPE_POINTER {
                at2 = ay.as_data.elem;
            }
            self.unify_bind(dm, dy.as_data.elem, am, at2, gm, gens, out_p, out_m, out_t, depth + 1);
            return;
        }
        if dy.kind == ay.kind && dy.arr_like() {
            // A vector, mask or array: its lane or element type, and its length (an array's when
            // both are symbolic).
            if dy.kind != TypeKind::TYPE_MASK {
                self.unify_bind(
                    dm,
                    dy.as_data.arr.elem,
                    am,
                    ay.as_data.arr.elem,
                    gm,
                    gens,
                    out_p,
                    out_m,
                    out_t,
                    depth + 1,
                );
            }
            if dy.is_vec() || dy.arr_sym() && ay.arr_sym() {
                self.unify_bind(
                    dm,
                    dy.as_data.arr.len,
                    am,
                    ay.as_data.arr.len,
                    gm,
                    gens,
                    out_p,
                    out_m,
                    out_t,
                    depth + 1,
                );
            } else if dy.arr_sym() {
                // A concrete array holds its length as a count: a length parameter takes it as a
                // constant of the parameter's type.
                let ly = *self.p().module_ast_const(dm).type_at(dy.as_data.arr.len);
                if ly.kind == TypeKind::TYPE_GENERIC && ly.module == gm {
                    let bt = self.p().const_param_bt(gm, ly.as_data.decl);
                    let ct = unsafe (*self.p().module_ast_ptr(am)).const_value(ay.as_data.arr.len, bt);
                    self.unify_bind(dm, dy.as_data.arr.len, am, ct, gm, gens, out_p, out_m, out_t, depth + 1);
                }
            }
            return;
        }
        if dy.kind == TypeKind::TYPE_INSTANCE && ay.kind == TypeKind::TYPE_INSTANCE {
            let dit = *self.p().module_ast_const(dm).instance(dy.as_data.inst);
            let ait = *self.p().module_ast_const(am).instance(ay.as_data.inst);
            if dit.module == ait.module && dit.decl == ait.decl {
                let mut k: u8 = 0;
                while k < dit.n && k < ait.n {
                    self.unify_bind(
                        dm,
                        dit.args[k as usize],
                        am,
                        ait.args[k as usize],
                        gm,
                        gens,
                        out_p,
                        out_m,
                        out_t,
                        depth + 1,
                    );
                    k += 1;
                }
            }
        }
    }

    // A conversion method WITH its own generics: the receiver instance is the coercion TARGET;
    // the method's params bind by unifying its first declared parameter against the argument.
    // Symbol: `<InstName>__<method>__<bound mangles...>` (the spec rule), demanded accordingly.
    pub(package) fn conv_sym(
        self: &mut Self,
        b: &ir::CoreBody,
        callee: DefId,
        arg_ty: TypeId,
        target_ty: TypeId,
        dst: &mut String,
    ) bool {
        let ca = self.p().module_ast_const(callee.module);
        let tgt = self.mg.method_target(callee.module, callee.node);
        let mut rpm = b.module;
        let rit = self.recv_inst(b, target_ty, tgt, &mut rpm);
        if rit.decl == NODE_NONE {
            return self.fail("conv-recv");
        }
        // Bind the method's own generics from the first declared param vs the argument.
        let gens = ca.ext(callee.node).function.generics;
        let ps = ca.ext(callee.node).function.params;
        let mut bp = Vector::<NodeId>::new();
        let mut bm = Vector::<ModuleId>::new();
        let mut bt = Vector::<TypeId>::new();
        if ps.len != 0 {
            let p0 = ca.list(ps)[0];
            let mut arm = b.module;
            let mut art = arg_ty;
            self.rty(b, arg_ty, &mut arm, &mut art);
            self.unify_bind(callee.module, ca.type_of(p0), arm, art, callee.module, gens, &mut bp, &mut bm, &mut bt, 0);
        }
        if bp.len() as u32 < gens.len {
            // Generics the argument does not name bind from the RESULT (`from<const M>() UInt<M>`).
            let rt0 = self.fn_ret_ty(callee.module, callee.node);
            if rt0 != TYPE_NONE {
                let mut tm0 = b.module;
                let mut tt0 = target_ty;
                self.rty(b, target_ty, &mut tm0, &mut tt0);
                self.unify_bind(callee.module, rt0, tm0, tt0, callee.module, gens, &mut bp, &mut bm, &mut bt, 0);
            }
        }
        if bp.len() as u32 != gens.len {
            return self.fail("conv-bind");
        }
        let mut sym = String::new();
        if !self.mg.inst_name(rpm, &rit, &mut sym) {
            return self.fail("conv-inst");
        }
        // The instance body's prototype lives in the method's declaring module.
        self.mg.mark_used(callee.module);
        sym.push_str("__");
        self.mg.ident(callee.module, ca.at_const(ca.ext_name(callee.node)).as_data.name.text, &mut sym);
        let mut sfx = String::new();
        let mut sok = true;
        for i in 0..bp.len() {
            sfx.push_str("__");
            if !self.mg.type_m(bm[i], bt[i], &mut sfx) {
                sok = false;
                break;
            }
        }
        if !sok {
            return self.fail("conv-targ");
        }
        sym.push_string(&sfx);
        if self.collect_demand && !ca.ext(callee.node).function.is_extern() && ca.ext(callee.node).function.body != NODE_NONE {
            let mut snap = mbe::subs_copy(&self.mg.subs);
            let g0 = snap.len() as u32;
            let ext = self.mg.extend_of(callee.module, callee.node);
            self.bind_recv(&mut snap, callee.module, ext, rpm, &rit);
            for i in 0..bp.len() {
                self.push_bind(&mut snap, callee.module, bp[i], bm[i], bt[i], g0);
            }
            let d9 = Demand { def: callee, sym: sym.clone(), dk: 0, subs: snap, sfx: sfx };
            self.rec_demand(&d9, 0, 0);
            self.demand.push(d9);
        }
        dst.push_string(&sym);
        return true;
    }

    fn const_operand_i64(self: &Self, b: &ir::CoreBody, opid: ir::OperandId, out: &mut i64, depth: u32) bool {
        if depth > 8 || opid == ir::IR_NONE {
            return false;
        }
        let op = b.operand(opid);
        if op.kind == ir::OP_CONST {
            let c = b.constant(op.data);
            if c.kind == ir::CK_BOOL {
                *out = c.val;
                return true;
            }
            // A literal's value is its spelling's (`int_value`).
            return c.kind == ir::CK_INT && c.int_value(self.const_src(b, &c), out);
        }
        if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE {
            return false;
        }
        let pl = b.place(op.data);
        if pl.proj_len != 0 || *self.sx_inline.at(pl.base as usize) == ir::IR_NONE {
            return false;
        }
        return self.const_rvalue_i64(b, *self.sx_inline.at(pl.base as usize), out, depth + 1);
    }

    fn const_rvalue_i64(self: &Self, b: &ir::CoreBody, rid: ir::RvalueId, out: &mut i64, depth: u32) bool {
        if depth > 8 {
            return false;
        }
        let rv = b.rvalue(rid);
        if rv.kind == ir::RV_USE || rv.kind == ir::RV_CAST {
            return self.const_operand_i64(b, rv.a, out, depth + 1);
        }
        if rv.kind == ir::RV_UNARY && rv.b as u8 == tt::TokenType::Bang as u8 {
            let mut a: i64 = 0;
            if self.const_operand_i64(b, rv.a, &mut a, depth + 1) {
                *out = (a == 0) as i64;
                return true;
            }
            return false;
        }
        if rv.kind != ir::RV_BINARY {
            return false;
        }
        let mut a: i64 = 0;
        let mut c: i64 = 0;
        if !self.const_operand_i64(b, rv.a, &mut a, depth + 1) || !self.const_operand_i64(b, rv.b, &mut c, depth + 1) {
            return false;
        }
        let t = rv.c as tt::TokenType;
        if t == tt::TokenType::EqualEqual {
            *out = (a == c) as i64;
        } else if t == tt::TokenType::BangEqual {
            *out = (a != c) as i64;
        } else if t == tt::TokenType::LessThan {
            *out = (a < c) as i64;
        } else if t == tt::TokenType::LessThanEqual {
            *out = (a <= c) as i64;
        } else if t == tt::TokenType::GreaterThan {
            *out = (a > c) as i64;
        } else if t == tt::TokenType::GreaterThanEqual {
            *out = (a >= c) as i64;
        } else if t == tt::TokenType::AmpersandAmpersand {
            *out = (a != 0 && c != 0) as i64;
        } else if t == tt::TokenType::PipePipe {
            *out = (a != 0 || c != 0) as i64;
        } else {
            return false;
        }
        return true;
    }

    fn assert_holds_const(self: &Self, b: &ir::CoreBody, t: &ir::Terminator) bool {
        let mut v: i64 = 0;
        return t.kind == ir::TM_ASSERT && self.const_operand_i64(b, t.a, &mut v, 0) && v != 0;
    }

    // The assert helper for the operand's type: 4 bool, 3 float, 2 unsigned, 1 signed, 0 none.
    fn assert_helper_kind(self: &Self, b: &ir::CoreBody, opid: ir::OperandId) u8 {
        return switch self.int_builtin(b, b.operand(opid).ty) {
            BT_BOOL => 4,
            BT_F32 | BT_F64 => 3,
            BT_CHAR | BT_U8 | BT_U16 | BT_U32 | BT_U64 | BT_USIZE => 2,
            BT_I8 | BT_I16 | BT_I32 | BT_I64 | BT_ISIZE => 1,
            _ => 0,
        };
    }

    /// Claim assert-helper `bit` for this emitter: true when it was not yet claimed.
    const fn assert_helpers_claim(self: &mut Self, bit: u8) bool {
        if (self.assert_helpers & bit) != 0u8 {
            return false;
        }
        self.assert_helpers |= bit;
        return true;
    }

    fn ensure_assert_helper(self: &mut Self, kind: u8) {
        let bit = 1u8 << kind;
        if !self.assert_helpers_claim(bit) {
            return;
        }
        if kind == 1 {
            self.aux.push_str(
                "static inline void __sc_assert_i64(int64_t l, int64_t r, bool eq, const char *e, const char *f, unsigned long long n) { if ((l == r) != eq) { fprintf(stderr, \"assertion failed: `%s`\\n  left:  %lld\\n  right: %lld\\n  at %s:%llu\\n\", e, (long long)l, (long long)r, f, n); fflush(NULL); abort(); } }\n",
            );
        } else if kind == 2 {
            self.aux.push_str(
                "static inline void __sc_assert_u64(uint64_t l, uint64_t r, bool eq, const char *e, const char *f, unsigned long long n) { if ((l == r) != eq) { fprintf(stderr, \"assertion failed: `%s`\\n  left:  %llu\\n  right: %llu\\n  at %s:%llu\\n\", e, (unsigned long long)l, (unsigned long long)r, f, n); fflush(NULL); abort(); } }\n",
            );
        } else if kind == 3 {
            self.aux.push_str(
                "static inline void __sc_assert_f64(double l, double r, bool eq, const char *e, const char *f, unsigned long long n) { if ((l == r) != eq) { fprintf(stderr, \"assertion failed: `%s`\\n  left:  %g\\n  right: %g\\n  at %s:%llu\\n\", e, l, r, f, n); fflush(NULL); abort(); } }\n",
            );
        } else if kind == 4 {
            self.aux.push_str(
                "static inline void __sc_assert_bool(bool l, bool r, bool eq, const char *e, const char *f, unsigned long long n) { if ((l == r) != eq) { fprintf(stderr, \"assertion failed: `%s`\\n  left:  %s\\n  right: %s\\n  at %s:%llu\\n\", e, l ? \"true\" : \"false\", r ? \"true\" : \"false\", f, n); fflush(NULL); abort(); } }\n",
            );
        }
        self.aux_mark(1u64 | bit as u64 << 1, 0xFFFF);
    }

    // `(Global *)&<sentinel>`, the allocator argument of a fixed-text `Global__alloc` /
    // `Global__dealloc` call: the context needs Global's prototypes.
    fn push_global_arg(self: &mut Self, o: &mut String) {
        let g = self.p().prelude_lookup("Global", true);
        self.mg.mark_used(g.mid);
        self.mg.need_name(fnv("Global"), false);
        o.push_str("(Global *)&");
        self.sentinel(1, o);
    }

    // Close one `aux` entry: its shard key, end offset and owner (0xFFFF = shared helper).
    fn aux_mark(self: &mut Self, key: u64, own: ModuleId) {
        self.sh_aux_k.push(key);
        self.sh_aux_e.push(self.aux.len() as u32);
        self.aux_own.push(own);
    }

    /// Record that module `own`'s prototype header needs the definition of C type `name` (see
    /// `hdr_k`): a result carrier its `_ret` typedef names.
    fn hdr_dep(self: &mut Self, own: ModuleId, name: str) {
        self.hdr_k.push(own);
        self.hdr_h.push(fnv(name));
    }

    /// Replay one cached `aux` entry (see `aux_mark`): a `_ret` typedef lands as is, a shared
    /// assert helper only when this emitter has not defined it yet.
    pub(package) fn aux_replay(self: &mut Self, key: u64, own: ModuleId, text: str) {
        if key != 0 && !self.assert_helpers_claim((key >> 1) as u8) {
            return;
        }
        self.aux.push_str(text);
        self.aux_mark(key, own);
    }

    fn emit_forwarded_assert(
        self: &mut Self,
        o: &mut String,
        b: &ir::CoreBody,
        t: &ir::Terminator,
        line: u64,
        handled: &mut bool,
    ) bool {
        *handled = false;
        if t.args_len != 4 {
            return true;
        }
        let lo = b.oper_arg(t.args_start as usize);
        let ro = b.oper_arg((t.args_start + 1) as usize);
        let mut forwarded = false;
        let lop = b.operand(lo);
        if lop.kind == ir::OP_COPY || lop.kind == ir::OP_MOVE {
            let pl = b.place(lop.data);
            forwarded = (pl.proj_len == 0 || pl.proj_len == 1 && b.proj(pl.proj_start).kind == ir::PJ_DEREF) && *self.sx_call_fwd.at(
                pl.base as usize,
            );
        }
        if !forwarded {
            let rop = b.operand(ro);
            if rop.kind == ir::OP_COPY || rop.kind == ir::OP_MOVE {
                let pl = b.place(rop.data);
                forwarded = (pl.proj_len == 0 || pl.proj_len == 1 && b.proj(pl.proj_start).kind == ir::PJ_DEREF) && *self.sx_call_fwd.at(
                    pl.base as usize,
                );
            }
        }
        let kind = self.assert_helper_kind(b, lo);
        if !forwarded || kind == 0 || self.assert_helper_kind(b, ro) != kind {
            return true;
        }
        self.ensure_assert_helper(kind);
        o.push_str("  __sc_assert_");
        o.push_str(
            if kind == 1 {
                "i64"
            } else if kind == 2 {
                "u64"
            } else if kind == 3 {
                "f64"
            } else {
                "bool"
            },
        );
        o.push_str("(");
        if !self.emit_operand(b, lo, o) {
            return false;
        }
        o.push_str(", ");
        if !self.emit_operand(b, ro, o) {
            return false;
        }
        o.push_str(", ");
        o.push_str(mbe::if_s(t.sw_len == 2, "true", "false"));
        o.push_str(", \"");
        let src = self.p().modules.at(b.module as usize).source.as_str();
        let lsp = b.constant(b.operand(b.oper_arg((t.args_start + 2) as usize)).data);
        let rsp = b.constant(b.operand(b.oper_arg((t.args_start + 3) as usize)).data);
        push_assert_src(src.slice(lsp.raw.start as usize, lsp.raw.end as usize), ESC_C, o);
        o.push_str(mbe::if_s(t.sw_len == 2, " == ", " != "));
        push_assert_src(src.slice(rsp.raw.start as usize, rsp.raw.end as usize), ESC_C, o);
        o.push_str("\", \"");
        push_c_escaped(self.p().assert_file(b.module as usize), o);
        o.push_str("\", ");
        o.push_u64(line);
        o.push_str(");\n");
        *handled = true;
        return true;
    }

    // Emit the negation of a boolean operand into `dst`. When the operand is an inlined comparison,
    // its operator folds (`!(a == b)` reads as `a != b`), so a failing-assert test spells the
    // relation directly. Equality flips for any type; ordering flips only for non-float operands
    // (a NaN makes `!(x < y)` and `x >= y` differ). Anything else falls back to `!(operand)`.
    fn emit_cond_negated(self: &mut Self, b: &ir::CoreBody, opid: ir::OperandId, dst: &mut String) bool {
        let op = b.operand(opid);
        if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
            let pl = b.place(op.data);
            if pl.proj_len == 0 && *self.sx_inline.at(pl.base as usize) != ir::IR_NONE {
                let rv = b.rvalue(*self.sx_inline.at(pl.base as usize));
                if rv.kind == ir::RV_BINARY {
                    let mut x = rv.a;
                    let r = self.cmp_fold(b, &rv, &mut x);
                    if r >= 0 {
                        return self.emit_cmp_const(b, x, r == 0, dst);
                    }
                    let mut rm = b.module;
                    let mut rt = TYPE_NONE;
                    let aref = self.bin_op_ty(b, rv.a, &mut rm, &mut rt);
                    if !self.is_str_ty(rm, rt) && !self.op_dispatch_agg(rm, rt) {
                        let yk = *self.p().module_ast_const(rm).type_at(rt);
                        let is_float = yk.kind == TypeKind::TYPE_BUILTIN && (yk.builtin() == BuiltinType::BT_F32 || yk.builtin() == BuiltinType::BT_F64);
                        let t = rv.c as tt::TokenType;
                        let mut fop: str<'static> = "";
                        if t == tt::TokenType::EqualEqual {
                            fop = "!=";
                        } else if t == tt::TokenType::BangEqual {
                            fop = "==";
                        } else if !is_float {
                            if t == tt::TokenType::LessThan {
                                fop = ">=";
                            } else if t == tt::TokenType::GreaterThan {
                                fop = "<=";
                            } else if t == tt::TokenType::LessThanEqual {
                                fop = ">";
                            } else if t == tt::TokenType::GreaterThanEqual {
                                fop = "<";
                            }
                        }
                        if fop.len() != 0 {
                            // no enclosing parentheses: the caller wraps this in `if (..)`, and a
                            // second pair around an equality would trip -Wparentheses-equality.
                            let mut bm = b.module;
                            let mut bt = TYPE_NONE;
                            let bref = self.bin_op_ty(b, rv.b, &mut bm, &mut bt);
                            let pc = self.ptr_order_cast(rm, rt, t);
                            dst.push_str(pc);
                            let mut ok = self.emit_op_d(b, rv.a, aref, dst);
                            dst.push_str(" ");
                            dst.push_str(fop);
                            dst.push_str(" ");
                            dst.push_str(pc);
                            if ok {
                                ok = self.emit_op_d(b, rv.b, bref, dst);
                            }
                            return ok;
                        }
                    }
                }
            }
        }
        dst.push_str("!(");
        let ok = self.emit_operand(b, opid, dst);
        dst.push_str(")");
        return ok;
    }

    // `  left:  <value>` diagnostics for a failed assert_eq/ne, formatted per operand type;
    // unprintable types skip the line rather than fail the emission.
    fn assert_value_line(self: &mut Self, o: &mut String, b: &ir::CoreBody, label: str, opid: ir::OperandId) bool {
        let mut ev = self.sget();
        let ok = self.emit_operand(b, opid, &mut ev);
        if ok {
            self.assert_value_line_i(o, b, label, opid, &ev);
        }
        self.sput(ev);
        return ok;
    }

    fn assert_value_line_i(
        self: &mut Self,
        o: &mut String,
        b: &ir::CoreBody,
        label: str,
        opid: ir::OperandId,
        ev: &String,
    ) {
        let k = self.assert_helper_kind(b, opid);
        if k != 0 {
            o.push_str("fprintf(stderr, \"  ");
            o.push_str(label);
            o.push_str(
                switch k {
                    1 => " %lld\\n\", (long long)(",
                    2 => " %llu\\n\", (unsigned long long)(",
                    3 => " %g\\n\", (double)(",
                    _ => " %s\\n\", (",
                },
            );
            o.push_string(ev);
            o.push_str(mbe::if_s(k == 4, ") ? \"true\" : \"false\"); ", ")); "));
            return;
        }
        let y = self.rty_y(b, b.operand(opid).ty);
        if y.kind == TypeKind::TYPE_STRUCT {
            if self.is_prelude(y.module, y.as_data.decl, "str") {
                o.push_str("fprintf(stderr, \"  ");
                o.push_str(label);
                o.push_str(" \\\"%.*s\\\"\\n\", (int)(");
                o.push_string(ev);
                o.push_str(").len, (const char *)(");
                o.push_string(ev);
                o.push_str(").ptr); ");
                return;
            }
        }
    }

    // Preemption safepoints print only when the package uses the coroutine runtime, and never inside the
    // runtime itself (`loader::runtime_path`: its loops hold locks across iterations, and its signal
    // handlers must not reach the scheduler).
    fn safepoints_on(self: &mut Self, m: ModuleId) bool {
        if self.uses_tasks == 0 {
            self.uses_tasks = 1;
            if self.p().find("std::parallel::runtime") >= 0 {
                self.uses_tasks = 2;
            }
        }
        if self.uses_tasks != 2 {
            return false;
        }
        if m as usize < self.p().modules.len() {
            return !loader::runtime_path(&self.p().modules.at(m as usize).path);
        }
        return true;
    }

    // Does body `b`, under the current substitutions, print its preemption ticks? A std body whose
    // user code runs only through bound dispatch (`Package::co_inst_on`) prints them only when a
    // binding names a type whose methods can be user code; with std types alone its loops are bounded
    // by their inputs.
    pub(package) fn ticks_on(self: &mut Self, b: &ir::CoreBody) bool {
        if !self.safepoints_on(b.module) {
            return false;
        }
        if !b.inst_ticks {
            return true;
        }
        let ow = b.owner;
        // The body's own parameters are declared in its module; other frames belong to the
        // instances it is emitted within.
        for i in 0..self.mg.subs.len() {
            let sb = *self.mg.subs.at(i);
            if sb.pm != ow.module {
                continue;
            }
            let mut rm = sb.am;
            let mut rt = sb.at;
            if !self.mg.resolve(sb.am, sb.at, &mut rm, &mut rt) {
                return true;
            }
            if self.user_type(rm, rt, 0) && (self.param_has_method_bound(sb.pm, sb.pnode) || self.is_destructible(
                rm,
                rt,
            )) {
                return true;
            }
        }
        return false;
    }

    // Can a method of type `(m, t)` be user code: does it name, at any depth, a type declared
    // outside std, a function or closure, a `dyn` value, or an unbound parameter?
    fn user_type(self: &Self, m: ModuleId, t: TypeId, depth: u32) bool {
        if depth > 16 || t == TYPE_NONE {
            return true;
        }
        let a = self.p().module_ast_const(m);
        let y = *a.type_at(t);
        let k = y.kind;
        if k == TypeKind::TYPE_BUILTIN || k == TypeKind::TYPE_NEVER || k == TypeKind::TYPE_CONST || k == TypeKind::TYPE_CONST_EXPR {
            return false;
        }
        if k == TypeKind::TYPE_POINTER || k == TypeKind::TYPE_REFERENCE || k == TypeKind::TYPE_SLICE {
            return self.user_type(m, y.as_data.elem, depth + 1);
        }
        if k == TypeKind::TYPE_ARRAY {
            return self.user_type(m, y.as_data.arr.elem, depth + 1);
        }
        if k == TypeKind::TYPE_STRUCT || k == TypeKind::TYPE_ENUM {
            return !self.std_module(y.module);
        }
        if k == TypeKind::TYPE_INSTANCE {
            let it = *a.instance(y.as_data.inst);
            if !self.std_module(it.module) {
                return true;
            }
            for i in 0..it.n {
                if self.user_type(m, it.args[i as usize], depth + 1) {
                    return true;
                }
            }
            return false;
        }
        return true;
    }

    const fn std_module(self: &Self, m: ModuleId) bool {
        let pth = self.p().modules.at(m as usize).path.as_str();
        return pth.starts_with("std::") || pth.starts_with("__std::");
    }

    // A `@blocking` extern function (non-variadic): calls route through a pool wrapper.
    fn blocking_callee(self: &Self, d: DefId) bool {
        let a = self.p().module_ast_const(d.module);
        if a.at_const(d.node).kind != NodeKind::NODE_FUNCTION || a.ext(d.node).function.is_variadic() {
            return false;
        }
        return a.attr_of(d.node, AttrKind::ATTR_BLOCKING) != null;
    }

    // env typedef + pool trampoline + wrapper for one `@blocking` callee (emitted once, into the
    // shared instance TU; call sites everywhere link against the wrapper).
    fn blk_wrapper(self: &mut Self, d: DefId) bool {
        if self.mg.rec_on {
            let mut ev = mbe::RecEv::blank(mbe::RK_BLK);
            ev.a = d.module;
            ev.b = d.node;
            self.mg.rec.push(ev);
        }
        let key = d.module as u64 << 32 | d.node as u64;
        let hit = self.blk_seen.contains(&key);
        if hit {
            return true;
        }
        self.blk_seen.insert(key);
        // The wrapper lands in the callee module's instance shard: spell it under that context.
        let ctx0 = self.mg.mark_ctx;
        self.mg.mark_ctx = mbe::CTX_INST | d.module as i64;
        let ok = self.blk_wrapper_defs(d, key);
        self.mg.mark_ctx = ctx0;
        return ok;
    }

    // The LIR of extern fn `d`'s wrapper; the module's C instance unit defines one LIR cannot.
    fn blk_lir(self: &mut Self, d: DefId) {
        let ctx0 = self.mg.mark_ctx;
        self.mg.mark_ctx = mbe::CTX_INST | d.module as i64;
        let mut nm = String::new();
        let _ = self.mg.fn_sym(d.module, d.node, DefId { module: 0, node: NODE_NONE }, &mut nm);
        let mut full = String::new();
        self.blk_name(d, &mut full);
        self.mg.mark_ctx = ctx0;
        let blocking = self.blocking_callee(d);
        let mut l = replace(&mut self.lir, Option::<Box<lw::Lower>>::None).unwrap();
        if !l.deref_mut().blk_wrapper(self, d, &full, &nm, blocking) {
            l.conly.push(d.module);
            l.conly_why.push(format("the wrapper `{}` has no LIR", full.as_str()));
        }
        self.lir = Some(l);
    }

    /// The LIR, taken for good (`driver::emit::lir_stage`): nothing the lowering demanded is left to lower.
    pub(package) fn lir_done(self: &mut Self) Option<Box<lw::Lower>> {
        assert(
            self.blk_due.len() == 0 && self.dyn_due.len() == 0,
            "cemit: the lowering left demands when the LIR leaves",
        );
        return replace(&mut self.lir, Option::<Box<lw::Lower>>::None);
    }

    // Give the LIR back after a lowering, then lower the wrappers that lowering spelled (`blk_due`).
    pub(package) fn lir_put(self: &mut Self, l: Box<lw::Lower>) {
        self.lir = Some(l);
        let mut i: usize = 0;
        // A wrapper's lowering may spell another wrapper: each is spelled once (`blk_seen`).
        while i < self.blk_due.len() {
            let d = self.blk_due[i];
            i += 1;
            self.blk_lir(d);
        }
        self.blk_due.truncate(0);
        if self.dyn_flushing {
            return;
        }
        // The dyn tables the lowering demanded; a table's thunks may demand more, each once
        // (`dyn_tab_seen`).
        self.dyn_flushing = true;
        let mut k: usize = 0;
        while k < self.dyn_due.len() {
            let d = self.dyn_due.at(k);
            let mut pair = d.pair.clone();
            let stem = d.stem.clone();
            let src = d.src.clone();
            let own9 = d.own9;
            let ctx0 = self.mg.mark_ctx;
            self.mg.mark_ctx = mbe::CTX_INST | own9 as i64;
            let _ = self.dyn_pair_tabs(d.pm, d.dt, d.srm, d.srt, d.own, d.am, d.at, &mut pair, &stem, &src, d.h, own9);
            k += 1;
            self.mg.mark_ctx = ctx0;
        }
        self.dyn_due.truncate(0);
        self.dyn_flushing = false;
    }

    // The name of the `@blocking` wrapper of extern fn `d`: `__sc_blk_` and `blk_stem`.
    fn blk_name(self: &mut Self, d: DefId, out: &mut String) {
        out.push_str("__sc_blk_");
        self.blk_stem(d, out);
    }

    // The declaring module's path (`::` as `__`), `__` and the fn's C name: two modules that bind one C
    // function get a wrapper each.
    fn blk_stem(self: &mut Self, d: DefId, out: &mut String) {
        let path = self.p().modules.at(d.module as usize).path.as_str();
        for i in 0..path.len() {
            let c = path[i];
            out.push_byte(
                if c >= b'a' && c <= b'z' || c >= b'A' && c <= b'Z' || c >= b'0' && c <= b'9' {
                    c
                } else {
                    b'_'
                },
            );
        }
        out.push_str("__");
        let a = self.p().module_ast_const(d.module);
        self.mg.c_ident(d.module, a.at_const(a.ext_name(d.node)).as_data.name.text, out);
    }

    fn blk_wrapper_defs(self: &mut Self, d: DefId, key: u64) bool {
        let a = self.p().module_ast_const(d.module);
        let f = a.ext(d.node).function;
        // The C symbol the wrapper calls: the `@import` pin, a scoped header's alias.
        let mut nm = String::new();
        let _ = self.mg.fn_sym(d.module, d.node, DefId { module: 0, node: NODE_NONE }, &mut nm);
        let mut wn = String::new(); // the wrapper's name after `__sc_blk_`
        self.blk_stem(d, &mut wn);
        let mut rt = TYPE_NONE;
        if f.returns.len == 1 {
            rt = a.type_of(a.list(f.returns)[0]);
        }
        let mut rty = String::new();
        let mut is_void = rt == TYPE_NONE;
        if !is_void {
            let y = *a.type_at(rt);
            is_void = y.kind == TypeKind::TYPE_BUILTIN && y.builtin() == BuiltinType::BT_VOID;
        }
        // The env holds the values as the signatures pass them (a 128-bit integer as C's `__int128`:
        // `Mangler::ret_ctype`).
        if is_void {
            rty.push_str("void");
        } else if !self.mg.ret_ctype(d.module, rt, "", &mut rty) {
            return false;
        }
        let np = f.params.len;
        let mut env = String::from_str("typedef struct { ");
        let mut wrap_params = String::new();
        for k in 0..np {
            let pid = a.list(f.params)[k as usize];
            let pt = a.type_of(a.at_const(pid).as_data.parameter.ty);
            let mut an = String::from_str("a");
            an.push_u64(k);
            if !self.mg.ret_ctype(d.module, pt, &an, &mut env) {
                return false;
            }
            env.push_str("; ");
            if k != 0 {
                wrap_params.push_str(", ");
            }
            if !self.mg.param_ctype(d.module, pt, &an, &mut wrap_params) {
                return false;
            }
        }
        if np == 0 {
            wrap_params.push_str("void");
        }
        if !is_void {
            if !self.mg.ret_ctype(d.module, rt, "r", &mut env) {
                return false;
            }
            env.push_str("; ");
        }
        env.push_str("} __sc_blk_");
        env.push_string(&wn);
        env.push_str("_env;\n");
        if self.blocking_callee(d) {
            self.blk_defs.push_string(&env);
            self.blk_defs.push_str("static void __sc_blk_");
            self.blk_defs.push_string(&wn);
            self.blk_defs.push_str("_run(void *__e) { __sc_blk_");
            self.blk_defs.push_string(&wn);
            self.blk_defs.push_str("_env *__v = (__sc_blk_");
            self.blk_defs.push_string(&wn);
            self.blk_defs.push_str("_env *)__e; ");
            // C declares the extern's pointers to arrays of aggregates as pointers to the arrays, the
            // wrapper's as wrapper pointers (`Mangler::ptr_wraps`): those values convert.
            if !is_void {
                self.blk_defs.push_str("__v->r = ");
                if self.wrap_ptr_in(d.module, rt) {
                    self.blk_defs.push_str("(void *)");
                }
            }
            self.blk_defs.push_string(&nm);
            if !self.emit_blk_call_args(d, f.params, np, true) {
                return false;
            }
            if !self.emit_blk_decl(d, &wn, &rty, &wrap_params, rt, false) {
                return false;
            }
            self.blk_defs.push_str(" { __sc_blk_");
            self.blk_defs.push_string(&wn);
            self.blk_defs.push_str("_env __v; ");
            for k in 0..np {
                let pid = a.list(f.params)[k as usize];
                let pt = a.type_of(a.at_const(pid).as_data.parameter.ty);
                if a.type_at(pt).kind == TypeKind::TYPE_ARRAY {
                    // C cannot assign an array: the env field takes a copy of the caller's.
                    self.blk_defs.push_str("memcpy(__v.a");
                    self.blk_defs.push_u64(k);
                    self.blk_defs.push_str(", a");
                    self.blk_defs.push_u64(k);
                    self.blk_defs.push_str(", sizeof(__v.a");
                    self.blk_defs.push_u64(k);
                    self.blk_defs.push_str(")); ");
                    continue;
                }
                self.blk_defs.push_str("__v.a");
                self.blk_defs.push_u64(k);
                self.blk_defs.push_str(" = a");
                self.blk_defs.push_u64(k);
                self.blk_defs.push_str("; ");
            }
            self.blk_defs.push_str("__sc_blocking_run(__sc_blk_");
            self.blk_defs.push_string(&wn);
            self.blk_defs.push_str("_run, &__v); ");
            if !is_void {
                self.blk_defs.push_str("return __v.r; ");
            }
            self.blk_defs.push_str("}\n");
        } else if !self.copy_thunk_def(d, &wn, &nm, &rty, &wrap_params, rt, is_void) {
            return false;
        }
        if self.lir_on(d.module) {
            self.blk_lir(d);
        } else if !self.mg.macro_on && (self.backends[d.module as usize] & BK_LIR) != 0 {
            // A call a lowering spells: the LIR is out until that lowering ends.
            self.blk_due.push(d);
        }
        // Cross-TU call sites see the wrapper through the shared protos.
        if !self.emit_blk_decl(d, &wn, &rty, &wrap_params, rt, true) {
            return false;
        }
        self.blk_protos.push_str(";\n");
        self.sh_blk_k.push(key);
        self.sh_blk_e.push(self.blk_defs.len() as u32);
        self.sh_blk_e2.push(self.blk_protos.len() as u32);
        return true;
    }

    fn emit_blk_decl(
        self: &mut Self,
        d: DefId,
        wn: &String,
        rty: &String,
        wrap_params: &String,
        rt: TypeId,
        proto: bool,
    ) bool {
        let mut buf = if proto {
            replace(&mut self.blk_protos, String::new())
        } else {
            replace(&mut self.blk_defs, String::new())
        };
        let bm = buf.len();
        buf.push_string(rty);
        buf.push_str(" __sc_blk_");
        buf.push_string(wn);
        buf.push_str("(");
        buf.push_string(wrap_params);
        buf.push_str(")");
        let ok = self.fn_decl(d.module, rt, bm, bm + rty.len() + 1, &mut buf);
        if proto {
            self.blk_protos = buf;
        } else {
            self.blk_defs = buf;
        }
        return ok;
    }

    // For a parameter of type `pt` of extern fn `d` that the emitted prototype spells `T const (*)[M]`
    // (a nested array of a header-less extern: ISO C before C23 takes the non-const array only through
    // a cast, `-Wpedantic`), write the cast to `o`. A header declares its own parameter type.
    fn ext_nested_cast(self: &mut Self, d: DefId, pt: TypeId, o: &mut String) bool {
        let a = self.p().module_ast_const(d.module);
        let y = *a.type_at(pt);
        if y.kind != TypeKind::TYPE_ARRAY || a.type_at(y.as_data.arr.elem).kind != TypeKind::TYPE_ARRAY || self.ext_backs(
            &skey_mix(0, d.module as u64 << 32 | d.node as u64),
        ) {
            return true;
        }
        o.push_str("(");
        let ok = self.mg.param_ctype(d.module, y.as_data.arr.elem, "(*)", o);
        o.push_str(")");
        return ok;
    }

    // The wrapper of extern fn `d` (`extern_arr_callee`) that is no `@blocking` one: `<wrapper
    // name>(<params>)` copies each array argument into a local and calls the C function `nm` with the
    // copies. The wrapper's frame holds the copies for the call only.
    fn copy_thunk_def(
        self: &mut Self,
        d: DefId,
        wn: &String,
        nm: str,
        rty: &String,
        wrap_params: &String,
        rt: TypeId,
        is_void: bool,
    ) bool {
        let a = self.p().module_ast_const(d.module);
        let f = a.ext(d.node).function;
        if !self.emit_blk_decl(d, wn, rty, wrap_params, rt, false) {
            return false;
        }
        self.blk_defs.push_str(" { ");
        for k in 0..f.params.len {
            let pid = a.list(f.params)[k as usize];
            let pt = a.type_of(a.at_const(pid).as_data.parameter.ty);
            if a.type_at(pt).kind != TypeKind::TYPE_ARRAY {
                continue;
            }
            let mut cn = String::from_str("c");
            cn.push_u64(k);
            if !self.mg.ctype(d.module, pt, &cn, &mut self.blk_defs) {
                return false;
            }
            self.blk_defs.push_str("; memcpy(c");
            self.blk_defs.push_u64(k);
            self.blk_defs.push_str(", a");
            self.blk_defs.push_u64(k);
            self.blk_defs.push_str(", sizeof(c");
            self.blk_defs.push_u64(k);
            self.blk_defs.push_str(")); ");
        }
        if !is_void {
            self.blk_defs.push_str("return ");
            if self.wrap_ptr_in(d.module, rt) {
                self.blk_defs.push_str("(void *)");
            }
        }
        self.blk_defs.push_str(nm);
        return self.emit_blk_call_args(d, f.params, f.params.len, false);
    }

    fn emit_blk_call_args(self: &mut Self, d: DefId, params: NodeList, np: u32, from_env: bool) bool {
        let a = self.p().module_ast_const(d.module);
        self.blk_defs.push_str("(");
        for k in 0..np {
            if k != 0 {
                self.blk_defs.push_str(", ");
            }
            let pid = a.list(params)[k as usize];
            let pt = a.type_of(a.at_const(pid).as_data.parameter.ty);
            if self.wrap_ptr_in(d.module, pt) {
                self.blk_defs.push_str("(void *)");
            }
            let mut bd = replace(&mut self.blk_defs, String::new());
            let okc = self.ext_nested_cast(d, pt, &mut bd);
            self.blk_defs = bd;
            if !okc {
                return false;
            }
            if from_env {
                self.blk_defs.push_str("__v->a");
            } else {
                self.blk_defs.push_str(mbe::if_s(a.type_at(pt).kind == TypeKind::TYPE_ARRAY, "c", "a"));
            }
            self.blk_defs.push_u64(k);
        }
        self.blk_defs.push_str("); }\n");
        return true;
    }

    // The memo keys carry the emission context (the cross-TU edge is per context), so entries
    // of every instance-shard context coexist through the drain; a module context starts empty.
    fn sym_memo_ctx_check(self: &mut Self) {
        if self.sym_memo_ctx != self.mg.mark_ctx {
            if self.sym_memo_ctx < mbe::CTX_INST || self.mg.mark_ctx < mbe::CTX_INST {
                self.sym_memo.clear();
                self.sym_pool.clear();
                self.sym_off.clear();
                self.sym_len.clear();
                self.sym_hash.clear();
            }
            self.sym_memo_ctx = self.mg.mark_ctx;
        }
    }

    // The memo key of `k` under the current context.
    const fn sym_mk(self: &Self, k: u64) u64 {
        return k ^ ((self.mg.mark_ctx + 2) as u64).wrapping_mul(0x9E3779B97F4A7C15u64);
    }

    // The reserved-identifier hash of a plain concrete call's memoized symbol, or 0 when the memo
    // holds none for `callee` (a spelling is then needed).
    fn sym_memo_hash(self: &mut Self, callee: DefId) u64 {
        self.sym_memo_ctx_check();
        let mk = self.sym_mk(skey_mix(0, callee.module as u64 << 32 | callee.node as u64));
        return switch self.sym_memo.get(&mk) {
            Some(s) => self.sym_hash[(*s) as usize],
            None => 0u64,
        };
    }

    // FNV-1a fold of the active substitution env into `h`, then of receiver instance `rit` (pool
    // `rpm`) when `is_minst`: the part every demand fingerprint shares.
    const fn env_fp(self: &Self, h0: u64, rpm: ModuleId, rit: &TyInstance, is_minst: bool) u64 {
        let mut h = h0;
        for k in 0..self.mg.subs.len() {
            let sb = *self.mg.subs.at(k);
            h = (h ^ (sb.pm as u64 << 32 | sb.pnode as u64)).wrapping_mul(1099511628211u64);
            h = (h ^ (sb.am as u64 << 32 | sb.at as u64)).wrapping_mul(1099511628211u64);
            h = (h ^ sb.lim as u64).wrapping_mul(1099511628211u64);
        }
        if is_minst {
            h = (h ^ (rpm as u64 << 32 | rit.module as u64)).wrapping_mul(1099511628211u64);
            h = (h ^ (rit.decl as u64 << 32 | rit.n as u64)).wrapping_mul(1099511628211u64);
            for k in 0..rit.n {
                h = (h ^ rit.args[k as usize] as u64).wrapping_mul(1099511628211u64);
            }
        }
        return h;
    }

    // A generic call's fingerprint: `env_fp` plus the call's bound targs (pool `b.module`).
    const fn call_fp(
        self: &Self,
        h0: u64,
        b: &ir::CoreBody,
        rpm: ModuleId,
        rit: &TyInstance,
        is_minst: bool,
        targs_start: u32,
        targs_len: u32,
        recv_targs: bool,
    ) u64 {
        let mut h = self.env_fp(h0, rpm, rit, is_minst);
        h = (h ^ (b.module as u64 << 32 | targs_len as u64)).wrapping_mul(1099511628211u64);
        for k in 0..targs_len {
            h = (h ^ b.targ_pool[(targs_start + k) as usize] as u64).wrapping_mul(1099511628211u64);
        }
        if recv_targs {
            h = (h ^ 1).wrapping_mul(1099511628211u64);
        }
        return h;
    }

    // The callee's C symbol: the frozen fn symbol plus `__<targ>` per bound generic argument
    // (free-fn specializations and generic methods share that composition). `iface`: a bound
    // call's conformance (`Terminator.iface`), TYPE_NONE otherwise.
    pub(package) fn callee_sym(
        self: &mut Self,
        b: &ir::CoreBody,
        callee: DefId,
        targs_start: u32,
        targs_len: u32,
        recv_ty: TypeId,
        dest_ty: TypeId,
        iface: TypeId,
        impl_ty: TypeId,
        dst: &mut String,
    ) bool {
        let sm = self.pr.start();
        let mut sym = self.sget();
        let r = self.callee_sym_i(b, callee, targs_start, targs_len, recv_ty, dest_ty, iface, impl_ty, &mut sym, dst);
        self.sput(sym);
        self.pr.stop(prb::P_SYM, sm);
        return r;
    }

    // The set a call of `callee` from the body being emitted runs it under: that body's set when it
    // holds a backend entry the build's features do not and `callee` is a function with a vector body
    // that states no features itself (`inl::InlineStore::vec_body`); else empty, the callee's own
    // symbol. The clone is the same body compiled with the caller's features (the planner's entries,
    // the C target attribute): every `Simd` operation gives the same bits in either.
    // Whether two SIMD plans select different lowering forms or backend table entries.
    const fn plan_diff(a: sp::Plan, b: sp::Plan) bool {
        return a.form != b.form || a.entry != b.entry || a.combine != b.combine || a.chunk_lanes != b.chunk_lanes || a.chunks != b.chunks;
    }

    // Whether `op` over `n` lanes of `bt` with result `rbt` plans differently between `fs_lo` and `fs_hi`.
    const fn op_tier_diff(
        self: &Self,
        fs_lo: cf::CpuFeatureSet,
        fs_hi: cf::CpuFeatureSet,
        op: u32,
        bt: BuiltinType,
        rbt: BuiltinType,
        n: u64,
    ) bool {
        let p = self.p();
        let pl_lo = sp::plan(&p.simd_table, fs_lo, op, bt, rbt, n, p.simd_width);
        let pl_hi = sp::plan(&p.simd_table, fs_hi, op, bt, rbt, n, p.simd_width);
        if CEmit::plan_diff(pl_lo, pl_hi) {
            return true;
        }
        return sp::find(&p.simd_table, fs_lo, op, bt, rbt, n, 512) != sp::find(
            &p.simd_table,
            fs_hi,
            op,
            bt,
            rbt,
            n,
            512,
        );
    }

    // Concrete SIMD lane count and element builtin type of local type `t` in module `m`, without generic
    // substitution. Returns false when `t` is not a vector/mask; sets `*generic = true` when a vector
    // has unresolved generic lanes or element type.
    const fn body_vec_ty(
        self: &Self,
        m: ModuleId,
        t: TypeId,
        n: &mut u64,
        bt: &mut BuiltinType,
        is_mask: &mut bool,
        generic: &mut bool,
    ) bool {
        if t == TYPE_NONE {
            return false;
        }
        let p = self.p();
        let a = p.module_ast_const(m);
        let y = *a.type_at(t);
        if !y.is_vec() {
            return false;
        }
        let len = self.mg.arr_len(m, &y);
        if len <= 0 {
            *generic = true;
            return true;
        }
        *n = len as u64;
        if y.kind == TypeKind::TYPE_MASK {
            *is_mask = true;
            *bt = BT_BOOL;
            return true;
        }
        let ey = *a.type_at(y.as_data.arr.elem);
        if ey.kind != TypeKind::TYPE_BUILTIN {
            *generic = true;
            return true;
        }
        *is_mask = false;
        *bt = ey.builtin();
        return true;
    }

    // Bitmask of `simd_levels` indices `k` where `d`'s vector body (or its transitive `vec_body` callees)
    // actually plans a SIMD operation differently from the previous nested tier (or widens vectors past
    // 16 bytes). Generic bodies conservatively return all active tiers (`all_mask`).
    fn body_tier_mask(self: &Self, d: DefId, depth: u32) u32 {
        let p = self.p();
        let n = p.simd_levels.len();
        if n == 0 || p.inl_store == null {
            return 0u32;
        }
        let mut all_mask: u32 = 0;
        for k in 0..n {
            if self.plans_beyond_build(p.simd_levels[k]) {
                all_mask |= 1u32 << k as u32;
            }
        }
        if all_mask == 0 {
            return 0u32;
        }
        let vb = switch unsafe (*(p.inl_store as *const inl::InlineStore)).vec_body_ref(d) {
            Some(x) => x,
            None => {
                return 0u32;
            },
        };
        if depth >= 8 {
            return all_mask;
        }
        let m = vb.module;
        let a = p.module_ast_const(m);
        // Generic SIMD functions (e.g. `Simd<T, N>`) keep all tiers so monomorphized instances never lose one.
        for i in 0..vb.locals_len() {
            let mut ln: u64 = 0;
            let mut lbt = BuiltinType::BT_VOID;
            let mut lmk = false;
            let mut gen = false;
            let _ = self.body_vec_ty(m, vb.local(i as u32).ty, &mut ln, &mut lbt, &mut lmk, &mut gen);
            if gen {
                return all_mask;
            }
        }
        let mut mask: u32 = 0;
        for kb in 0..vb.blocks_len() {
            let bk = vb.block_ref(kb as u32);
            for si in bk.stmt_start..bk.stmt_start + bk.stmt_len {
                let st = vb.stmt(si);
                if st.kind != ir::ST_ASSIGN || st.rvalue == ir::IR_NONE {
                    continue;
                }
                let rv = vb.rvalue(st.rvalue);
                let is_simd = rv.kind == ir::RV_SIMD;
                let is_unary = rv.kind == ir::RV_UNARY && (rv.b == tt::TokenType::Minus as u32 || rv.b == tt::TokenType::Tilde as u32);
                let is_bin_or_cast = rv.kind == ir::RV_BINARY || is_unary || rv.kind == ir::RV_CAST && rv.b == ir::CAST_NUMERIC;
                if !is_simd && !is_bin_or_cast {
                    continue;
                }
                let mut tn: u64 = 0;
                let mut tbt = BuiltinType::BT_VOID;
                let mut tmk = false;
                let mut tgen = false;
                let t_vec = self.body_vec_ty(m, rv.target, &mut tn, &mut tbt, &mut tmk, &mut tgen);
                if tgen {
                    return all_mask;
                }
                if !is_simd && !t_vec {
                    continue;
                }
                let mut on: u64 = 0;
                let mut obt = BuiltinType::BT_VOID;
                let mut omk = false;
                let mut ogen = false;
                if is_simd {
                    for ai in 0..rv.b {
                        let opid = vb.oper_arg((rv.a + ai) as usize);
                        let mut an: u64 = 0;
                        let mut abt = BuiltinType::BT_VOID;
                        let mut amk = false;
                        let mut agen = false;
                        if self.body_vec_ty(m, vb.operand(opid).ty, &mut an, &mut abt, &mut amk, &mut agen) {
                            if agen {
                                return all_mask;
                            }
                            if !amk && (on == 0 || rv.c == ir::SIMD_CHOOSE) {
                                on = an;
                                obt = abt;
                                omk = false;
                            } else if on == 0 {
                                on = an;
                                obt = abt;
                                omk = amk;
                            }
                        }
                    }
                    if on == 0 && t_vec {
                        on = tn;
                        obt = tbt;
                        omk = tmk;
                    }
                } else {
                    let _ = self.body_vec_ty(m, vb.operand(rv.a).ty, &mut on, &mut obt, &mut omk, &mut ogen);
                    if ogen {
                        return all_mask;
                    }
                    if on == 0 {
                        on = tn;
                        obt = tbt;
                        omk = tmk;
                    }
                }
                if on == 0 {
                    return all_mask;
                }
                let rbt = if t_vec {
                    tbt
                } else if rv.target != TYPE_NONE && a.type_at(rv.target).kind == TypeKind::TYPE_BUILTIN {
                    a.type_at(rv.target).builtin()
                } else {
                    BuiltinType::BT_VOID
                };
                let vbytes = if omk {
                    0u64
                } else {
                    on * (sp::bt_lane_bits(obt) as u64 / 8)
                };
                let rbytes = if tmk || !t_vec {
                    0u64
                } else {
                    tn * (sp::bt_lane_bits(tbt) as u64 / 8)
                };
                let wide = vbytes > 16 || rbytes > 16;
                let prim_op: u32 = if is_simd {
                    if rv.c == ir::SIMD_LOAD_RAW {
                        ir::OP_SIMD + ir::SIMD_LOAD as u32
                    } else if rv.c == ir::SIMD_STORE_RAW {
                        ir::OP_SIMD + ir::SIMD_STORE as u32
                    } else {
                        ir::OP_SIMD + rv.c as u32
                    }
                } else if rv.kind == ir::RV_BINARY {
                    tok_op(rv.c as tt::TokenType)
                } else if is_unary {
                    ast::pick(rv.b == tt::TokenType::Minus as u32, ir::OP_NEG, ir::OP_NOT)
                } else {
                    ir::OP_CAST
                };
                if prim_op >= ir::OP_COUNT {
                    return all_mask;
                }
                let mut prev_v: u32 = lcfg::cpu_facts_for(p.arch, self.build_fs).vector;
                for k in 0..n {
                    let fs_hi = cf::close(cf::join(self.build_fs, p.simd_levels[k]));
                    let cur_v = lcfg::cpu_facts_for(p.arch, fs_hi).vector;
                    let fs_lo = if k == 0 || !cf::contains(p.simd_levels[k], p.simd_levels[k - 1]) {
                        self.build_fs
                    } else {
                        cf::close(cf::join(self.build_fs, p.simd_levels[k - 1]))
                    };
                    let lo_v = if k == 0 || !cf::contains(p.simd_levels[k], p.simd_levels[k - 1]) {
                        lcfg::cpu_facts_for(p.arch, self.build_fs).vector
                    } else {
                        prev_v
                    };
                    prev_v = cur_v;
                    if (all_mask & 1u32 << k as u32) == 0 || (mask & 1u32 << k as u32) != 0 {
                        continue;
                    }
                    let mut diff = wide && cur_v > lo_v || self.op_tier_diff(fs_lo, fs_hi, prim_op, obt, rbt, on);
                    if !diff && is_simd {
                        if rv.c >= ir::SIMD_CMP_EQ && rv.c <= ir::SIMD_CMP_GE {
                            let u = lane_mask_bt(obt);
                            diff = self.op_tier_diff(
                                fs_lo,
                                fs_hi,
                                ir::OP_CMP_LANES + (rv.c - ir::SIMD_CMP_EQ) as u32,
                                obt,
                                u,
                                on,
                            ) || self.op_tier_diff(fs_lo, fs_hi, ir::OP_LANES_TO_MASK, u, BuiltinType::BT_BOOL, on) || self.op_tier_diff(
                                fs_lo,
                                fs_hi,
                                ir::OP_ANY_LANES,
                                u,
                                BuiltinType::BT_BOOL,
                                on,
                            ) || self.op_tier_diff(fs_lo, fs_hi, ir::OP_ALL_LANES, u, BuiltinType::BT_BOOL, on);
                        } else if rv.c == ir::SIMD_CHOOSE {
                            let u = lane_mask_bt(obt);
                            diff = self.op_tier_diff(fs_lo, fs_hi, ir::OP_CHOOSE_LANES, obt, obt, on) || self.op_tier_diff(
                                fs_lo,
                                fs_hi,
                                ir::OP_MASK_TO_LANES,
                                u,
                                u,
                                on,
                            );
                        } else if rv.c == ir::SIMD_COMPRESS_STORE {
                            diff = self.op_tier_diff(fs_lo, fs_hi, ir::OP_SIMD + ir::SIMD_COMPRESS as u32, obt, obt, on) || self.op_tier_diff(
                                fs_lo,
                                fs_hi,
                                ir::OP_SIMD + ir::SIMD_STORE_MASKED as u32,
                                obt,
                                BuiltinType::BT_VOID,
                                on,
                            );
                        } else if rv.c == ir::SIMD_SWIZZLE {
                            diff = self.op_tier_diff(
                                fs_lo,
                                fs_hi,
                                ir::OP_SIMD + ir::SIMD_SWIZZLE_ZERO as u32,
                                BuiltinType::BT_U8,
                                BuiltinType::BT_U8,
                                vbytes,
                            );
                        }
                    } else if !diff && rv.kind == ir::RV_BINARY && (prim_op == ir::OP_SHL || prim_op == ir::OP_SHR) {
                        let sop = ast::pick(prim_op == ir::OP_SHL, ir::OP_SHL_SCALAR, ir::OP_SHR_SCALAR);
                        diff = self.op_tier_diff(fs_lo, fs_hi, sop, obt, rbt, on);
                    }
                    if diff {
                        mask |= 1u32 << k as u32;
                    }
                }
                if mask == all_mask {
                    return mask;
                }
            }
            let term = &bk.term;
            if term.kind == ir::TM_CALL && term.callee.node != NODE_NONE && unsafe (*(p.inl_store as *const inl::InlineStore)).vec_body(
                term.callee,
            ) != null {
                if term.targs_len != 0 {
                    return all_mask;
                }
                mask |= self.body_tier_mask(term.callee, depth + 1);
                if mask == all_mask {
                    return mask;
                }
            }
        }
        return mask;
    }

    // Whether set `fs` holds a backend entry the build's features do not.
    const fn plans_beyond_build(self: &Self, fs: cf::CpuFeatureSet) bool {
        let p = self.p();
        for i in 0..p.simd_table.len() {
            let efs = p.simd_table.at(i).fs;
            if cf::contains(fs, efs) && !cf::contains(self.build_fs, efs) {
                return true;
            }
        }
        return false;
    }

    fn clone_set(self: &Self, callee: DefId) cf::CpuFeatureSet {
        let none = cf::CpuFeatureSet { w: [0, 0] };
        let p = self.p();
        if callee.node == NODE_NONE || p.inl_store == null || cf::contains(self.build_fs, self.fs) {
            return none;
        }
        if !cf::is_empty(p.fn_features(callee.module, callee.node)) || unsafe (*(p.inl_store as *const inl::InlineStore)).vec_body(
            callee,
        ) == null {
            return none;
        }
        let n = p.simd_levels.len();
        let mut is_level = false;
        for k in 0..n {
            let lfs = cf::close(cf::join(self.build_fs, p.simd_levels[k]));
            if cf::contains(self.fs, lfs) && cf::contains(lfs, self.fs) {
                is_level = true;
                break;
            }
        }
        if is_level {
            let cmask = self.body_tier_mask(callee, 0);
            let mut k = n;
            while k > 0 {
                k -= 1;
                if (cmask & 1u32 << k as u32) != 0 && cf::contains(self.fs, p.simd_levels[k]) {
                    return p.simd_levels[k];
                }
            }
            return none;
        }
        return ast::pick(self.plans_beyond_build(self.fs), self.fs, none);
    }

    // The run-time choice of body `b` (symbol `name`, `__r` when `split`): a function with vector code
    // and no features of its own, emitted with the build's, opens with one forwarding call per level
    // of `simd_levels` the CPU has, the highest first, to its copy compiled with that level's
    // features (`<name>__fs<hex>`, demanded here). `__sc_simd_lvl()` (the forward header) reads the
    // detector once. A copy calls copies (`clone_set`): the check runs where code without the
    // features enters vector code. Without `text`, the copies' demands, and their symbols into `disp`.
    fn dispatch_prologue(
        self: &mut Self,
        b: &ir::CoreBody,
        name: str,
        split: bool,
        ret_void: bool,
        args: str,
        text: bool,
    ) {
        let p = self.p();
        let n = p.simd_levels.len();
        if n == 0 || self.mg.macro_on || !cf::contains(cf::close(p.features), self.fs) || p.inl_store == null {
            return;
        }
        let d = b.owner;
        let fnn = p.module_ast_const(d.module).at_const(d.node);
        if fnn.kind != NodeKind::NODE_FUNCTION || p.module_ast_const(d.module).ext(d.node).function.is_extern() || p.module_ast_const(
            d.module,
        ).ext(d.node).function.is_variadic() {
            return;
        }
        if !cf::is_empty(p.fn_features(d.module, d.node)) || unsafe (*(p.inl_store as *const inl::InlineStore)).vec_body(
            d,
        ) == null && !inl::has_native_lanes(b) {
            return;
        }
        let tmask = self.body_tier_mask(d, 0);
        if tmask == 0 {
            return;
        }
        let mut emitted_sl = false;
        let mut k = n;
        while k > 0 {
            k -= 1;
            let fs = p.simd_levels[k];
            // A level that plans no vector operation differently for this body copies no vector code.
            if (tmask & 1u32 << k as u32) == 0 || !self.plans_beyond_build(fs) {
                continue;
            }
            let mut sfx = String::new();
            clone_sfx_of(fs, cf::close(p.features), &mut sfx);
            let mut sym = String::from_str(name);
            sym.push_string(&sfx);
            if self.collect_demand {
                let dk = def_fp(d) ^ fnv(&sym);
                let fresh = !self.demand_seen.contains(&dk);
                if fresh || self.mg.rec_on {
                    if fresh {
                        self.demand_seen.insert(dk);
                    }
                    let mut csfx = self.mg.clos_sfx.clone();
                    csfx.push_string(&sfx);
                    let d9 = Demand {
                        def: d,
                        sym: sym.clone(),
                        dk: dk,
                        subs: mbe::subs_copy(&self.mg.subs),
                        sfx: csfx,
                        fs: fs,
                    };
                    self.rec_demand(&d9, dk, 1);
                    if fresh {
                        self.demand.push(d9);
                    }
                }
            }
            let mut nested = true;
            for m in k + 1..n {
                if !cf::contains(p.simd_levels[m], fs) {
                    nested = false;
                }
            }
            if !text {
                self.disp.push(sym);
                self.disp_k.push(k as u32 + 1 | ast::pick(nested, 0u32, 0x100u32));
                continue;
            }
            if !emitted_sl {
                self.out.push_str("  unsigned __sl = __sc_simd_lvl();\n");
                emitted_sl = true;
            }
            if split {
                sym.push_str("__r");
            }
            self.out.format_into("  if (__sl {} {}) ", ast::pick(nested, ">=", "=="), k + 1);
            if self.noret {
                self.out.format_into("{{ {}({}); __builtin_unreachable(); }}\n", sym.as_str(), args);
            } else if ret_void {
                self.out.format_into("{{ {}({}); return; }}\n", sym.as_str(), args);
            } else {
                self.out.format_into("return {}({});\n", sym.as_str(), args);
            }
        }
    }

    // A feature clone's symbol and closure suffix: `__fs` and the hex words of the features beyond the
    // build's.
    fn clone_sfx(self: &Self, dst: &mut String) {
        clone_sfx_of(self.fs, cf::close(self.p().features), dst);
    }

    // callee_sym for call terminator `t`: the receiver type is the first argument's, the destination
    // type the single destination's (when `with_dest`).
    pub(package) fn term_callee_sym(
        self: &mut Self,
        b: &ir::CoreBody,
        t: &ir::Terminator,
        with_dest: bool,
        dst: &mut String,
    ) bool {
        let mut recv_ty = TYPE_NONE;
        if t.args_len > 0 {
            recv_ty = b.operand(b.oper_arg(t.args_start as usize)).ty;
        }
        let mut dest_ty = TYPE_NONE;
        if with_dest && t.dests_len == 1 {
            dest_ty = b.place(b.dest_arg(t.dests_start as usize)).ty;
        }
        return self.callee_sym(b, t.callee, t.targs_start, t.targs_len, recv_ty, dest_ty, t.iface, t.recv, dst);
    }

    // Whether `d` is an `extern "C"` function: C declares its pointers to arrays of aggregates as
    // pointers to the arrays, where the emitted C holds wrapper pointers (`Mangler::ptr_wraps`).
    const fn extern_fn(self: &Self, d: DefId) bool {
        if d.node == NODE_NONE {
            return false;
        }
        let fnn = self.p().module_ast_const(d.module).at_const(d.node);
        return fnn.kind == NodeKind::NODE_FUNCTION && self.p().module_ast_const(d.module).ext(d.node).function.is_extern();
    }

    // Whether `(b.module, t)` is a pointer or reference to an array its C spelling wraps.
    fn wrap_ptr(self: &mut Self, b: &ir::CoreBody, t: TypeId) bool {
        let mut rm = b.module;
        let mut rt = t;
        self.rty(b, t, &mut rm, &mut rt);
        return self.wrap_ptr_in(rm, rt);
    }

    // Whether extern function `d` takes a fixed array by value. C passes the array's address and the C
    // callee may write through it, so every call and every use as a value goes through a wrapper
    // (`blk_wrapper`) that hands C a copy: a `const` array (a field read through `&T`) then passes and
    // the caller's array stays as it was.
    fn extern_arr_callee(self: &Self, d: DefId) bool {
        if !self.extern_fn(d) {
            return false;
        }
        let fa = self.p().module_ast_const(d.module);
        for i in 0..fa.ext(d.node).function.params.len {
            let pty = self.param_decl_ty(d, i);
            if pty != TYPE_NONE && fa.type_at(pty).kind == TypeKind::TYPE_ARRAY {
                return true;
            }
        }
        return false;
    }

    // Whether parameter `i` of function `d` is declared a pointer to `void`.
    fn void_ptr_param(self: &Self, d: DefId, i: u32) bool {
        let pty = self.param_decl_ty(d, i);
        if pty == TYPE_NONE {
            return false;
        }
        let fa = self.p().module_ast_const(d.module);
        let y = *fa.type_at(pty);
        if y.kind != TypeKind::TYPE_POINTER {
            return false;
        }
        let e = *fa.type_at(y.as_data.elem);
        return e.kind == TypeKind::TYPE_BUILTIN && e.builtin() == BuiltinType::BT_VOID;
    }

    // Whether `(b.module, t)` is a pointer or reference to something other than `void`.
    fn typed_ptr(self: &Self, b: &ir::CoreBody, t: TypeId) bool {
        if t == TYPE_NONE {
            return false;
        }
        let mut rm = b.module;
        let mut rt = t;
        self.rty(b, t, &mut rm, &mut rt);
        let y = *self.p().module_ast_const(rm).type_at(rt);
        if y.kind != TypeKind::TYPE_POINTER && y.kind != TypeKind::TYPE_REFERENCE {
            return false;
        }
        let mut em = rm;
        let mut et = y.as_data.elem;
        if !self.mg.resolve(rm, y.as_data.elem, &mut em, &mut et) {
            em = rm;
            et = y.as_data.elem;
        }
        let e = *self.p().module_ast_const(em).type_at(et);
        return !(e.kind == TypeKind::TYPE_BUILTIN && e.builtin() == BuiltinType::BT_VOID);
    }

    // `wrap_ptr` of resolved `(m, t)`.
    fn wrap_ptr_in(self: &mut Self, m: ModuleId, t: TypeId) bool {
        if t == TYPE_NONE {
            return false;
        }
        let y = *self.p().module_ast_const(m).type_at(t);
        return (y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE) && self.mg.ptr_wraps(
            m,
            y.as_data.elem,
        );
    }

    // Intern `sym` under `mk` for the current mark_ctx (see sym_memo_ctx_check), its demand pending
    // when `pend`.
    fn sym_memo_put(self: &mut Self, mk: u64, sym: &String, pend: bool) {
        self.sym_memo.insert(mk, self.sym_off.len() as u64 | pend as u64 << 63);
        self.sym_off.push(self.sym_pool.len() as u32);
        self.sym_len.push(sym.len() as u32);
        self.sym_hash.push(fnv(sym.as_str()));
        self.sym_pool.push_string(sym);
    }

    // The memoized spelling under `mk`, appended to `dst`: 0 when none is interned, 1 when it is,
    // 2 when its demand is pending.
    fn sym_memo_get(self: &Self, mk: u64, dst: &mut String) u8 {
        return switch self.sym_memo.get(&mk) {
            Some(s) => {
                let slot = (*s & 0x7FFFFFFFFFFFFFFFu64) as usize;
                let off = self.sym_off[slot] as usize;
                let ln = self.sym_len[slot] as usize;
                dst.push_str(self.sym_pool.as_str().slice(off, off + ln));
                1u8 + (*s >> 63) as u8
            },
            None => 0u8,
        };
    }

    // Whether interface member `f`'s first parameter has type `Self`, behind references or pointers.
    // Whether function `f`'s first parameter is `self` (a method, not an associated function).
    const fn self_first(self: &Self, f: DefId) bool {
        let ca0 = self.p().module_ast_const(f.module);
        let ps0 = ca0.ext(f.node).function.params;
        if ps0.len == 0 {
            return false;
        }
        let p0 = ca0.list(ps0)[0];
        let nm0 = ca0.at_const(ca0.at_const(p0).as_data.parameter.name).as_data.name.text;
        let src0 = self.p().modules.at(f.module as usize).source.as_str();
        return src0.slice(nm0.start as usize, nm0.end as usize) == "self";
    }

    fn callee_sym_i(
        self: &mut Self,
        b: &ir::CoreBody,
        callee: DefId,
        targs_start: u32,
        targs_len: u32,
        recv_ty: TypeId,
        dest_ty: TypeId,
        iface: TypeId,
        impl_ty: TypeId,
        sym: &mut String,
        dst: &mut String,
    ) bool {
        let mut ok = true;
        // freshness: `last_method_def` must reflect THIS call's resolution (arg emission reads it).
        self.mg.last_method_def = DefId { module: 0, node: NODE_NONE };
        // `@blocking`: the call goes to the generated wrapper, which hands the work to the
        // blocking pool and parks this coroutine rather than holding a worker thread. An extern with
        // an array parameter goes to its wrapper as well, which copies the array (`extern_arr_callee`).
        if callee.node != NODE_NONE && (self.blocking_callee(callee) || self.extern_arr_callee(callee)) {
            if !self.blk_wrapper(callee) {
                return self.fail("blocking-wrap");
            }
            self.blk_name(callee, dst);
            return true;
        }
        // An interface member with a DEFAULT body emits once per conforming type:
        // `<ifacepfx><Target>__<method>` for concrete receivers, `<InstName>__<method>` for instances.
        if self.mg.in_interface(callee.module, callee.node) != NODE_NONE {
            let mut rm6 = b.module;
            let mut rt6 = recv_ty;
            let mut got = false;
            // An associated function called through a type parameter names its implementor by the
            // parameter (`Terminator.recv`).
            if impl_ty != TYPE_NONE {
                self.rty(b, impl_ty, &mut rm6, &mut rt6);
                let k6 = self.p().module_ast_const(rm6).type_at(rt6).kind;
                got = k6 == TypeKind::TYPE_STRUCT || k6 == TypeKind::TYPE_ENUM || k6 == TypeKind::TYPE_INSTANCE || k6 == TypeKind::TYPE_BUILTIN || k6 == TypeKind::TYPE_SIMD || k6 == TypeKind::TYPE_MASK;
            }
            // The first argument names the implementor only when its parameter is `Self` (behind
            // references or pointers): an associated function's other first argument
            // (`T::from(x)`) is an unrelated value, and its `Self` result names the implementor.
            if !got && recv_ty != TYPE_NONE && self.p().self_typed_param0(callee) {
                self.rty(b, recv_ty, &mut rm6, &mut rt6);
                self.peel_refs(&mut rm6, &mut rt6);
                let k6 = self.p().module_ast_const(rm6).type_at(rt6).kind;
                got = k6 == TypeKind::TYPE_STRUCT || k6 == TypeKind::TYPE_ENUM || k6 == TypeKind::TYPE_INSTANCE || k6 == TypeKind::TYPE_BUILTIN || k6 == TypeKind::TYPE_SIMD || k6 == TypeKind::TYPE_MASK;
            }
            if !got && dest_ty != TYPE_NONE {
                self.rty(b, dest_ty, &mut rm6, &mut rt6);
                let k6 = self.p().module_ast_const(rm6).type_at(rt6).kind;
                got = k6 == TypeKind::TYPE_STRUCT || k6 == TypeKind::TYPE_ENUM || k6 == TypeKind::TYPE_INSTANCE || k6 == TypeKind::TYPE_BUILTIN || k6 == TypeKind::TYPE_SIMD || k6 == TypeKind::TYPE_MASK;
            }
            if !got {
                return self.fail("iface-default-recv");
            }
            // A generic interface method's own arguments (the trailing ones of the call's) bind the
            // method the call dispatches to by position.
            let own = self.p().module_ast_const(callee.module).ext(callee.node).function.generics.len;
            let tn = pick(own < targs_len, own, targs_len);
            let tat: []TypeId = if tn != 0 {
                let s0 = (targs_start + targs_len - tn) as usize;
                b.targ_pool.as_slice()[s0..s0 + tn as usize]
            } else {
                []
            };
            let tg = IfTargs { m: b.module, at: tat };
            if iface == TYPE_NONE {
                return self.iface_target_sym(
                    rm6,
                    rt6,
                    callee,
                    DefId { module: 0, node: NODE_NONE },
                    "",
                    tg,
                    rm6,
                    null,
                    dst,
                );
            }
            // A bound call on a generic interface: the conformance with the bound's arguments,
            // resolved under this instance (`conf_for_args`), and its default bodies' suffix.
            let dy = *self.p().module_ast_const(b.module).type_at(iface);
            let iit = *self.p().module_ast_const(b.module).instance(dy.as_data.inst);
            let conf = self.conf_for_args(rm6, rt6, b.module, &iit);
            let mut csfx = self.sget();
            let mut ok6 = conf.node == NODE_NONE || self.mg.dyn_stem(b.module, &dy, &mut csfx);
            if !ok6 {
                ok6 = self.fail("dyn-stem");
            } else {
                ok6 = self.iface_target_sym(rm6, rt6, callee, conf, &csfx, tg, b.module, &iit, dst);
            }
            self.sput(csfx);
            return ok6;
        }
        // A call inside a monomorphized generic function targeting a generative struct's template
        // extend method redirects to the concrete synthesized method for the grounded receiver.
        if self.p().has_gen_syntax {
            let cext = self.p().module_ast_const(callee.module).container_of(callee.node);
            if cext != NODE_NONE && self.p().is_gen_tmpl_ext(callee.module, cext) {
                let mut gty = TYPE_NONE;
                if self.self_first(callee) && recv_ty != TYPE_NONE {
                    let mut r0 = recv_ty;
                    let ba = self.p().module_ast_const(b.module);
                    for _ in 0..4 {
                        let ry = *ba.type_at(r0);
                        if ry.kind == TypeKind::TYPE_REFERENCE || ry.kind == TypeKind::TYPE_POINTER {
                            r0 = ry.as_data.elem;
                        } else {
                            break;
                        }
                    }
                    let mut gr = TYPE_NONE;
                    if self.mg.ground(b.module, r0, b.module, &mut gr) {
                        gty = gr;
                    }
                }
                if gty == TYPE_NONE && impl_ty != TYPE_NONE {
                    let mut gr = TYPE_NONE;
                    if self.mg.ground(b.module, impl_ty, b.module, &mut gr) {
                        gty = gr;
                    }
                }
                if gty == TYPE_NONE && dest_ty != TYPE_NONE {
                    let mut gr = TYPE_NONE;
                    if self.mg.ground(b.module, dest_ty, b.module, &mut gr) {
                        gty = gr;
                    }
                }
                if gty == TYPE_NONE && targs_len != 0 {
                    let td = self.mg.ext_target(callee.module, cext);
                    if td.node != NODE_NONE {
                        let tda = self.p().module_ast_const(td.module);
                        let ng = tda.ext(td.node).aggregate.generics.len;
                        if ng != 0 && targs_len >= ng && ng <= 8 {
                            let mut ga: [TypeId; 8] = [[0] = TYPE_NONE];
                            let mut ok_g = true;
                            for k9 in 0..ng {
                                if !self.mg.ground(
                                    b.module,
                                    b.targ_pool[(targs_start + k9) as usize],
                                    b.module,
                                    &mut ga[k9 as usize],
                                ) {
                                    ok_g = false;
                                    break;
                                }
                            }
                            if ok_g {
                                let da = self.p().module_ast_ptr(b.module);
                                let raw_t = unsafe (*da).intern_instance(td.module, td.node, ga[0..ng as usize]);
                                let gm = self.p().gen_ty_of(raw_t);
                                gty = pick(gm != TYPE_NONE, gm, raw_t);
                            }
                        }
                    }
                }
                if gty != TYPE_NONE {
                    let sfn = self.p().gen_fn_of(callee.module, callee.node, gty);
                    if sfn.node != NODE_NONE {
                        let eg = self.p().module_ast_const(callee.module).ext(cext).extend_def.generics.len;
                        let drop_n = pick(eg < targs_len, eg, targs_len);
                        return self.callee_sym_i(
                            b,
                            sfn,
                            targs_start + drop_n,
                            targs_len - drop_n,
                            recv_ty,
                            dest_ty,
                            iface,
                            impl_ty,
                            sym,
                            dst,
                        );
                    }
                }
            }
        }
        // A keyed extend's method (`ext_keyed`): the call's arguments are the extend's, then the
        // method's own, and spell the instance as a generic function's do.
        let keyed = self.mg.in_keyed_extend(callee.module, callee.node);
        let is_minst = self.mg.in_generic_extend(callee.module, callee.node) && !keyed;
        let mut rit = TyInstance { decl: NODE_NONE };
        let mut rpm = b.module; // the pool the receiver instance (and its args) live in
        let mut recv_targs = false; // the call's bound args NAME the receiver (turbofish assoc fn)
        let mut dest_inst = false; // the destination type names the receiver instance
        if is_minst {
            // A generic extend's method emits per receiver instance: `<InstName>__<method>`.
            let tgt = self.mg.method_target(callee.module, callee.node);
            // arg0 spells the receiver only for methods: a static assoc fn's first argument is an
            // unrelated value (`convert(&narrow)` targets the WIDE instance, named by the dest).
            if self.self_first(callee) {
                rit = self.recv_inst(b, recv_ty, tgt, &mut rpm);
            }
            if rit.decl == NODE_NONE && impl_ty != TYPE_NONE {
                // `Type::<Args>::f::<U>()`: the qualifying instance (`Terminator.recv`) names the
                // receiver, and the call's bound args are the function's own.
                rit = self.recv_inst(b, impl_ty, tgt, &mut rpm);
                // A qualifier without the arguments the extend's target fixes (`V::new` of `extend<T>
                // V<T, 3>`) names no instance of its own: the destination's type does.
                let ta = self.p().module_ast_const(tgt.module);
                let tk = ta.at_const(tgt.node).kind;
                if rit.decl != NODE_NONE && (tk == NodeKind::NODE_STRUCT || tk == NodeKind::NODE_ENUM) && rit.n as u32 < ta.ext(
                    tgt.node,
                ).aggregate.generics.len {
                    let mut dpm = rpm;
                    let d = self.recv_inst(b, dest_ty, tgt, &mut dpm);
                    if d.decl != NODE_NONE {
                        rit = d;
                        rpm = dpm;
                        dest_inst = true;
                    }
                }
            }
            if rit.decl == NODE_NONE {
                rit = self.recv_inst(b, dest_ty, tgt, &mut rpm);
                dest_inst = rit.decl != NODE_NONE;
            }
            if rit.decl == NODE_NONE && targs_len != 0 && tgt.node != NODE_NONE {
                // `Type::<Args>::assoc()`: no receiver value or typed dest; the checker's bound
                // args ARE the target's generic arguments (inst_name resolves each through the env).
                let tda = self.p().module_ast_const(tgt.module);
                let tk9 = tda.at_const(tgt.node).kind;
                if (tk9 == NodeKind::NODE_STRUCT || tk9 == NodeKind::NODE_ENUM) && tda.ext(tgt.node).aggregate.generics.len == targs_len && targs_len <= 8 {
                    rit.module = tgt.module;
                    rit.decl = tgt.node;
                    rit.n = targs_len as u8;
                    for k9 in 0..targs_len {
                        rit.args[k9 as usize] = b.targ_pool[(targs_start + k9) as usize];
                    }
                    rpm = b.module;
                    recv_targs = true;
                }
            }
            if rit.decl == NODE_NONE && tgt.node != NODE_NONE {
                // Inside a generic-extend instance, `Type::<OwnParams>::assoc()` names the
                // CURRENT receiver: every target generic is bound in the active env (the demand
                // snapshot keys struct params by (target module, param node)).
                let tda = self.p().module_ast_const(tgt.module);
                let tk9 = tda.at_const(tgt.node).kind;
                if tk9 == NodeKind::NODE_STRUCT || tk9 == NodeKind::NODE_ENUM {
                    let gs9 = tda.ext(tgt.node).aggregate.generics;
                    if gs9.len != 0 && gs9.len <= 8 {
                        let mut all9 = true;
                        let mut pool9: ModuleId = 0;
                        let mut nb9: u32 = 0;
                        for g9 in 0..gs9.len {
                            let pn9 = tda.list(gs9)[g9 as usize];
                            let mut hit9 = false;
                            let mut i9 = self.mg.subs.len();
                            while i9 > 0 {
                                i9 -= 1;
                                let sb9 = *self.mg.subs.at(i9);
                                if sb9.pm == tgt.module && sb9.pnode == pn9 {
                                    if nb9 == 0 {
                                        pool9 = sb9.am;
                                    }
                                    if sb9.am == pool9 {
                                        rit.args[nb9 as usize] = sb9.at;
                                        nb9 += 1;
                                        hit9 = true;
                                    }
                                    break;
                                }
                            }
                            if !hit9 {
                                all9 = false;
                                break;
                            }
                        }
                        if all9 && nb9 == gs9.len {
                            rit.module = tgt.module;
                            rit.decl = tgt.node;
                            rit.n = nb9 as u8;
                            rpm = pool9;
                            recv_targs = targs_len == 0 || recv_targs;
                        }
                    }
                }
            }
            if rit.decl == NODE_NONE {
                return self.fail("method-inst");
            }
        } else if targs_len == 0 && !cf::is_empty(self.clone_set(callee)) {
            // A feature clone of a concrete function: its symbol and a demand for its body.
            let tgt0 = self.mg.method_target(callee.module, callee.node);
            if !self.mg.fn_sym(callee.module, callee.node, tgt0, sym) {
                return self.fail("callee-sym");
            }
            let mut sfx = String::new();
            self.clone_sfx(&mut sfx);
            sym.push_string(&sfx);
            if self.collect_demand {
                let dk = def_fp(callee) ^ fnv(sym.as_str());
                let fresh = !self.demand_seen.contains(&dk);
                if fresh || self.mg.rec_on {
                    if fresh {
                        self.demand_seen.insert(dk);
                    }
                    let d9 = Demand {
                        def: callee,
                        sym: sym.clone(),
                        dk: dk,
                        subs: Vector::<mbe::MSub>::new(),
                        sfx: sfx,
                        fs: self.fs,
                    };
                    self.rec_demand(&d9, dk, 1);
                    if fresh {
                        self.demand.push(d9);
                    }
                }
            }
            dst.push_string(sym);
            return true;
        } else if targs_len == 0 {
            // Plain concrete call: no targ suffix, no demand record; the symbol depends
            // only on the declaration (and mark_ctx, for the cross-TU edge), so memoize.
            self.sym_memo_ctx_check();
            let mk = self.sym_mk(skey_mix(0, callee.module as u64 << 32 | callee.node as u64));
            if self.sym_memo_get(mk, dst) != 0 {
                return true;
            }
            let tgt0 = self.mg.method_target(callee.module, callee.node);
            if !self.mg.fn_sym(callee.module, callee.node, tgt0, sym) {
                return self.fail("callee-sym");
            }
            self.sym_memo_put(mk, sym, false);
            dst.push_string(sym);
            return true;
        }
        if self.snap_out != null {
            // The bindings the callee's instance reads (`callee_binds`).
            self.snap_took = !dest_inst;
            let dst_snap = self.snap_out;
            self.callee_snap_into(
                b,
                callee,
                rpm,
                &rit,
                is_minst,
                keyed,
                recv_targs,
                targs_start,
                targs_len,
                unsafe &mut *dst_snap,
            );
        }
        // A generic call's symbol is a pure function of the callee, the receiver instance, the
        // bound targs and the active env: the same fingerprint the demand dedup keys on, minus
        // the spelling itself, interns it (a first spelling records its demand and cross-TU
        // edges; the journal mode replays every attempt, so it spells each time). A spelling
        // without demand collection (the setup_locals probe) interns it pending: the first
        // collecting call reuses the text and records the demand.
        let mut mk1: u64 = 0;
        let memo9 = !self.mg.rec_on;
        let mut pend = false;
        // A feature clone of the instance (`clone_set`): its own symbol, set and closure suffix.
        let cfs = self.clone_set(callee);
        let mut csfx9 = String::new();
        if !cf::is_empty(cfs) {
            self.clone_sfx(&mut csfx9);
        }
        if memo9 {
            let dk0 = self.call_fp(
                def_fp(callee) ^ fnv(&csfx9),
                b,
                rpm,
                &rit,
                is_minst,
                targs_start,
                targs_len,
                recv_targs,
            );
            self.sym_memo_ctx_check();
            mk1 = self.sym_mk(skey_mix(1, dk0));
            let g = self.sym_memo_get(mk1, sym);
            pend = g == 2;
            if g == 1 || pend && !self.collect_demand {
                dst.push_string(sym);
                return true;
            }
        }
        if !pend {
            if is_minst {
                if !self.mg.inst_name(rpm, &rit, sym) {
                    ok = self.fail("callee-inst");
                }
                // The instance body's prototype lives in the method's declaring module.
                self.mg.mark_used(callee.module);
                if ok && !self.mg.inst_method(callee, sym) {
                    ok = self.fail("callee-inst");
                }
            } else if keyed {
                if !self.mg.keyed_sym(callee.module, callee.node, sym) {
                    ok = self.fail("callee-sym");
                }
            } else {
                let tgt = self.mg.method_target(callee.module, callee.node);
                if !self.mg.fn_sym(callee.module, callee.node, tgt, sym) {
                    ok = self.fail("callee-sym");
                }
            }
            if !recv_targs {
                for k in 0..targs_len {
                    if !ok {
                        break;
                    }
                    sym.push_str("__");
                    if !self.mg.type_m(b.module, b.targ_pool[(targs_start + k) as usize], sym) {
                        ok = self.fail("callee-targ");
                    }
                }
            }
            sym.push_string(&csfx9);
            if ok && memo9 {
                self.sym_memo_put(mk1, sym, !self.collect_demand);
            }
        } else {
            // The probe's spelling: its slot no longer pends.
            let e = *self.sym_memo.get(&mk1).unwrap();
            self.sym_memo.insert(mk1, e & 0x7FFFFFFFFFFFFFFFu64);
        }
        if ok && self.collect_demand && (is_minst || targs_len != 0) {
            let ca = self.p().module_ast_const(callee.module);
            let fd = ca.at_const(callee.node);
            if fd.kind == NodeKind::NODE_FUNCTION && !ca.ext(callee.node).function.is_extern() && ca.ext(callee.node).function.body != NODE_NONE {
                // fingerprint of what the snapshot + suffix WOULD hold (env, receiver, targs):
                // duplicates skip the clone/snapshot entirely.
                let dk9 = self.call_fp(fnv(sym.as_str()), b, rpm, &rit, is_minst, targs_start, targs_len, recv_targs);
                let fresh9 = !self.demand_seen.contains(&dk9);
                if !fresh9 && !self.mg.rec_on {
                    if ok {
                        dst.push_string(sym);
                    }
                    return ok;
                }
                if fresh9 {
                    self.demand_seen.insert(dk9);
                }
                let snap = self.callee_snap(b, callee, rpm, &rit, is_minst, keyed, recv_targs, targs_start, targs_len);
                let mut sfx = String::new();
                let mut sok = true;
                if is_minst {
                    sok = self.mg.args_m(rpm, &rit, rit.n, &mut sfx);
                } else {
                    for k2 in 0..targs_len {
                        sfx.push_str("__");
                        if !self.mg.type_m(b.module, b.targ_pool[(targs_start + k2) as usize], &mut sfx) {
                            sok = false;
                            break;
                        }
                    }
                }
                if sok {
                    sfx.push_string(&csfx9);
                    let d9 = Demand { def: callee, sym: sym.clone(), dk: dk9, subs: snap, sfx: sfx, fs: cfs };
                    self.rec_demand(&d9, dk9, 1);
                    if fresh9 {
                        self.demand.push(d9);
                    }
                }
            }
        }
        if ok {
            dst.push_string(sym);
        }
        return ok;
    }

    // The bindings of a generic call's callee instance: the active env, then the receiver instance's
    // arguments for a generic extend's method, a keyed extend's arguments, and the callee's own.
    fn callee_snap_into(
        self: &mut Self,
        b: &ir::CoreBody,
        callee: DefId,
        rpm: ModuleId,
        rit: &TyInstance,
        is_minst: bool,
        keyed: bool,
        recv_targs: bool,
        targs_start: u32,
        targs_len: u32,
        snap: &mut Vector<mbe::MSub>,
    ) {
        let ca = self.p().module_ast_const(callee.module);
        snap.clear();
        snap.reserve(self.mg.subs.len() + 8);
        for i in 0..self.mg.subs.len() {
            snap.push(*self.mg.subs.at(i));
        }
        let g0 = snap.len() as u32;
        if is_minst {
            let ext = self.mg.extend_of(callee.module, callee.node);
            self.bind_recv(snap, callee.module, ext, rpm, rit);
        }
        let mut gskip: u32 = 0;
        if keyed {
            let xg = ca.ext(self.mg.extend_of(callee.module, callee.node)).extend_def.generics;
            while gskip < xg.len && gskip < targs_len {
                self.push_bind(
                    snap,
                    callee.module,
                    ca.list(xg)[gskip as usize],
                    b.module,
                    b.targ_pool[(targs_start + gskip) as usize],
                    g0,
                );
                gskip += 1;
            }
        }
        let gens = ca.ext(callee.node).function.generics;
        let mut gi2: u32 = 0;
        while !recv_targs && gi2 < gens.len && gskip + gi2 < targs_len {
            self.push_bind(
                snap,
                callee.module,
                ca.list(gens)[gi2 as usize],
                b.module,
                b.targ_pool[(targs_start + gskip + gi2) as usize],
                g0,
            );
            gi2 += 1;
        }
    }

    fn callee_snap(
        self: &mut Self,
        b: &ir::CoreBody,
        callee: DefId,
        rpm: ModuleId,
        rit: &TyInstance,
        is_minst: bool,
        keyed: bool,
        recv_targs: bool,
        targs_start: u32,
        targs_len: u32,
    ) Vector<mbe::MSub> {
        let mut snap = Vector::<mbe::MSub>::new();
        self.callee_snap_into(b, callee, rpm, rit, is_minst, keyed, recv_targs, targs_start, targs_len, &mut snap);
        return snap;
    }

    /// The bindings call `t` of body `b` binds its callee's generic parameters with (none for a
    /// concrete callee) into `out`, after the active env's: what its parameter and result types read.
    pub(package) fn callee_binds(self: &mut Self, b: &ir::CoreBody, t: &ir::Terminator, out: &mut Vector<mbe::MSub>) {
        out.clear();
        let mut s = self.sget();
        self.snap_out = out;
        let _ = self.term_callee_sym(b, t, false, &mut s);
        self.snap_out = null;
        self.sput(s);
    }

    /// `term_callee_sym` of call `t` of body `b` with its destination type, putting the callee's bindings
    /// into `out` as `callee_binds` does (`out` cleared first). Whether they are `callee_binds`' (into
    /// `took`): not when the destination type named the receiver instance, or when no binding was made.
    pub(package) fn term_callee_sym_binds(
        self: &mut Self,
        b: &ir::CoreBody,
        t: &ir::Terminator,
        dst: &mut String,
        out: &mut Vector<mbe::MSub>,
        took: &mut bool,
    ) bool {
        out.clear();
        self.snap_out = out;
        self.snap_took = false;
        let ok = self.term_callee_sym(b, t, true, dst);
        self.snap_out = null;
        *took = self.snap_took;
        return ok;
    }

    // `*(T const volatile *)(p)`: the object of type `t` pointer operand `p` addresses, as a volatile
    // lvalue (`ro`: read only). C performs each access of it exactly once and in order.
    fn volatile_lvalue(self: &mut Self, b: &ir::CoreBody, p: ir::OperandId, t: TypeId, ro: bool, dst: &mut String) bool {
        dst.push_str("(*(");
        let ok = self.ty_c(b.module, t, mbe::if_s(ro, "const volatile *", "volatile *"), dst);
        dst.push_str(")(");
        let okp = self.emit_operand(b, p, dst);
        dst.push_str("))");
        return ok && okp;
    }

    // IN_VOLATILE_STORE(p, v): `*(T volatile *)(p) = v;`. A zero-sized value has no bytes to write.
    fn emit_volatile_store(self: &mut Self, o: &mut String, b: &ir::CoreBody, rv: &ir::Rvalue) bool {
        let v = b.oper_arg((rv.a + 1) as usize);
        let vt = self.operand_ty(b, v);
        if self.erased(b, vt) {
            return true;
        }
        o.push_str("  ");
        let mut ok = self.volatile_lvalue(b, b.oper_arg(rv.a as usize), vt, false, o);
        o.push_str(" = ");
        ok = ok && self.emit_operand(b, v, o);
        o.push_str(";\n");
        return ok;
    }

    // A fixed array flowing into a slice-typed destination wraps `{ arr, N }` (the C array decays).
    fn arr_slice_wrap(self: &mut Self, b: &ir::CoreBody, opid: ir::OperandId, want: TypeId, dst: &mut String) bool {
        let opP = b.operand(opid);
        if opP.kind != ir::OP_COPY && opP.kind != ir::OP_MOVE {
            return false;
        }
        let n = self.arr_n(b, opP.ty);
        let alen = if n >= 0 {
            n
        } else {
            self.place_c_arr_len(b, opP.data)
        };
        if alen < 0 {
            return false;
        }
        let mut rm = b.module;
        let mut rt = want;
        self.rty(b, want, &mut rm, &mut rt);
        let yw = *self.p().module_ast_const(rm).type_at(rt);
        if yw.kind != TypeKind::TYPE_INSTANCE {
            return false;
        }
        let it = *self.p().module_ast_const(rm).instance(yw.as_data.inst);
        if !self.is_prelude(it.module, it.decl, "Slice") && !self.is_prelude(it.module, it.decl, "SliceMut") {
            return false;
        }
        let mk = dst.len();
        dst.push_str("(");
        if !self.mg.ctype(rm, rt, "", dst) {
            dst.truncate(mk);
            return false;
        }
        dst.push_str("){ .ptr = ");
        // A zero-length array has no element to point at: the view points at the aligned sentinel,
        // like a reference to a zero-sized value. A view of arrays of aggregates holds a pointer
        // to their wrapper struct (`Mangler::ptr_wraps`): the decayed array pointer converts.
        let mut ok = true;
        if alen == 0 || self.mg.is_zst(rm, it.args[0]) {
            // An array of zero-sized elements has no storage either.
            let mut am = b.module;
            let mut at = opP.ty;
            self.rty(b, opP.ty, &mut am, &mut at);
            ok = self.zst_sentinel_ref(am, at, dst);
        } else if self.mg.ptr_wraps(rm, it.args[0]) {
            dst.push_str("(void *)");
            ok = self.emit_operand(b, opid, dst);
        } else {
            ok = self.emit_operand(b, opid, dst);
        }
        dst.push_str(", .len = ");
        dst.push_i64(alen);
        dst.push_str(" }");
        return ok;
    }

    // Whether place `place` is a C lvalue no `const` qualifies: a local's own storage (no static), or
    // its one leading dereference of a `&mut T` or `*mut T` local. Any other path is not known here.
    fn place_writable_c(self: &Self, b: &ir::CoreBody, place: ir::PlaceId) bool {
        let pl = b.place(place);
        let d = b.local(pl.base);
        if d.storage == ir::LS_STATIC_REF {
            return false;
        }
        let mut derefs: u32 = 0;
        for i in 0..pl.proj_len {
            if b.proj(pl.proj_start + i).kind == ir::PJ_DEREF {
                if i != 0 {
                    return false;
                }
                derefs += 1;
            }
        }
        if derefs == 0 {
            return true;
        }
        let y = self.rty_y(b, d.ty);
        return (y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_POINTER) && y.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8;
    }

    fn ref_cast_needed(self: &mut Self, b: &ir::CoreBody, target: TypeId, place: ir::PlaceId) bool {
        if target == TYPE_NONE {
            return false;
        }
        let mut tm = b.module;
        let mut tt9 = target;
        self.rty(b, target, &mut tm, &mut tt9);
        let ty = *self.p().module_ast_const(tm).type_at(tt9);
        if ty.kind != TypeKind::TYPE_REFERENCE && ty.kind != TypeKind::TYPE_POINTER {
            return true;
        }
        // A mutable address of a place C may spell `const` (one reached through `&T`, an interior
        // `UnsafeCell` borrow) is cast.
        if ty.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 && !self.place_writable_c(b, place) {
            return true;
        }
        let mut em = tm;
        let mut et = ty.as_data.elem;
        let _ = self.mg.resolve(tm, ty.as_data.elem, &mut em, &mut et);
        // A pointer to a fixed array spells its element unqualified (`Mangler`), while the address of
        // an array reached through a `const` path is `const T (*)[N]`: C11 converts neither into the
        // other, so the address is cast.
        let ek = self.p().module_ast_const(em).type_at(et).kind;
        if ek == TypeKind::TYPE_ARRAY && !self.mg.ptr_wraps(em, et) {
            return true;
        }
        let mut pm = b.module;
        let mut pt = b.place(place).ty;
        self.rty(b, pt, &mut pm, &mut pt);
        // A pointer to an array of aggregates names the array's wrapper struct (`Mangler::ptr_wraps`).
        return em != pm || et != pt || self.mg.ptr_wraps(em, et);
    }

    fn emit_rvalue(self: &mut Self, b: &ir::CoreBody, rid: ir::RvalueId, dst: &mut String) bool {
        let rv = b.rvalue(rid);
        if rv.kind == ir::RV_USE {
            if rv.target != TYPE_NONE && self.arr_slice_wrap(b, rv.a, rv.target, dst) {
                return true;
            }
            if rv.b == 1 && self.rty_y(b, b.operand(rv.a).ty).kind == TypeKind::TYPE_INSTANCE {
                // `[]mut T` as `[]T`: the same pointer and length in the shared view's struct.
                let mut sv = self.sget();
                let mut ok = self.emit_operand(b, rv.a, &mut sv);
                dst.push_str("(");
                ok = ok && self.ty_c(b.module, rv.target, "", dst);
                dst.format_into("){{ .ptr = ({}).ptr, .len = ({}).len }}", sv.as_str(), sv.as_str());
                self.sput(sv);
                return ok;
            }
            return self.emit_operand(b, rv.a, dst);
        }
        if (rv.kind == ir::RV_BINARY || rv.kind == ir::RV_UNARY) && self.rty_y(b, rv.target).kind == TypeKind::TYPE_MASK {
            // A mask operator over the lane bits; `!` keeps the bits above the N lanes 0.
            let mut n: i64 = 0;
            let mut bt = BuiltinType::BT_VOID;
            let _ = self.vec_ty(b, rv.target, &mut n, &mut bt);
            dst.push_str("(");
            let mut ok = self.ty_c(b.module, rv.target, "", dst);
            if rv.kind == ir::RV_UNARY {
                dst.push_str(")(~(uint64_t)");
                ok = ok && self.emit_operand(b, rv.a, dst);
                dst.format_into(" & {}u)", ~0u64 >> (64 - n) as u64);
                return ok;
            }
            dst.push_str(")((uint64_t)");
            ok = ok && self.emit_operand(b, rv.a, dst);
            dst.format_into(" {} (uint64_t)", CEmit::c_binop(rv.c as tt::TokenType));
            ok = ok && self.emit_operand(b, rv.b, dst);
            dst.push_str(")");
            return ok;
        }
        if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR {
            // A reference to a zero-sized value binds to the aligned sentinel, EXCEPT `&*p`,
            // which stays the pointer itself (cheaper, and keeps whatever provenance p carried). A
            // void-typed place (a generic member instantiated at `void`) has no C member or variable
            // at all, so its address is the sentinel too.
            {
                let pty9 = b.place(rv.a).ty;
                let rpl9 = b.place(rv.a);
                let cancels9 = rpl9.proj_len != 0 && b.proj(rpl9.proj_start + rpl9.proj_len - 1).kind == ir::PJ_DEREF;
                if !cancels9 && pty9 != TYPE_NONE && self.erased(b, pty9) {
                    let mut rm9 = b.module;
                    let mut rt9 = pty9;
                    self.rty(b, pty9, &mut rm9, &mut rt9);
                    let y9 = *self.p().module_ast_const(rm9).type_at(rt9);
                    let void9 = y9.kind == TypeKind::TYPE_BUILTIN && y9.builtin() == BuiltinType::BT_VOID;
                    // A zero-sized FIELD of a sized struct (a flexible array member) sits at its
                    // offset inside that struct: the address is the struct's plus the offset. A
                    // `void` field has no place in it.
                    let lastj = rpl9.proj_start as usize + rpl9.proj_len as usize;
                    if !void9 && rpl9.proj_len != 0 && b.proj((lastj - 1) as u32).kind == ir::PJ_FIELD {
                        let ownt = if rpl9.proj_len > 1 {
                            b.proj((lastj - 2) as u32).ty
                        } else {
                            b.local(rpl9.base).ty
                        };
                        let mut om = b.module;
                        let mut ot = ownt;
                        self.rty(b, ownt, &mut om, &mut ot);
                        // Only a struct field: a tuple element and an enum payload keep the sentinel.
                        let oa = self.p().module_ast_const(om);
                        let oy = *oa.type_at(ot);
                        let mut ostruct = oy.kind == TypeKind::TYPE_STRUCT;
                        if oy.kind == TypeKind::TYPE_INSTANCE {
                            let oi = *oa.instance(oy.as_data.inst);
                            ostruct = self.p().module_ast_const(oi.module).at_const(oi.decl).kind == NodeKind::NODE_STRUCT;
                        }
                        if ostruct && !self.erased(b, ownt) {
                            // The layout reads concrete types only: an instance over the body's
                            // parameters (`Holder<A>`) grounds through the substitutions first.
                            let mut gt = ot;
                            if !oa.type_concrete(ot) && !self.mg.ground(om, ot, om, &mut gt) {
                                return self.fail("zst-field-offset");
                            }
                            let off = self.mg.lay.field_offset(om, gt, b.proj((lastj - 1) as u32).sub);
                            if off < 0 {
                                return self.fail("zst-field-offset");
                            }
                            dst.push_str("((void *)((char *)&");
                            let ok = self.emit_place_lim(b, rv.a, rpl9.proj_len - 1, dst);
                            dst.format_into(" + {}))", off);
                            return ok;
                        }
                    }
                    return self.zst_sentinel_ref(rm9, rt9, dst);
                }
            }
            // Cast to the recorded result type: u8 buffers reborrowed as char pointers (and
            // const-ness adjustments) are checker-approved.
            let rpl = b.place(rv.a);
            let cancels = rpl.proj_len != 0 && b.proj(rpl.proj_start + rpl.proj_len - 1).kind == ir::PJ_DEREF;
            // An array's address becomes a pointer to its wrapper struct (`Mangler::ptr_wraps`) as a
            // value converted through `__sc_wrap` (`void *`): the elements are only ever accessed
            // as elements, through the member `e`, and no cast applies to the address itself.
            let wrap = !cancels && self.mg.ptr_wraps(b.module, rpl.ty);
            if self.ref_cast_needed(b, rv.target, rv.a) {
                dst.push_str("(");
                if !self.ty_c(b.module, rv.target, "", dst) {
                    return false;
                }
                dst.push_str(")");
            }
            // `&*p` is `p`: a place ending in a dereference cancels the address-of, so emit the place
            // with its trailing deref dropped and no `&`.
            if cancels {
                return self.emit_place_lim(b, rv.a, rpl.proj_len - 1, dst);
            }
            // An array parameter is a pointer in C: its value is the array's address.
            let arr_arg = rpl.proj_len == 0 && b.local(rpl.base).storage == ir::LS_ARG && self.rty_y(b, rpl.ty).kind == TypeKind::TYPE_ARRAY;
            dst.push_str(mbe::if_s(wrap, "__sc_wrap(", ""));
            if !arr_arg {
                dst.push_str("&");
            }
            let okw = self.emit_place(b, rv.a, dst);
            if wrap {
                dst.push_str(")");
            }
            return okw;
        }
        if rv.kind == ir::RV_CAST {
            if rv.b == ir::CAST_COERCE_FROM {
                // The checker's selected conversion method, called as a plain C expression. A
                // conv with its OWN generics (widen<M>) binds them from the argument, and its
                // receiver is always the coercion TARGET.
                let cvr = b.operand(rv.a).ty;
                let cga = self.p().module_ast_const(rv.item.module);
                let has_own = cga.at_const(rv.item.node).kind == NodeKind::NODE_FUNCTION && cga.ext(rv.item.node).function.generics.len != 0;
                // A 128-bit integer result: C's `__int128` (`Mangler::ret_ctype`), into its limbs.
                let k = self.c128_of(b, rv.target);
                let mut ok = true;
                if k != 0 {
                    dst.push_str("SC_C128_OUT(");
                    ok = self.ty_c(b.module, rv.target, "", dst);
                    dst.push_str(", ");
                }
                ok = ok && if has_own {
                    self.conv_sym(b, rv.item, cvr, rv.target, dst)
                } else {
                    self.callee_sym(b, rv.item, 0, 0, cvr, rv.target, TYPE_NONE, TYPE_NONE, dst)
                };
                if ok {
                    dst.push_str("(");
                    ok = self.emit_call_arg(b, rv.item, 0, rv.a, dst);
                    dst.push_str(")");
                }
                if k != 0 {
                    dst.push_str(")");
                }
                return ok;
            }
            if rv.b != ir::CAST_NUMERIC && rv.b != ir::CAST_MASK_BITS && rv.b != ir::CAST_UNCHECKED {
                // A vector and its array convert by `memcpy` at their store (`emit_vec_cast_store`).
                return self.fail("cast");
            }
            if self.same_c_cast(b, &rv) {
                return self.emit_operand(b, rv.a, dst);
            }
            // A float converts to an integer saturating (`__sc_f2i_*`); C leaves an out-of-range value
            // undefined, which `to_int_unchecked` (CAST_UNCHECKED, a plain C cast) requires its caller to
            // exclude.
            let fb = self.int_builtin(b, b.operand(rv.a).ty);
            let tb = self.int_builtin(b, rv.target);
            if rv.b != ir::CAST_UNCHECKED && (fb == BuiltinType::BT_F32 || fb == BuiltinType::BT_F64) && (int_signed(tb) || bt_is_unsigned(
                tb,
            ) || tb == BuiltinType::BT_CHAR) {
                dst.push_str("__sc_f2i_");
                dst.push_str(bt_name(tb));
                dst.push_str("(");
                let okf = self.emit_operand(b, rv.a, dst);
                dst.push_str(")");
                return okf;
            }
            dst.push_str("(");
            let mut ok = self.ty_c(b.module, rv.target, "", dst);
            dst.push_str(")");
            if ok {
                ok = self.emit_operand(b, rv.a, dst);
            }
            return ok;
        }
        if rv.kind == ir::RV_UNARY {
            let t = (rv.b as u8) as tt::TokenType;
            let ub = self.int_builtin(b, b.operand(rv.a).ty);
            // Signed negation overflows at MIN (the checker rejects unsigned negation); a narrow unsigned
            // `~` truncates to its width.
            let hop = if t == tt::TokenType::Minus && int_signed(ub) {
                "neg"
            } else if t == tt::TokenType::Tilde && (ub == BuiltinType::BT_U8 || ub == BuiltinType::BT_U16) {
                "not"
            } else {
                ""
            };
            if hop.len() != 0 {
                dst.push_str("__sc_");
                dst.push_str(hop);
                dst.push_str("_");
                dst.push_str(bt_name(ub));
                dst.push_str("(");
                let okh = self.emit_operand(b, rv.a, dst);
                dst.push_str(")");
                return okh;
            }
            if t == tt::TokenType::Minus {
                // A negative constant operand parenthesizes: `--5.0` is a decrement.
                let mut ev = self.sget();
                let okm = self.emit_operand(b, rv.a, &mut ev);
                let paren = ev.len() != 0 && ev.as_str().byte_at(0) == b'-';
                dst.push_str(mbe::if_s(paren, "-(", "-"));
                dst.push_string(&ev);
                if paren {
                    dst.push_str(")");
                }
                self.sput(ev);
                return okm;
            }
            if t == tt::TokenType::Bang {
                dst.push_str("!");
            } else if t == tt::TokenType::Tilde {
                dst.push_str("~");
            } else {
                return self.fail("unary");
            }
            return self.emit_operand(b, rv.a, dst);
        }
        if rv.kind == ir::RV_BINARY {
            let t = rv.c as tt::TokenType;
            let mut rm4 = b.module;
            let mut rt4 = TYPE_NONE;
            let aref = self.bin_op_ty(b, rv.a, &mut rm4, &mut rt4);
            let mut bm4 = b.module;
            let mut bt4 = TYPE_NONE;
            let bref = self.bin_op_ty(b, rv.b, &mut bm4, &mut bt4);
            if (t == tt::TokenType::Plus || t == tt::TokenType::Minus) && rt4 != TYPE_NONE {
                // C pointer arithmetic scales by the COMPLETE element type; a zero-sized element
                // has none. `p +- n` is `p` (bytes cannot advance); `p - q` cannot yield a count
                // and traps with its own diagnostic (rule: bytes cannot encode ZST elements).
                let ya4 = *self.p().module_ast_const(rm4).type_at(rt4);
                if ya4.kind == TypeKind::TYPE_POINTER {
                    let mut em4 = rm4;
                    let mut et4 = ya4.as_data.elem;
                    if !self.mg.resolve(rm4, ya4.as_data.elem, &mut em4, &mut et4) {
                        em4 = rm4;
                        et4 = ya4.as_data.elem;
                    }
                    self.mg.need_ty(em4, et4);
                    if self.mg.is_zst(em4, et4) {
                        let yb4k = if bt4 != TYPE_NONE {
                            self.p().module_ast_const(bm4).type_at(bt4).kind
                        } else {
                            TypeKind::TYPE_ERROR
                        };
                        if t == tt::TokenType::Minus && yb4k == TypeKind::TYPE_POINTER {
                            dst.push_str("(__sc_zst_ptrdiff(), (intptr_t)0)");
                            return true;
                        }
                        dst.push_str("(");
                        let okp = self.emit_op_d(b, rv.a, aref, dst);
                        dst.push_str(")");
                        return okp;
                    }
                }
            }
            if t == tt::TokenType::EqualEqual || t == tt::TokenType::BangEqual {
                // Pattern tests compare `str` VALUES; C has no struct `==`.
                if self.is_str_ty(rm4, rt4) {
                    if t == tt::TokenType::BangEqual {
                        dst.push_str("!");
                    }
                    self.mg.need_ty(rm4, rt4);
                    dst.push_str("__sc_str_eq(");
                    let mut ok4 = self.emit_op_d(b, rv.a, aref, dst);
                    dst.push_str(", ");
                    if ok4 {
                        ok4 = self.emit_op_d(b, rv.b, bref, dst);
                    }
                    dst.push_str(")");
                    return ok4;
                }
                if self.op_dispatch_agg(rm4, rt4) {
                    // Aggregate equality dispatches through the type's `eq` (checker-approved).
                    if t == tt::TokenType::BangEqual {
                        dst.push_str("!");
                    }
                    if !self.agg_op_sym(rm4, rt4, "eq", dst) {
                        return self.fail("struct-eq");
                    }
                    return self.emit_ref_args(b, &rv, aref, bref, dst);
                }
            }
            if t == tt::TokenType::LessThan || t == tt::TokenType::LessThanEqual || t == tt::TokenType::GreaterThan || t == tt::TokenType::GreaterThanEqual {
                if self.op_dispatch_agg(rm4, rt4) {
                    // Aggregate ordering dispatches through the type's `cmp` (checker-approved).
                    dst.push_str("(");
                    if !self.agg_op_sym(rm4, rt4, "cmp", dst) {
                        return self.fail("struct-cmp");
                    }
                    let ok4 = self.emit_ref_args(b, &rv, aref, bref, dst);
                    dst.push_str(" ");
                    dst.push_str(CEmit::c_binop(t));
                    dst.push_str(" 0)");
                    return ok4;
                }
            }
            {
                // Arithmetic/bitwise on an AGGREGATE dispatches through the overload method the
                // checker approved (compound assigns carry no op_method record; the old emitter
                // re-derived the callee by name at emission, and so does this one).
                let mn = t.op_method();
                if mn.len() != 0 {
                    if self.op_dispatch_agg(rm4, rt4) {
                        if !self.agg_op_sym(rm4, rt4, mn, dst) {
                            return self.fail("struct-op");
                        }
                        dst.push_str("(");
                        if !aref {
                            dst.push_str("&");
                        }
                        let mut ok5 = self.emit_operand(b, rv.a, dst);
                        dst.push_str(", ");
                        let bk5 = self.p().module_ast_const(bm4).type_at(bt4).kind;
                        let bagg5 = bk5 == TypeKind::TYPE_STRUCT || bk5 == TypeKind::TYPE_INSTANCE;
                        if bagg5 && !bref {
                            dst.push_str("&");
                        }
                        if ok5 {
                            ok5 = self.emit_op_d(b, rv.b, bref && !bagg5, dst);
                        }
                        dst.push_str(")");
                        return ok5;
                    }
                }
            }
            let mut ab = BuiltinType::BT_VOID;
            let fname = self.arith_fn(b, &rv, &mut ab);
            if fname.len() != 0 {
                let libm = fname.starts_with("fmod");
                dst.push_str(mbe::if_s(libm, "", "__sc_"));
                dst.push_str(fname);
                if !libm {
                    dst.push_str("_");
                    dst.push_str(bt_name(ab));
                }
                dst.push_str("(");
                let mut okf = self.emit_op_d(b, rv.a, aref, dst);
                dst.push_str(", ");
                if okf {
                    okf = self.emit_op_d(b, rv.b, bref, dst);
                }
                dst.push_str(")");
                return okf;
            }
            // A comparison of a type parameter's values that are floats: their `Eq` and `Ord`, the total
            // order of the encodings (`__sc_tkey_*`).
            let tk = self.total_key_fn(&rv, rm4, rt4);
            if tk.len() != 0 {
                dst.push_str("(");
                dst.push_str(tk);
                dst.push_str("(");
                let mut okt = self.emit_op_d(b, rv.a, aref, dst);
                dst.push_str(") ");
                dst.push_str(CEmit::c_binop(t));
                dst.push_str(" ");
                dst.push_str(tk);
                dst.push_str("(");
                if okt {
                    okt = self.emit_op_d(b, rv.b, bref, dst);
                }
                dst.push_str("))");
                return okt;
            }
            let mut x = rv.a;
            let r = self.cmp_fold(b, &rv, &mut x);
            if r >= 0 {
                return self.emit_cmp_const(b, x, r == 1, dst);
            }
            let op = CEmit::c_binop(t);
            if op.len() == 0 {
                return self.fail("binary");
            }
            let pc = self.ptr_order_cast(rm4, rt4, t);
            dst.push_str("(");
            dst.push_str(pc);
            let mut ok = self.emit_op_d(b, rv.a, aref, dst);
            self.f32_lit_sfx(b, rv.a, bm4, bt4, dst);
            if ok {
                dst.push_str(" ");
                dst.push_str(op);
                dst.push_str(" ");
                dst.push_str(pc);
                ok = self.emit_op_d(b, rv.b, bref, dst);
                self.f32_lit_sfx(b, rv.b, rm4, rt4, dst);
            }
            dst.push_str(")");
            return ok;
        }
        if rv.kind == ir::RV_AGGREGATE {
            return self.emit_aggregate(b, &rv, dst);
        }
        if rv.kind == ir::RV_SLICE {
            return self.emit_slice(b, &rv, dst);
        }
        if rv.kind == ir::RV_LEN {
            let pl = b.place(rv.a);
            let mut rm = b.module;
            let mut rt = pl.ty;
            self.rty(b, pl.ty, &mut rm, &mut rt);
            let y = *self.p().module_ast_const(rm).type_at(rt);
            if (y.kind == TypeKind::TYPE_ARRAY || y.kind == TypeKind::TYPE_SIMD) && self.mg.arr_len(rm, &y) >= 0 {
                dst.push_u64(self.mg.arr_len(rm, &y) as u64);
                return true;
            }
            if y.kind == TypeKind::TYPE_INSTANCE {
                // The views measure by their `len` field, std's `Array` by its storage; nothing else
                // takes RV_LEN.
                let dai = self.p().module_ast_const(rm);
                let it = *dai.instance(y.as_data.inst);
                if self.is_prelude(it.module, it.decl, "Slice") || self.is_prelude(it.module, it.decl, "SliceMut") {
                    dst.push_str("(");
                    let ok = self.emit_place(b, rv.a, dst);
                    dst.push_str(").len");
                    return ok;
                }
                if self.is_prelude(it.module, it.decl, "Array") {
                    let mut pv = self.sget();
                    let ok = self.emit_place(b, rv.a, &mut pv);
                    dst.push_str("(sizeof((");
                    dst.push_string(&pv);
                    dst.push_str(").data) / sizeof((");
                    dst.push_string(&pv);
                    dst.push_str(").data[0]))");
                    self.sput(pv);
                    return ok;
                }
            }
            if self.is_str_ty(rm, rt) {
                dst.push_str("(");
                let ok = self.emit_place(b, rv.a, dst);
                dst.push_str(").len");
                return ok;
            }
            return self.fail("len");
        }
        if rv.kind == ir::RV_DISCRIMINANT {
            let pl = b.place(rv.a);
            let mut rm0 = b.module;
            let mut rt0 = pl.ty;
            self.rty(b, pl.ty, &mut rm0, &mut rt0);
            let derefs = self.peel_refs(&mut rm0, &mut rt0);
            let decl = self.agg_decl_res(rm0, rt0);
            if decl == NODE_NONE {
                return self.fail("discr");
            }
            self.mg.need_ty(rm0, rt0);
            let am = self.agg_module_res(rm0, rt0);
            // a payload enum's tag reads through `->` on the last dereference: `self->tag`, not
            // `(*self).tag`. A bare enum has no member, so its value stays a plain dereference.
            let payload = self.p().module_ast_const(am).enum_has_payload(decl);
            if payload {
                let mut ndm: ModuleId = 0;
                let mut ndn = NODE_NONE;
                let mut ns = NODE_NONE;
                let mut nn = NODE_NONE;
                let nk = self.mg.niche_ty(rm0, rt0, &mut ndm, &mut ndn, &mut ns, &mut nn);
                if nk.kind != lay::NK_NONE {
                    // The discriminant is a test of the payload's niche word.
                    let mut v = self.sget();
                    for _d in 0..derefs {
                        v.push_str("(*");
                    }
                    let ok = self.emit_place(b, rv.a, &mut v);
                    for _d in 0..derefs {
                        v.push_str(")");
                    }
                    if ok {
                        self.mg.niche_discr(am, decl, ns, nn, nk, &v, false, dst);
                    }
                    self.sput(v);
                    return ok;
                }
            }
            if payload && derefs == 0 && pl.proj_len != 0 && b.proj(pl.proj_start + pl.proj_len - 1).kind == ir::PJ_DEREF {
                // a trailing dereference folds into the arrow: `e->tag`, not `(*e).tag`
                let ok = self.emit_place_lim(b, rv.a, pl.proj_len - 1, dst);
                if ok {
                    dst.push_str("->tag");
                }
                return ok;
            }
            let arrow = payload && derefs >= 1;
            let outer = if arrow {
                derefs - 1
            } else {
                derefs
            };
            for _d in 0..outer {
                dst.push_str("(*");
            }
            let ok = self.emit_place(b, rv.a, dst);
            for _d in 0..outer {
                dst.push_str(")");
            }
            if ok && arrow {
                dst.push_str("->tag");
            } else if ok && payload {
                dst.push_str(".tag");
            }
            return ok;
        }
        if rv.kind == ir::RV_INTRINSIC {
            let k = rv.c as u32;
            if k == ir::IN_SIZEOF as u32 || k == ir::IN_ALIGNOF as u32 {
                {
                    // An ARRAY type spells `sizeof(T[N])` (the bare ctype decays to `T *`).
                    let mut rmZ = b.module;
                    let mut rtZ = rv.b;
                    self.rty(b, rv.b, &mut rmZ, &mut rtZ);
                    if self.mg.is_zst(rmZ, rtZ) {
                        // Zero-sized types have no complete C type: sizeof/alignof are semantic.
                        if k == ir::IN_SIZEOF as u32 {
                            dst.push_str("0");
                        } else {
                            let loz = self.mg.layout_sub(rmZ, rtZ);
                            dst.push_u64(pick(loz.ok && loz.align > 1, loz.align, 1));
                        }
                        return true;
                    }
                    let yz = *self.p().module_ast_const(rmZ).type_at(rtZ);
                    if yz.kind == TypeKind::TYPE_ARRAY {
                        let nz = self.mg.arr_len(rmZ, &yz);
                        if nz < 0 {
                            return self.fail("array-length");
                        }
                        dst.push_str(mbe::if_s(k == ir::IN_SIZEOF as u32, "sizeof(", "_Alignof("));
                        let okz = self.mg.ctype(rmZ, yz.as_data.elem, "", dst);
                        dst.push_str("[");
                        dst.push_u64(nz as u64);
                        dst.push_str("])");
                        return okz;
                    }
                }
                dst.push_str(mbe::if_s(k == ir::IN_SIZEOF as u32, "sizeof(", "_Alignof("));
                let ok = self.ty_c(b.module, rv.b, "", dst);
                dst.push_str(")");
                return ok;
            }
            if k == ir::IN_TYPE_NAME as u32 {
                // The instance's spelling, as a `str` literal.
                if rv.b == TYPE_NONE {
                    return self.fail("type-name");
                }
                // Grounded through the instance's bindings: `Self` of `W<T>` spells `W<u32>`.
                let mut rm = b.module;
                let mut rt = rv.b;
                if !self.mg.ground(b.module, rv.b, b.module, &mut rt) {
                    self.rty(b, rv.b, &mut rm, &mut rt);
                }
                let mut nm = self.sget();
                rnd::render_qualified_name(self.p(), self.p().module_ast_const(rm), rt, &mut nm);
                let mut lit = self.sget();
                lit.push_str("\"");
                push_c_escaped(&nm, &mut lit);
                lit.push_str("\"");
                dst.push_str("(");
                let ok = self.ty_c(b.module, rv.target, "", dst);
                dst.push_str(")");
                push_c_str_view(&lit, dst);
                self.sput(lit);
                self.sput(nm);
                return ok;
            }
            if k == ir::IN_TYPE_INFO as u32 {
                if rv.b == TYPE_NONE {
                    return self.fail("type-info");
                }
                let mut rm = b.module;
                let mut rt = rv.b;
                self.rty(b, rv.b, &mut rm, &mut rt);
                return self.ti_need(rm, rt, dst) || self.fail("type-info");
            }
            if k == ir::IN_TYPE_ID as u32 {
                if rv.b == TYPE_NONE {
                    return self.fail("type-id");
                }
                let mut rm = b.module;
                let mut rt = rv.b;
                if !self.mg.ground(b.module, rv.b, b.module, &mut rt) {
                    self.rty(b, rv.b, &mut rm, &mut rt);
                }
                let tid = rnd::canon_type_id(self.p(), rm, rt);
                dst.push_u64(tid);
                dst.push_str("ULL");
                return true;
            }
            if k == ir::IN_SIMD_NATIVE_LANES as u32 {
                if rv.b == TYPE_NONE {
                    return self.fail("simd-native-lanes");
                }
                let mut rm = b.module;
                let mut rt = rv.b;
                self.rty(b, rv.b, &mut rm, &mut rt);
                let ry = *self.p().module_ast_const(rm).type_at(rt);
                let bt = if ry.kind == TypeKind::TYPE_BUILTIN {
                    ry.builtin()
                } else {
                    BuiltinType::BT_U32
                };
                let pb = lay::target_for(self.p().arch).ptr as u32;
                let nl = cf::native_lanes(self.fs, self.p().simd_width, cf::simd_elem_bytes(bt, pb));
                dst.push_u64(nl);
                dst.push_str("ULL");
                return true;
            }
            if k == ir::IN_CUSTOM_ATTR as u32 || k == ir::IN_CUSTOM_ATTRS as u32 || k == ir::IN_ANNOTATED as u32 || k == ir::IN_ANNOTATED_FNS as u32 {
                if rv.b == TYPE_NONE || rv.target == TYPE_NONE {
                    return self.fail("custom-attr");
                }
                let mode: u8 = if k == ir::IN_CUSTOM_ATTR as u32 {
                    0
                } else if k == ir::IN_CUSTOM_ATTRS as u32 {
                    1
                } else if k == ir::IN_ANNOTATED as u32 {
                    2
                } else {
                    3
                };
                return self.ca_need(b.module, rv.item, rv.b, rv.target, mode, dst) || self.fail("custom-attr");
            }
            if k == ir::IN_DANGLING as u32 {
                if rv.b == TYPE_NONE {
                    return self.fail("dangling");
                }
                let mut rmD = b.module;
                let mut rtD = rv.b;
                self.rty(b, rv.b, &mut rmD, &mut rtD);
                return self.zst_sentinel_ref(rmD, rtD, dst);
            }
            if k == ir::IN_ZEROED as u32 {
                if rv.target != TYPE_NONE && self.erased(b, rv.target) {
                    // Erased destinations suppress the whole store.
                    return self.fail("zst-zeroed");
                }
                // A value that holds a Box has no all-zero form: the instance panics instead.
                let boxed = self.mg.holds_box(b.module, rv.target, 0);
                if boxed {
                    dst.push_str("(__sc_panic_str((const uint8_t *)\"");
                    dst.push_str(ZEROED_BOX_MSG);
                    dst.push_str("\", ");
                    dst.push_u64(ZEROED_BOX_MSG.len() as u64);
                    dst.push_str("), ");
                }
                dst.push_str("(");
                let ok = self.ty_c(b.module, rv.target, "", dst);
                dst.push_str("){");
                dst.push_str("0");
                dst.push_str("}");
                if boxed {
                    dst.push_str(")");
                }
                return ok;
            }
            if k == ir::IN_VA_ARG as u32 {
                let mut ts = self.sget();
                if !self.ty_c(b.module, rv.target, "", &mut ts) {
                    self.sput(ts);
                    return self.fail("va-arg");
                }
                // A variadic argument arrives with C's default promotions: a `float` as a `double`,
                // a narrower integer as an `int`. Read the promoted type, then convert.
                let mut rmA = b.module;
                let mut rtA = rv.target;
                self.rty(b, rv.target, &mut rmA, &mut rtA);
                let yA = *self.p().module_ast_const(rmA).type_at(rtA);
                let mut promoted = "";
                if yA.kind == TypeKind::TYPE_BUILTIN {
                    let bt = yA.builtin();
                    if bt == BuiltinType::BT_F32 {
                        promoted = "double";
                    } else if bt == BuiltinType::BT_BOOL || bt == BuiltinType::BT_CHAR || bt == BuiltinType::BT_I8 || bt == BuiltinType::BT_U8 || bt == BuiltinType::BT_I16 || bt == BuiltinType::BT_U16 {
                        promoted = "int";
                    }
                }
                // A 128-bit integer arrives as C's `__int128`, as every call passes it (`c128_arg`).
                let ck = self.mg.c128_kind(rmA, rtA);
                if ck != 0 {
                    promoted = mbe::if_s(ck == 1, "SC_C128_S", "SC_C128_U");
                    dst.push_str("SC_C128_OUT(");
                    dst.push_string(&ts);
                    dst.push_str(", ");
                } else if promoted.len() != 0 {
                    dst.push_str("(");
                    dst.push_string(&ts);
                    dst.push_str(")");
                }
                dst.push_str("va_arg(");
                let ok = self.emit_operand(b, b.oper_arg(rv.a as usize), dst);
                dst.push_str(", ");
                if promoted.len() != 0 {
                    dst.push_str(promoted);
                } else {
                    dst.push_string(&ts);
                }
                dst.push_str(mbe::if_s(ck != 0, "))", ")"));
                self.sput(ts);
                return ok;
            }
            if k == ir::IN_DYN_TID as u32 {
                // Vtable identity test: the tid slot holds the concrete source type's mangled
                // spelling (dyn_pair), so equality with the queried type's spelling decides.
                let mut rmT = b.module;
                let mut rtT = rv.target;
                self.rty(b, rv.target, &mut rmT, &mut rtT);
                let yT = *self.p().module_ast_const(rmT).type_at(rtT);
                if yT.kind != TypeKind::TYPE_REFERENCE {
                    return self.fail("dyn-tid");
                }
                let mut spell = self.sget();
                if !self.mg.type_m(rmT, yT.as_data.elem, &mut spell) {
                    self.sput(spell);
                    return self.fail("dyn-tid");
                }
                dst.push_str("(strcmp((");
                let ok = self.emit_operand(b, b.oper_arg(rv.a as usize), dst);
                dst.push_str(").vt->tid, \"");
                dst.push_string(&spell);
                dst.push_str("\") == 0)");
                self.sput(spell);
                return ok;
            }
            if k == ir::IN_DYN_DATA as u32 {
                dst.push_str("((");
                if !self.ty_c(b.module, rv.target, "", dst) {
                    return self.fail("dyn-data");
                }
                dst.push_str(")(");
                if !self.emit_operand(b, b.oper_arg(rv.a as usize), dst) {
                    return false;
                }
                dst.push_str(").data)");
                return true;
            }
            if k == ir::IN_BOUNDS as u32 {
                if rv.item.node == ir::CHECK_LANES {
                    self.mg.lane_check_use();
                }
                return self.emit_intrinsic_call(
                    b,
                    mbe::if_s(rv.item.node == ir::CHECK_LANES, "__sc_lane(", "__sc_bounds("),
                    rv.a,
                    2,
                    dst,
                );
            }
            if k == ir::IN_BOUNDS_PROVEN as u32 {
                // The proof made the panic edge unreachable: only the index value remains.
                return self.emit_operand(b, b.oper_arg(rv.a as usize), dst);
            }
            if k == ir::IN_BOUNDS_GROUP as u32 {
                // A vector access's check names its start, lanes and length.
                if rv.item.node == ir::CHECK_VEC {
                    self.mg.lane_check_use();
                }
                return self.emit_intrinsic_call(
                    b,
                    mbe::if_s(rv.item.node == ir::CHECK_VEC, "__sc_bounds_vec(", "__sc_bounds_group("),
                    rv.a,
                    3,
                    dst,
                );
            }
            if k == ir::IN_BOUNDS_GROUP_PROVEN as u32 {
                return self.emit_operand(b, b.oper_arg(rv.a as usize), dst);
            }
            if k == ir::IN_GROUP_FITS as u32 {
                return self.emit_intrinsic_call(b, "__sc_fits(", rv.a, 3, dst);
            }
            if k == ir::IN_RANGE_BOUNDS as u32 {
                return self.emit_intrinsic_call(b, "__sc_range(", rv.a, 3, dst);
            }
            if k == ir::IN_RANGE_BOUNDS_PROVEN as u32 {
                // Only the validated exclusive end remains.
                return self.emit_operand(b, b.oper_arg((rv.a + 1) as usize), dst);
            }
            if k == ir::IN_RETURN_ADDRESS as u32 {
                // wasm has no frame walk.
                dst.push_str(
                    mbe::if_s(
                        self.isa().return_address,
                        "__builtin_extract_return_addr(__builtin_return_address(0))",
                        "((void *)0)",
                    ),
                );
                return true;
            }
            if k == ir::IN_VOLATILE_LOAD as u32 || k == ir::IN_NT_LOAD as u32 {
                return self.volatile_lvalue(b, b.oper_arg(rv.a as usize), rv.target, true, dst);
            }
            if k == ir::IN_DECLASSIFY as u32 {
                return self.emit_operand(b, b.oper_arg(rv.a as usize), dst);
            }
            if k == ir::IN_LIKELY as u32 || k == ir::IN_UNLIKELY as u32 {
                dst.push_str("__builtin_expect(");
                let ok = self.emit_operand(b, b.oper_arg(rv.a as usize), dst);
                dst.push_str(mbe::if_s(k == ir::IN_LIKELY as u32, ", 1)", ", 0)"));
                return ok;
            }
            if k == ir::IN_CHUNK as u32 {
                // A strip-mined loop's chunk end, through the tick budget; the loop's own end where
                // the body prints no tick. The helper counts in 64-bit two's complement.
                let eop = b.oper_arg((rv.a + 1) as usize);
                if !self.ticks_on(b) {
                    return self.emit_operand(b, eop, dst);
                }
                let wide = mbe::if_s(int_signed(self.int_builtin(b, rv.target)), "(uint64_t)", "");
                dst.push_str("(");
                let mut ok = self.ty_c(b.module, rv.target, "", dst);
                dst.push_str(")__sc_chunk_end(&__sc_spc, ");
                dst.push_str(wide);
                ok = ok && self.emit_operand(b, b.oper_arg(rv.a as usize), dst);
                dst.push_str(", ");
                dst.push_str(wide);
                ok = ok && self.emit_operand(b, eop, dst);
                dst.push_str(")");
                return ok;
            }
            return self.fail("intrinsic");
        }
        if rv.kind == ir::RV_CLOSURE {
            let none = String::new();
            let mut post = String::new();
            return self.emit_closure_env(b, &rv, &none, dst, &mut post);
        }
        if rv.kind == ir::RV_DYN {
            // Borrowed erasure: the operand is already a pointer. Owned erasures (Box payloads,
            // boxed closure envs) are statement-level (emit_stmt intercepts them).
            let oty = b.operand(rv.a).ty;
            let mut om = b.module;
            let mut ot = oty;
            self.rty(b, oty, &mut om, &mut ot);
            let oy = *self.p().module_ast_const(om).type_at(ot);
            let mut dm = b.module;
            let mut dt = rv.target;
            self.rty(b, rv.target, &mut dm, &mut dt);
            let mut tc = self.sget();
            let mut pair = self.sget();
            let mut ok = self.ty_c(b.module, rv.target, "", &mut tc);
            if ok && oy.kind == TypeKind::TYPE_DYN {
                // An upcast: the data pointer stays, and the table is the superinterface's that the
                // source table points at.
                let dty = *self.p().module_ast_const(dm).type_at(dt);
                ok = self.dyn_request(om, ot) && self.dyn_request(dm, dt) && self.mg.dyn_stem(dm, &dty, &mut pair);
                if ok {
                    dst.push_str("((");
                    dst.push_string(&tc);
                    dst.push_str("){ .data = (");
                    ok = self.emit_operand(b, rv.a, dst);
                    dst.push_str(").data, .vt = (");
                    ok = ok && self.emit_operand(b, rv.a, dst);
                    dst.push_str(").vt->__super_");
                    dst.push_string(&pair);
                    dst.push_str(" })");
                }
            } else if ok && (oy.kind == TypeKind::TYPE_REFERENCE || oy.kind == TypeKind::TYPE_POINTER) {
                let mut em = om;
                let mut et = oy.as_data.elem;
                if !self.mg.resolve(om, oy.as_data.elem, &mut em, &mut et) {
                    ok = self.fail("dyn-src");
                }
                if ok && self.p().module_ast_const(em).type_at(et).kind == TypeKind::TYPE_DYN {
                    // A borrow of an owned dyn value of the same interface (`&Box<dyn I>` as `&dyn I`): its
                    // data and table, which every dyn type of the interface spells alike.
                    dst.push_str("(*(");
                    ok = self.emit_operand(b, rv.a, dst);
                    dst.push_str("))");
                    self.sput(tc);
                    self.sput(pair);
                    return ok;
                }
                if ok {
                    ok = self.dyn_pair(dm, dt, em, et, false, 0, TYPE_NONE, &mut pair);
                }
                if ok {
                    dst.push_str("((");
                    dst.push_string(&tc);
                    dst.push_str("){ .data = (void *)");
                    ok = self.emit_operand(b, rv.a, dst);
                    dst.push_str(", .vt = &");
                    dst.push_string(&pair);
                    dst.push_str("__vtbl })");
                }
            } else if ok {
                // Owned Box source: the payload pointer moves into the fat value.
                let mut boxed = false;
                if oy.kind == TypeKind::TYPE_INSTANCE {
                    let a9 = self.p().module_ast_const(om);
                    let it9 = *a9.instance(oy.as_data.inst);
                    if self.is_prelude(it9.module, it9.decl, "Box") && it9.n > 0 {
                        let mut em = om;
                        let mut et = it9.args[0];
                        if !self.mg.resolve(om, it9.args[0], &mut em, &mut et) {
                            ok = self.fail("dyn-src");
                        }
                        // The allocator the checker recorded (TYPE_NONE: Global).
                        let mut alm = b.module;
                        let mut alt = rv.b;
                        if alt != TYPE_NONE {
                            self.rty(b, rv.b, &mut alm, &mut alt);
                            if self.mg.is_global(alm, alt) {
                                alt = TYPE_NONE;
                            }
                        }
                        if ok {
                            ok = self.dyn_pair(dm, dt, em, et, true, alm, alt, &mut pair);
                        }
                        boxed = ok;
                        if ok {
                            dst.push_str("((");
                            dst.push_string(&tc);
                            dst.push_str("){ .data = (void *)(");
                            ok = self.emit_operand(b, rv.a, dst);
                            dst.push_str(").ptr, .vt = &");
                            dst.push_string(&pair);
                            dst.push_str("__vtbl })");
                        }
                    }
                }
                if ok && !boxed {
                    ok = self.fail("dyn-owned");
                }
            }
            self.sput(tc);
            self.sput(pair);
            return ok;
        }
        return self.fail("rvalue");
    }

    // `(View){ .ptr = <base storage> + lo, .len = (<hi>|<container len>) [+1] - lo }`: str,
    // Slice-family instances (ptr/len members) and fixed arrays slice structurally.
    fn emit_slice(self: &mut Self, b: &ir::CoreBody, rv: &ir::Rvalue, dst: &mut String) bool {
        let bpl = b.place(rv.a);
        let mut rm = b.module;
        let mut rt = bpl.ty;
        self.rty(b, bpl.ty, &mut rm, &mut rt);
        let by = *self.p().module_ast_const(rm).type_at(rt);
        let is_arr = by.kind == TypeKind::TYPE_ARRAY;
        if !is_arr && by.kind != TypeKind::TYPE_INSTANCE && !self.is_str_ty(rm, rt) {
            return self.fail("slice-base");
        }
        let mut bv = self.sget();
        let mut sv = self.sget();
        let mut ev = self.sget();
        let mut ok = self.emit_place(b, rv.a, &mut bv);
        if ok && rv.b != ir::IR_NONE {
            ok = self.emit_operand(b, rv.b, &mut sv);
        }
        if ok && rv.item.node != ir::IR_NONE {
            ok = self.emit_operand(b, rv.item.node, &mut ev);
        }
        let mut cast = self.sget();
        if ok {
            ok = self.ty_c(b.module, rv.target, "", &mut cast);
        }
        // An `Array<T, N>` value stores in `data` (a fixed C array), not `ptr`.
        let mut is_arri = false;
        if !is_arr && by.kind == TypeKind::TYPE_INSTANCE {
            let itA = *self.p().module_ast_const(rm).instance(by.as_data.inst);
            is_arri = self.is_prelude(itA.module, itA.decl, "Array");
        }
        if ok {
            dst.push_str("(");
            dst.push_string(&cast);
            dst.push_str("){ .ptr = ");
            // A C array of arrays decays to an array pointer; the view of arrays of aggregates
            // holds a pointer to their wrapper struct (`Mangler::ptr_wraps`): convert the value.
            let ty9 = *self.p().module_ast_const(b.module).type_at(rv.target);
            let elem9 = if ty9.kind == TypeKind::TYPE_INSTANCE {
                self.p().module_ast_const(b.module).instance(ty9.as_data.inst).args[0]
            } else {
                TYPE_NONE
            };
            // Zero-sized elements take no bytes: the view starts where its base does, and an array
            // of them has no storage, so the view points at the aligned sentinel.
            let zst9 = elem9 != TYPE_NONE && self.mg.is_zst(b.module, elem9);
            let wr = (is_arr || is_arri) && elem9 != TYPE_NONE && self.mg.ptr_wraps(b.module, elem9);
            if wr {
                dst.push_str("(void *)(");
            }
            if zst9 && (is_arr || is_arri) {
                ok = self.zst_sentinel_ref(b.module, elem9, dst);
            } else if (is_arr || is_arri) && elem9 != TYPE_NONE && self.mg.is_zst(rm, rt) {
                // A zero-length array has no storage either: the view (of no element) points at the
                // sentinel, as its subscript does.
                dst.push_str("((");
                ok = ok && self.ty_c(b.module, elem9, "*", dst);
                dst.push_str(")");
                ok = ok && self.zst_sentinel_ref(rm, rt, dst);
                dst.push_str(")");
            } else {
                dst.push_string(&bv);
                if is_arri {
                    dst.push_str(".data");
                } else if !is_arr {
                    dst.push_str(".ptr");
                }
            }
            if sv.len() != 0 && !zst9 {
                dst.push_str(" + ");
                dst.push_string(&sv);
                // Pointer arithmetic needs the element's definition, not its forward declaration.
                if elem9 != TYPE_NONE {
                    self.mg.need_ty(b.module, elem9);
                }
            }
            if wr {
                dst.push_str(")");
            }
            dst.push_str(", .len = ");
            if ev.len() != 0 {
                // The end operand is a VALIDATED exclusive end (IN_RANGE_BOUNDS ran first).
                dst.push_str("(");
                dst.push_string(&ev);
                dst.push_str(")");
            } else if is_arr {
                let nb = self.mg.arr_len(rm, &by);
                ok = ok && nb >= 0;
                dst.push_u64(nb as u64);
            } else if is_arri {
                dst.push_str("sizeof(");
                dst.push_string(&bv);
                dst.push_str(".data) / sizeof(");
                dst.push_string(&bv);
                dst.push_str(".data[0])");
            } else {
                dst.push_string(&bv);
                dst.push_str(".len");
            }
            if sv.len() != 0 {
                dst.push_str(" - ");
                dst.push_string(&sv);
            }
            dst.push_str(" }");
        }
        self.sput(bv);
        self.sput(sv);
        self.sput(ev);
        self.sput(cast);
        return ok;
    }

    // Env literal `(closure_N_env){ .cap = op, ... }`; a capture-less closure value is the bare
    // hoisted function; a mutated capture stores the binding's address. With a non-empty `lhs`
    // (the store's place), a fixed-array capture copied by value is left out of the literal and
    // copied into `lhs.cap` by a statement appended to `post`: C cannot initialize an array member
    // from a variable.
    fn emit_closure_env(
        self: &mut Self,
        b: &ir::CoreBody,
        rv: &ir::Rvalue,
        lhs: &String,
        dst: &mut String,
        post: &mut String,
    ) bool {
        let cm = rv.item.module;
        let cn = rv.item.node;
        let ca = self.p().module_ast_const(cm);
        if rv.b == 0 {
            self.mg.closure_sym(cm, cn, dst);
            return true;
        }
        let cf = *ca.closure_fact_ref(cn).unwrap();
        let caps = ca.caps_slice(&cf);
        if cf.ncaps != rv.b {
            return self.fail("closure-caps");
        }
        dst.push_str("(");
        let st9 = dst.len();
        self.mg.closure_sym(cm, cn, dst);
        dst.push_str("_env){ ");
        self.mg.need_name(fnv(dst.as_str().slice(st9, dst.len() - 3)), true);
        let mut ok = true;
        let mut ne9: u32 = 0;
        for i in 0..rv.b {
            if !ok {
                break;
            }
            let opid9 = b.oper_arg((rv.a + i) as usize);
            let aty9 = b.operand(opid9).ty;
            if aty9 != TYPE_NONE && self.erased(b, aty9) {
                // Zero-sized captures have no env member (see the env struct).
                continue;
            }
            let csp = caps[i as usize].name;
            if csp.end <= csp.start {
                ok = self.fail("closure-cap-name");
                break;
            }
            let by_ref = ((cf.mut_caps | cf.ref_caps) >> i as u64 & 1u64) != 0;
            let op = b.operand(opid9);
            if !by_ref && lhs.len() != 0 && (op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE) && self.rty_y(b, aty9).kind == TypeKind::TYPE_ARRAY {
                let mut mem = self.sget();
                mem.push_string(lhs);
                mem.push_str(".");
                self.mg.ident(cm, csp, &mut mem);
                ok = self.emit_array_copy(post, b, &mem, op.data);
                self.sput(mem);
                continue;
            }
            if ne9 != 0 {
                dst.push_str(", ");
            }
            ne9 += 1;
            dst.push_str(".");
            self.mg.ident(cm, csp, dst);
            dst.push_str(" = ");
            if by_ref {
                if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE {
                    ok = self.fail("closure-mut-cap");
                    break;
                }
                // A `restrict` parameter's address is a pointer to a `restrict`-qualified object, which
                // the member's type is not: C converts it through `void *` without the qualifier.
                let pl = b.place(op.data);
                if pl.proj_len == 0 && self.restrict_param(b, pl.base) {
                    dst.push_str("(void *)");
                }
                dst.push_str("&");
                ok = self.emit_place(b, op.data, dst);
            } else {
                ok = self.emit_operand(b, opid9, dst);
            }
        }
        if ne9 == 0 {
            // All captures zero-sized: initialize the carrier byte.
            dst.push_str("0");
        }
        dst.push_str(" }");
        return ok;
    }

    // Does closure rvalue `rv` copy a fixed-array capture by value (see `emit_closure_env`)?
    fn closure_has_array_cap(self: &Self, b: &ir::CoreBody, rv: &ir::Rvalue) bool {
        if rv.b == 0 {
            return false;
        }
        let cf = *self.p().module_ast_const(rv.item.module).closure_fact_ref(rv.item.node).unwrap();
        for i in 0..rv.b {
            let op = b.operand(b.oper_arg((rv.a + i) as usize));
            let by_ref = ((cf.mut_caps | cf.ref_caps) >> i as u64 & 1u64) != 0;
            if !by_ref && (op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE) && self.rty_y(b, op.ty).kind == TypeKind::TYPE_ARRAY {
                return true;
            }
        }
        return false;
    }

    // `lhs = (closure_N_env){ .. };` then one copy per fixed-array capture.
    fn emit_closure_store_arrays(self: &mut Self, o: &mut String, b: &ir::CoreBody, s: &ir::Statement, rv: &ir::Rvalue) bool {
        let mut lhs = self.sget();
        let mut post = self.sget();
        let mut ok = self.emit_place(b, s.place, &mut lhs);
        if ok {
            o.push_str("  ");
            o.push_string(&lhs);
            o.push_str(" = ");
            ok = self.emit_closure_env(b, rv, &lhs, o, &mut post);
            o.push_str(";\n");
            o.push_string(&post);
        }
        self.sput(lhs);
        self.sput(post);
        return ok;
    }

    fn emit_aggregate(self: &mut Self, b: &ir::CoreBody, rv: &ir::Rvalue, dst: &mut String) bool {
        if rv.c == ir::AGG_VARIANT {
            let edecl = self.agg_decl(b, rv.target);
            if edecl == NODE_NONE {
                return self.fail("agg-enum");
            }
            let am = self.agg_module(b, rv.target);
            if !self.p().module_ast_const(am).enum_has_payload(edecl) {
                self.mg.enum_tag(am, edecl, rv.item.node, dst);
                return true;
            }
            let mut nrm = b.module;
            let mut nrt = rv.target;
            self.rty(b, rv.target, &mut nrm, &mut nrt);
            let mut ndm: ModuleId = 0;
            let mut ndn = NODE_NONE;
            let mut ns = NODE_NONE;
            let mut nn = NODE_NONE;
            let nk = self.mg.niche_ty(nrm, nrt, &mut ndm, &mut ndn, &mut ns, &mut nn);
            if nk.kind != lay::NK_NONE {
                // No tag: `none` is the value whose niche word is its `none` value (all-zero for a
                // pointer), `some` its payload alone.
                dst.push_str("(");
                let mut ok = self.ty_c(b.module, rv.target, "", dst);
                if !ok {
                    return false;
                }
                if rv.item.node != ns {
                    dst.push_str("){ ");
                    if nk.none == 0 {
                        dst.push_str("0");
                    } else {
                        self.mg.niche_path(am, ns, nk, ".", dst);
                        dst.push_str(" = ");
                        mbe::niche_none(nk, dst);
                    }
                    dst.push_str(" }");
                    return true;
                }
                dst.push_str("){ .payload.");
                let ea = self.p().module_ast_const(am);
                self.mg.ident(am, ea.at_const(ea.at_const(ns).as_data.variant.name).as_data.name.text, dst);
                dst.push_str(" = { ");
                ok = self.emit_operand(b, b.oper_arg(rv.a as usize), dst);
                dst.push_str(" } }");
                return ok;
            }
            let mut tag = self.sget();
            self.mg.enum_tag(am, edecl, rv.item.node, &mut tag);
            dst.push_str("(");
            let mut ok = self.ty_c(b.module, rv.target, "", dst);
            if ok {
                dst.push_str("){ .tag = ");
                dst.push_string(&tag);
                let mut vmat9: u32 = 0;
                for i in 0..rv.b {
                    let aty9 = b.operand(b.oper_arg((rv.a + i) as usize)).ty;
                    if !(aty9 != TYPE_NONE && self.erased(b, aty9)) {
                        vmat9 += 1;
                    }
                }
                if vmat9 != 0 {
                    dst.push_str(", .payload.");
                    let ea = self.p().module_ast_const(am);
                    let vd9 = ea.at_const(rv.item.node).as_variant();
                    self.mg.ident(am, ea.at_const(vd9.name).as_data.name.text, dst);
                    dst.push_str(" = ");
                    ok = self.emit_agg_fields(b, rv, am, vd9.payload, pick(vd9.struct_payload, 2u8, 0u8), dst);
                }
                dst.push_str(" }");
            }
            self.sput(tag);
            return ok;
        }
        if rv.c == ir::AGG_STRUCT || rv.c == ir::AGG_TUPLE {
            dst.push_str("(");
            if !self.ty_c(b.module, rv.target, "", dst) {
                return false;
            }
            dst.push_str(")");
            if rv.b == 0 {
                // A stored member always exists (ZST targets are suppressed upstream).
                dst.push_str("{0}");
                return true;
            }
            if rv.c == ir::AGG_TUPLE {
                return self.emit_agg_fields(b, rv, 0, NodeList { start: 0, len: 0 }, 0, dst);
            }
            let sdecl = self.agg_decl(b, rv.target);
            if sdecl == NODE_NONE {
                return self.fail("agg-struct");
            }
            let am = self.agg_module(b, rv.target);
            let sa = self.p().module_ast_const(am);
            let ms = sa.ext(sdecl).aggregate.members;
            if ms.len != rv.b {
                return self.fail("agg-arity");
            }
            return self.emit_agg_fields(b, rv, am, ms, 1, dst);
        }
        return self.fail("agg-kind");
    }

    // Emit `{ .field = op, ... }` for tuple (`mode == 0`), struct (`mode == 1`, `field_ident`), or
    // struct-variant payload (`mode == 2`, `ident`).
    fn emit_agg_fields(
        self: &mut Self,
        b: &ir::CoreBody,
        rv: &ir::Rvalue,
        am: ModuleId,
        ms: NodeList,
        mode: u8,
        dst: &mut String,
    ) bool {
        let sa = if mode != 0 {
            self.p().module_ast_const(am)
        } else {
            null
        };
        dst.push_str("{ ");
        let mut ok = true;
        let mut ne: u32 = 0;
        for i in 0..rv.b {
            if !ok {
                break;
            }
            let opid = b.oper_arg((rv.a + i) as usize);
            if opid == ir::IR_NONE {
                continue;
            }
            let aty = b.operand(opid).ty;
            if aty != TYPE_NONE && self.erased(b, aty) {
                continue;
            }
            if ne != 0 {
                dst.push_str(", ");
            }
            ne += 1;
            if mode == 0 {
                dst.push_str("._");
                dst.push_u64(i);
            } else {
                dst.push_str(".");
                let fid = sa.list(ms)[i as usize];
                if mode == 1 {
                    self.mg.field_ident(am, fid, dst);
                } else {
                    self.mg.ident(am, sa.at_const(sa.at_const(fid).as_data.field.name).as_data.name.text, dst);
                }
            }
            dst.push_str(" = ");
            ok = self.emit_operand(b, opid, dst);
        }
        if ne == 0 {
            dst.push_str("0");
        }
        dst.push_str(" }");
        return ok;
    }

    // The prototype of an extern function of a block without a header (a runtime primitive, or a C
    // function whose header the build cannot include), typed from its declaration: an extern
    // function is never generic, so
    // its parameter and result annotations carry their types in the callee's module. A call-site
    // operand can hold a value before its conversion to the parameter type. Variadic tails past the
    // declared params are cut at `...`.
    fn collect_extern_proto(self: &mut Self, callee: DefId) {
        if callee.node == NODE_NONE {
            return;
        }
        let ca = self.p().module_ast_const(callee.module);
        let fd = ca.at_const(callee.node);
        if fd.kind != NodeKind::NODE_FUNCTION {
            return;
        }
        if !ca.ext(callee.node).function.is_extern() {
            return;
        }
        if self.ext_backs(&skey_mix(0, callee.module as u64 << 32 | callee.node as u64)) {
            // The extern block's header ships the real prototype.
            return;
        }
        let mut sym = String::new();
        if !self.mg.fn_sym(callee.module, callee.node, DefId { module: 0, node: NODE_NONE }, &mut sym) || self.mg.c_lib_declared(
            &sym,
        ) && !sym.as_str().ends_with("_np") || sym.as_str().starts_with("__sc_") {
            // A header the emitted C includes declares it: a C library name, or an entry point of the
            // runtime (`__sc_panic_str`), which `super_rt.h` or the runtime module's prototypes declare.
            // Another reserved name (glibc's `__libc_malloc`) has no header and takes the prototype, and
            // so do a BSD or GNU addition (`arc4random_buf`) and a non-portable `_np` call, which the
            // build's strict POSIX level hides.
            return;
        }
        let h = fnv(&sym);
        if self.extern_seen.contains(&(h ^ RT_DEFINED_KEY)) {
            return;
        }
        let fresh = !self.extern_seen.contains(&h);
        if fresh && sym.as_str().starts_with("sc_") && rth::rt_defines(&sym) {
            // `super_rt.h` defines it inline: a second declaration would make each unit's copy external.
            self.extern_seen.insert(h ^ RT_DEFINED_KEY);
            return;
        }
        if !fresh && !(self.mg.rec_on && self.mg.rec_dup_once(h ^ 9)) {
            return;
        }
        if fresh {
            self.extern_seen.insert(h);
        }
        let cm = callee.module;
        let mut pr = String::from_str("extern ");
        let rets = ca.ext(callee.node).function.returns;
        let rty = if rets.len == 0 {
            Ast::builtin(BuiltinType::BT_VOID)
        } else {
            ca.type_of(ca.list(rets)[0])
        };
        let mut pok = rets.len <= 1 && rty != TYPE_NONE && self.ret_c(cm, rty, "", &mut pr);
        let rdecl = pr.len() + 1;
        if pok {
            pr.push_str(" ");
            pr.push_string(&sym);
            pr.push_str("(");
            let np = ca.ext(callee.node).function.params.len;
            for i in 0..np {
                if i != 0 {
                    pr.push_str(", ");
                }
                let pid = ca.list(ca.ext(callee.node).function.params)[i as usize];
                let pty = ca.type_of(ca.at_const(pid).as_data.parameter.ty);
                if pty == TYPE_NONE {
                    pok = false;
                    break;
                }
                if !self.param_c(cm, pty, "", &mut pr) {
                    pok = false;
                    break;
                }
            }
            if ca.ext(callee.node).function.is_variadic() {
                pr.push_str(", ...");
            }
            if np == 0 && !ca.ext(callee.node).function.is_variadic() {
                pr.push_str("void");
            }
            pr.push_str(")");
            pok = pok && self.fn_decl(cm, rty, 7, rdecl, &mut pr);
            pr.push_str(";\n");
        }
        if pok {
            if self.mg.rec_on {
                let mut ev = mbe::RecEv::blank(mbe::RK_EXT);
                ev.h = h;
                ev.s1 = pr.clone();
                self.mg.rec.push(ev);
            }
            if fresh {
                self.extern_protos.push_string(&pr);
                if self.sh_on {
                    self.sh_ext_k.push(h);
                    self.sh_ext_e.push(self.extern_protos.len() as u32);
                }
            }
        }
    }

    // Record a destructor use: derived `__free__d` symbols join the glue worklist; user `free`
    // methods on instances join the demand queue (their bodies emit like any method instance).
    pub(package) fn note_free(self: &mut Self, rm: ModuleId, rt: TypeId, sym: str) {
        let h = fnv(sym);
        let fresh = !self.glue_seen.contains(&h);
        if !fresh && !self.mg.rec_on {
            return;
        }
        if fresh {
            self.glue_seen.insert(h);
        }
        let n = sym.len();
        if n > 9 && sym.slice(n - 9, n) == "__free__d" {
            // The recorded type may still name generics: keep the ACTIVE env for emission.
            let ge = GlueEnv { subs: mbe::subs_copy(&self.mg.subs) };
            if self.mg.rec_on && self.mg.rec_dup_once(h ^ 7) {
                let mut ev = mbe::RecEv::blank(mbe::RK_GLUE);
                ev.h = h;
                ev.a = rm;
                ev.d = rt;
                ev.s1 = String::from_str(sym);
                ev.subs = mbe::subs_copy(&ge.subs);
                self.mg.rec.push(ev);
            }
            if fresh {
                self.glue_envs.push(ge);
                self.glue.push(
                    StatRef {
                        em: rm,
                        def: DefId { module: 0, node: NODE_NONE },
                        sym: String::from_str(sym),
                        ty: rt,
                        args: Vector::<mbe::MSub>::new(),
                    },
                );
                if self.sh_on {
                    self.sh_glue_k.push(h);
                    self.sh_glue_v.push(self.glue.len() as u32);
                }
            }
            return;
        }
        // A user free method: demand its instance body when the receiver is generic.
        let a = self.p().module_ast_const(rm);
        let y = *a.type_at(rt);
        if y.kind != TypeKind::TYPE_INSTANCE {
            // Concrete frees are seeds already.
            return;
        }
        let it = *a.instance(y.as_data.inst);
        let da = self.p().module_ast_const(it.module);
        let mut ext = NODE_NONE;
        let mid = self.mg.free_method(it.module, it.decl, &mut ext);
        if mid == NODE_NONE || da.ext(mid).function.body == NODE_NONE {
            return;
        }
        let mut snap = mbe::subs_copy(&self.mg.subs);
        self.bind_recv(&mut snap, it.module, ext, rm, &it);
        let mut sfx = String::new();
        // `sym` spelled the context's edges; the key spells every argument (a trailing Global too).
        let ok = self.mg.args_m(rm, &it, it.n, &mut sfx);
        if ok {
            let d9 = Demand {
                def: DefId { module: it.module, node: mid },
                sym: String::from_str(sym),
                subs: snap,
                sfx: sfx,
            };
            self.rec_demand(&d9, h, 2);
            if fresh {
                self.demand.push(d9);
            }
        }
    }

    // Does the user `free` of resolved type `(rm, rt)` apply to it? An instance whose `free`
    // extend bounds a parameter with `Free` is covered only when that argument owns memory;
    // an uncovered instance drops through the derived glue, which frees its owning members.
    pub(package) fn user_free_covers(self: &mut Self, rm: ModuleId, rt: TypeId) bool {
        let y = *self.p().module_ast_const(rm).type_at(rt);
        if y.kind != TypeKind::TYPE_INSTANCE {
            return true;
        }
        let it = *self.p().module_ast_const(rm).instance(y.as_data.inst);
        let mut ext = NODE_NONE;
        if self.mg.free_method(it.module, it.decl, &mut ext) == NODE_NONE {
            return true;
        }
        let da = self.p().module_ast_const(it.module);
        let gens = da.ext(ext).extend_def.generics;
        let mut k: u32 = 0;
        while k < gens.len && k < it.n as u32 {
            let gid = da.list(gens)[k as usize];
            if self.param_has_free_bound(it.module, gid) && !self.bound_destructible(rm, it.args[k as usize]) {
                return false;
            }
            k += 1;
        }
        return true;
    }

    // Does generic parameter `gp` of module `m` carry a `Free` bound?
    fn param_has_free_bound(self: &Self, m: ModuleId, gp: NodeId) bool {
        let a = self.p().module_ast_const(m);
        let bs = a.ext(gp).generic_param.bounds;
        for i in 0..bs.len {
            let bd = a.resolution_def(a.list(bs)[i as usize]);
            if bd.node == NODE_NONE {
                continue;
            }
            if self.p().is_prelude_item(bd, "Free") {
                return true;
            }
        }
        return false;
    }

    // Does generic parameter `gp` of module `m` carry any interface bound beyond zero-method
    // marker interfaces (`Copy`, `Send`, `Sync`), either on `gp` or in a `where` clause?
    fn param_has_method_bound(self: &Self, m: ModuleId, gp: NodeId) bool {
        if gp == NODE_NONE {
            return true;
        }
        let a = self.p().module_ast_const(m);
        if a.at_const(gp).kind != NodeKind::NODE_GENERIC_PARAM {
            return true;
        }
        let bs = a.ext(gp).generic_param.bounds;
        for i in 0..bs.len {
            let bd = a.resolution_def(a.list(bs)[i as usize]);
            if bd.node == NODE_NONE || !self.p().is_prelude_item(bd, "Copy") && !self.p().is_prelude_item(bd, "Send") && !self.p().is_prelude_item(
                bd,
                "Sync",
            ) {
                return true;
            }
        }
        for w in 0..a.where_bounds.len() {
            let wb = *a.where_bounds.at(w);
            if a.resolution(a.at_const(wb.pred).as_data.where_predicate.ty) == gp {
                let wbs = a.at_const(wb.pred).as_data.where_predicate.bounds;
                for i in 0..wbs.len {
                    let bd = a.resolution_def(a.list(wbs)[i as usize]);
                    if bd.node == NODE_NONE || !self.p().is_prelude_item(bd, "Copy") && !self.p().is_prelude_item(
                        bd,
                        "Send",
                    ) && !self.p().is_prelude_item(bd, "Sync") {
                        return true;
                    }
                }
            }
        }
        return false;
    }

    /// True when resolved type `(rm, rt)` needs a free call when dropped. The walk follows
    /// by-value members only, and a type that embeds itself by value is rejected before emission,
    /// so it terminates with no depth bound. A verdict that reads no substitution (a concrete type
    /// that is not a closure and not a generic declaration named bare) is memoized per
    /// (module, type), so a member type shared by many fields is judged once.
    pub(package) fn is_destructible(self: &mut Self, rm: ModuleId, rt: TypeId) bool {
        let a = self.p().module_ast_const(rm);
        let y = *a.type_at(rt);
        let mut memo = y.kind != TypeKind::TYPE_FUNCTION && a.type_concrete(rt);
        if memo && (y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM) {
            memo = self.p().module_ast_const(y.module).ext(y.as_data.decl).aggregate.generics.len == 0;
        }
        let key = skey_mix(0, rm as u64 << 32 | rt as u64);
        if memo {
            switch self.destr_memo.get(&key) {
                Some(v) => {
                    return *v != 0;
                },
                None => {},
            }
        }
        let r = self.is_destructible_raw(rm, rt, &y);
        if memo {
            self.destr_memo.insert(
                key,
                if r {
                    1u64
                } else {
                    0u64
                },
            );
        }
        return r;
    }

    fn is_destructible_raw(self: &mut Self, rm: ModuleId, rt: TypeId, y: &Ty) bool {
        let a = self.p().module_ast_const(rm);
        if y.kind == TypeKind::TYPE_DYN {
            return y.dyn_owns();
        }
        if y.kind == TypeKind::TYPE_ARRAY {
            // A zero-length array holds no element to free (an unfolded length may hold some).
            return self.mg.arr_len(rm, y) != 0 && self.is_destructible(rm, y.as_data.arr.elem);
        }
        if y.kind == TypeKind::TYPE_FUNCTION {
            // A closure is destructible when any non-mut capture owns memory (mirrors the borrowck
            // owner's rule); a plain function pointer never is.
            let fa = self.p().module_ast_const(y.module);
            let cf = switch fa.closure_fact_ref(y.as_data.decl) {
                Some(cf) => *cf,
                None => {
                    return false;
                },
            };
            let caps = fa.caps_slice(&cf);
            let by_ptr = cf.mut_caps | cf.ref_caps;
            let cn = self.mg.push_closure_subs(rm, y);
            let mut destr = false;
            for i in 0..cf.ncaps {
                if (by_ptr >> i as u64 & 1u64) != 0 {
                    continue;
                }
                let cty = caps[i as usize].ty;
                if cty == TYPE_NONE {
                    continue;
                }
                let mut crm = y.module;
                let mut crt = cty;
                if !self.mg.resolve(y.module, cty, &mut crm, &mut crt) {
                    continue;
                }
                if self.is_destructible(crm, crt) {
                    destr = true;
                    break;
                }
            }
            if cn != 0 {
                self.mg.pop_subs(cn);
            }
            return destr;
        }
        if y.kind != TypeKind::TYPE_STRUCT && y.kind != TypeKind::TYPE_ENUM && y.kind != TypeKind::TYPE_INSTANCE {
            return false;
        }
        let mut ftg = DefId { module: 0, node: NODE_NONE };
        if self.mg.find_method(rm, rt, "free", &mut ftg).node != NODE_NONE && self.user_free_covers(rm, rt) {
            return true;
        }
        let decl = self.agg_decl_res(rm, rt);
        if decl == NODE_NONE {
            return false;
        }
        let am = self.agg_module_res(rm, rt);
        let da = self.p().module_ast_const(am);
        let ms2 = da.ext(decl).aggregate.members;
        // Bind the decl's generics for field resolution when this is an instance.
        let mut nb: usize = 0;
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *a.instance(y.as_data.inst);
            nb = self.mg.push_generics(am, da.ext(decl).aggregate.generics, rm, &it);
        }
        let mut res = false;
        let is_tuple = da.ext_agg(decl).is_tuple;
        for i in 0..ms2.len {
            let fid = da.list(ms2)[i as usize];
            let fk = da.at_const(fid).kind;
            if fk == NodeKind::NODE_FIELD || is_tuple {
                let type_node = if is_tuple {
                    fid
                } else {
                    da.at_const(fid).as_data.field.ty
                };
                let fty = da.type_of(type_node);
                if fty != TYPE_NONE {
                    if self.bound_destructible(am, fty) {
                        res = true;
                        break;
                    }
                }
            } else if fk == NodeKind::NODE_VARIANT {
                let pl = da.at_const(fid).as_data.variant.payload;
                for k in 0..pl.len {
                    let pid = da.list(pl)[k as usize];
                    let pty = da.type_of(pid);
                    if pty != TYPE_NONE {
                        if self.bound_destructible(am, pty) {
                            res = true;
                            break;
                        }
                    }
                }
                if res {
                    break;
                }
            }
        }
        self.mg.pop_subs(nb);
        return res;
    }

    // Whether member type `(m, t)` owns memory, read through the substitution stack: a param's
    // payload is walked under the env its binding was pushed in (Mangler::hide_from).
    fn bound_destructible(self: &mut Self, m: ModuleId, t: TypeId) bool {
        let mut rm = m;
        let mut rt = t;
        let mut env: usize = 0;
        if !self.mg.resolve_env(m, t, &mut rm, &mut rt, &mut env) {
            return false;
        }
        let h0 = self.mg.hide_from(env, rm, rt);
        let r = self.is_destructible(rm, rt);
        self.mg.unhide(h0);
        return r;
    }

    /// Append a statement that frees `lv`, an lvalue of resolved type `(rm, rt)`. C has no array
    /// destructor, so an array frees element by element (a nested array nests the loop).
    fn free_stmt(self: &mut Self, rm: ModuleId, rt: TypeId, lv: &String, depth: u32, out: &mut String) bool {
        if self.p().module_ast_const(rm).type_at(rt).kind == TypeKind::TYPE_ARRAY {
            return self.array_free(rm, rt, lv, depth, out);
        }
        if !self.free_expr(rm, rt, out) {
            return false;
        }
        if self.mg.is_zst(rm, rt) {
            // No C storage exists: the destructor runs on the sentinel.
            out.push_str("(");
            let _ = self.zst_sentinel_ref(rm, rt, out);
            out.push_str(");");
            return true;
        }
        out.push_str("(&");
        out.push_string(lv);
        out.push_str(");");
        return true;
    }

    /// `for (size_t __sc_iN = 0; __sc_iN < len; __sc_iN++) { <free lv[__sc_iN]> }` for array `lv`
    /// of resolved type `(rm, rt)`; `depth` names the index so nested loops do not shadow it.
    fn array_free(self: &mut Self, rm: ModuleId, rt: TypeId, lv: &String, depth: u32, out: &mut String) bool {
        let y = *self.p().module_ast_const(rm).type_at(rt);
        let mut em = rm;
        let mut et = y.as_data.arr.elem;
        if !self.mg.resolve(rm, y.as_data.arr.elem, &mut em, &mut et) {
            return self.fail("drop-array");
        }
        let mut iv = String::from_str("__sc_i");
        iv.push_u64(depth);
        out.push_str("for (size_t ");
        out.push_string(&iv);
        out.push_str(" = 0; ");
        out.push_string(&iv);
        let n = self.mg.arr_len(rm, &y);
        if n < 0 {
            return self.fail("drop-array");
        }
        out.push_str(" < ");
        out.push_u64(n as u64);
        out.push_str("; ");
        out.push_string(&iv);
        out.push_str("++) { ");
        let mut ev = lv.clone();
        ev.push_str("[");
        ev.push_string(&iv);
        ev.push_str("]");
        if !self.free_stmt(em, et, &ev, depth + 1, out) {
            return false;
        }
        out.push_str(" }");
        return true;
    }

    /// Append the C expression that frees resolved type `(rm, rt)` (a callable symbol) and record
    /// the demand/glue the call needs; false when the type is not destructible.
    pub(package) fn free_expr(self: &mut Self, rm: ModuleId, rt: TypeId, out: &mut String) bool {
        let mk = out.len(); // `out` may already hold text: only the symbol appended here is noted
        let yd = *self.p().module_ast_const(rm).type_at(rt);
        if yd.kind == TypeKind::TYPE_DYN {
            // Owned dyn destroys through the stem's guarded inline helper.
            if !self.dyn_request(rm, rt) {
                return false;
            }
            if !self.mg.dyn_stem(rm, &yd, out) {
                return self.fail("dyn-stem");
            }
            out.push_str("__dyn_free");
            return true;
        }
        let user = self.user_free_covers(rm, rt);
        if !self.mg.free_target(rm, rt, user, out) {
            return false;
        }
        self.note_free(rm, rt, out.as_str().slice(mk, out.len()));
        return true;
    }

    /// Emit derived destructor `idx` from the glue worklist into the shared buffer:
    /// `static void <sym>(<T> *const self) { <memberwise frees> }`. Nested destructible fields
    /// enqueue their own glue/demand entries.
    pub(package) fn emit_glue(self: &mut Self, idx: usize) bool {
        // Re-establish the env the entry was recorded under (its type may name generics).
        let gn0 = self.glue_envs.at(idx).subs.len();
        for gi in 0..gn0 {
            let sb0 = *self.glue_envs.at(idx).subs.at(gi);
            self.mg.push_msub(sb0);
        }
        let ok0x = !self.spells(self.glue.at(idx).em) || self.emit_glue_inner(idx);
        if ok0x && self.lir_on(self.glue.at(idx).em) {
            let mut l = replace(&mut self.lir, Option::<Box<lw::Lower>>::None).unwrap();
            let sym = self.glue.at(idx).sym.clone();
            let none: []NodeId = [];
            let _ = l.deref_mut().glue(self, self.glue.at(idx).em, self.glue.at(idx).ty, &sym, "", none);
            self.lir_put(l);
        }
        self.mg.pop_subs(gn0);
        return ok0x;
    }

    fn emit_glue_inner(self: &mut Self, idx: usize) bool {
        let rm = self.glue.at(idx).em;
        let rt = self.glue.at(idx).ty;
        let sym = self.glue.at(idx).sym.clone();
        self.err = "";
        let mut head = String::new();
        let ok0 = self.ty_c(rm, rt, "", &mut head);
        if ok0 {
            // Extern: drop sites in every TU spell this symbol; the instance TU defines it once.
            self.out.push_str("void ");
            self.out.push_string(&sym);
            self.out.push_str("(");
            self.out.push_string(&head);
            self.out.push_str(" *const self) {\n");
        }
        if !ok0 {
            return false;
        }
        {
            let a9 = self.p().module_ast_const(rm);
            let y9 = *a9.type_at(rt);
            if y9.kind == TypeKind::TYPE_FUNCTION {
                return self.emit_closure_glue(rm, &y9);
            }
        }
        let decl = self.agg_decl_res(rm, rt);
        if decl == NODE_NONE {
            self.out.push_str("}\n");
            return true;
        }
        let am = self.agg_module_res(rm, rt);
        let a = self.p().module_ast_const(rm);
        let y = *a.type_at(rt);
        let da = self.p().module_ast_const(am);
        let mut nb: usize = 0;
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *a.instance(y.as_data.inst);
            nb = self.mg.push_generics(am, da.ext(decl).aggregate.generics, rm, &it);
        }
        let ms = da.ext(decl).aggregate.members;
        let is_enum = da.at_const(decl).kind == NodeKind::NODE_ENUM;
        let mut body = String::new();
        let mut ok = true;
        if is_enum {
            if self.p().module_ast_const(am).enum_has_payload(decl) {
                let mut ns = NODE_NONE;
                let mut nn = NODE_NONE;
                let nk = self.mg.niche(am, decl, &mut ns, &mut nn);
                if nk.kind != lay::NK_NONE {
                    body.push_str("  switch (");
                    self.mg.niche_discr(am, decl, ns, nn, nk, "self", true, &mut body);
                    body.push_str(") {\n");
                } else {
                    body.push_str("  switch (self->tag) {\n");
                }
                for i in 0..ms.len {
                    if !ok {
                        break;
                    }
                    let vid = da.list(ms)[i as usize];
                    let vn = da.at_const(vid);
                    if vn.kind != NodeKind::NODE_VARIANT || vn.as_data.variant.payload.len == 0 {
                        continue;
                    }
                    let mut any = String::new();
                    let pl = vn.as_data.variant.payload;
                    for k in 0..pl.len {
                        if !ok {
                            break;
                        }
                        let pid = da.list(pl)[k as usize];
                        let pty = da.type_of(pid);
                        if pty == TYPE_NONE {
                            continue;
                        }
                        let mut prm = am;
                        let mut prt = pty;
                        if !self.mg.resolve(am, pty, &mut prm, &mut prt) || !self.is_destructible(prm, prt) {
                            continue;
                        }
                        let mut lv = String::from_str("self->payload.");
                        self.mg.ident(am, da.at_const(vn.as_data.variant.name).as_data.name.text, &mut lv);
                        if da.at_const(pid).kind == NodeKind::NODE_FIELD {
                            // a struct variant's member carries its field name
                            lv.push_str(".");
                            self.mg.ident(
                                am,
                                da.at_const(da.at_const(pid).as_data.field.name).as_data.name.text,
                                &mut lv,
                            );
                        } else {
                            lv.push_str("._");
                            lv.push_u64(k);
                        }
                        any.push_str("    ");
                        ok = self.free_stmt(prm, prt, &lv, 0, &mut any);
                        any.push_str("\n");
                    }
                    if ok && any.len() != 0 {
                        let mut tag = String::new();
                        self.mg.enum_tag(am, decl, vid, &mut tag);
                        body.push_str("  case ");
                        body.push_string(&tag);
                        body.push_str(":\n");
                        body.push_string(&any);
                        body.push_str("    break;\n");
                    }
                }
                body.push_str("  default: break;\n  }\n");
            }
        } else {
            let is_tuple = da.ext_agg(decl).is_tuple;
            for i in 0..ms.len {
                if !ok {
                    break;
                }
                let fid = da.list(ms)[i as usize];
                // Tuple members are bare type nodes named `_i`; named members are NODE_FIELD.
                if !is_tuple && da.at_const(fid).kind != NodeKind::NODE_FIELD {
                    continue;
                }
                let type_node = if is_tuple {
                    fid
                } else {
                    da.at_const(fid).as_data.field.ty
                };
                let fty = da.type_of(type_node);
                if fty == TYPE_NONE {
                    continue;
                }
                let mut frm = am;
                let mut frt = fty;
                if !self.mg.resolve(am, fty, &mut frm, &mut frt) || !self.is_destructible(frm, frt) {
                    continue;
                }
                let mut lv = String::from_str("self->");
                if is_tuple {
                    lv.push_str("_");
                    lv.push_u64(i);
                } else {
                    self.mg.ident(am, da.at_const(da.at_const(fid).as_data.field.name).as_data.name.text, &mut lv);
                }
                body.push_str("  ");
                ok = self.free_stmt(frm, frt, &lv, 0, &mut body);
                body.push_str("\n");
            }
        }
        self.mg.pop_subs(nb);
        if ok {
            self.out.push_string(&body);
            self.out.push_str("}\n");
        }
        return ok;
    }

    // The derived destructor body for a closure env dropped without ever being called: one free per
    // owning non-mut capture, in declaration order (the same fields, names and erasure rules as the
    // env struct emission). The caller already opened `void <sym>(<env> *const self) {`.
    fn emit_closure_glue(self: &mut Self, rm: ModuleId, y: &Ty) bool {
        let fa = self.p().module_ast_const(y.module);
        let cf = switch fa.closure_fact_ref(y.as_data.decl) {
            Some(cf) => *cf,
            None => {
                return self.fail("closure-glue");
            },
        };
        let caps = fa.caps_slice(&cf);
        let by_ptr = cf.mut_caps | cf.ref_caps;
        let cn = self.mg.push_closure_subs(rm, y);
        let mut body = String::new();
        let mut ok = true;
        for i in 0..cf.ncaps {
            if !ok {
                break;
            }
            if (by_ptr >> i as u64 & 1u64) != 0 {
                continue;
            }
            let cty = caps[i as usize].ty;
            if cty == TYPE_NONE {
                continue;
            }
            let mut crm = y.module;
            let mut crt = cty;
            if !self.mg.resolve(y.module, cty, &mut crm, &mut crt) || !self.is_destructible(crm, crt) {
                continue;
            }
            let csp = caps[i as usize].name;
            if csp.end <= csp.start {
                ok = self.fail("closure-glue-name");
            } else {
                let mut lv = String::from_str("self->");
                self.mg.ident(y.module, csp, &mut lv);
                body.push_str("  ");
                ok = self.free_stmt(crm, crt, &lv, 0, &mut body);
                body.push_str("\n");
            }
        }
        if cn != 0 {
            self.mg.pop_subs(cn);
        }
        if ok {
            self.out.push_string(&body);
            self.out.push_str("}\n");
        }
        return ok;
    }

    // The erased dyn receiver, deref-wrapped through its reference stars.
    // The receiver operand of interface-member call `t` when it is a dyn value, which the call then
    // dispatches through the vtable: the pair's type into `(om, ot)` and the references it sits
    // behind into `stars` (a generic `&T` with T = Box<dyn I> stays a reference in the body).
    // IR_NONE for any other call.
    pub(package) fn dyn_recv_of(
        self: &mut Self,
        b: &ir::CoreBody,
        t: &ir::Terminator,
        om: &mut ModuleId,
        ot: &mut TypeId,
        stars: &mut u32,
    ) ir::OperandId {
        *stars = 0;
        if t.callee.node == NODE_NONE || t.args_len == 0 || self.mg.in_interface(t.callee.module, t.callee.node) == NODE_NONE {
            return ir::IR_NONE;
        }
        let a0 = b.oper_arg(t.args_start as usize);
        let mut om0 = b.module;
        let mut ot0 = b.operand(a0).ty;
        self.rty(b, b.operand(a0).ty, &mut om0, &mut ot0);
        let mut y0 = *self.p().module_ast_const(om0).type_at(ot0);
        let mut n: u32 = 0;
        while (y0.kind == TypeKind::TYPE_REFERENCE || y0.kind == TypeKind::TYPE_POINTER) && n < 4 {
            let mut nm0 = om0;
            let mut nt0 = y0.as_data.elem;
            if !self.mg.resolve(om0, y0.as_data.elem, &mut nm0, &mut nt0) {
                nm0 = om0;
                nt0 = y0.as_data.elem;
            }
            om0 = nm0;
            ot0 = nt0;
            y0 = *self.p().module_ast_const(om0).type_at(ot0);
            n += 1;
        }
        if y0.kind != TypeKind::TYPE_DYN {
            return ir::IR_NONE;
        }
        *om = om0;
        *ot = ot0;
        *stars = n;
        return a0;
    }

    fn emit_dyn_recv(self: &mut Self, b: &ir::CoreBody, dyn_recv: u32, dyn_stars: u32, sink: &mut String) bool {
        if dyn_stars != 0 {
            sink.push_str("(");
            for _s in 0..dyn_stars {
                sink.push_str("*");
            }
        }
        let ok = self.emit_operand(b, dyn_recv, sink);
        if dyn_stars != 0 {
            sink.push_str(")");
        }
        return ok;
    }

    // The side effect of a terminator (a drop's free, a call's statement, an assert's check, a
    // return's value, an unreachable abort) with NO control transfer: the structured driver owns
    // every goto, break, continue, and fall-through. GOTO and SWITCH carry no effect here.
    fn emit_term_effect(self: &mut Self, o: &mut String, b: &ir::CoreBody, bi: u32) bool {
        let t = &b.block(bi).term;
        if t.kind == ir::TM_GOTO {
            return true;
        }
        if t.kind == ir::TM_DROP {
            // Scalar drops are pure control flow; a dyn value frees through its vtable; other
            // destructible values need the declaration plan's free glue and stay unfrozen.
            if !*self.sx_drop.at(bi as usize) {
                return true;
            }
            let pl = b.place(t.a);
            let mut rm = b.module;
            let mut rt = pl.ty;
            self.rty(b, pl.ty, &mut rm, &mut rt);
            let y = *self.p().module_ast_const(rm).type_at(rt);
            if y.kind == TypeKind::TYPE_DYN {
                let mut pv = self.sget();
                let ok = self.emit_place(b, t.a, &mut pv);
                if ok {
                    CEmit::open_drop_guard(o, t);
                    o.push_string(&pv);
                    o.push_str(".vt->__free(");
                    o.push_string(&pv);
                    o.push_str(".data);");
                    o.push_str(mbe::if_s(t.args_len == 1, " }", ""));
                    o.push_str("\n");
                }
                self.sput(pv);
                return ok;
            }
            if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE {
                // An explicit `.free()` THROUGH a pointer (Box's payload drop): the pointee frees
                // by the pointer VALUE; scheduled drops never produce pointer places (borrows).
                let mut em9 = rm;
                let mut et9 = y.as_data.elem;
                if self.mg.resolve(rm, y.as_data.elem, &mut em9, &mut et9) && self.is_destructible(em9, et9) {
                    if self.p().module_ast_const(em9).type_at(et9).kind == TypeKind::TYPE_ARRAY {
                        // A pointed-to array has no free symbol: its elements free in a loop.
                        let mut pv = self.sget();
                        let mut ok = self.emit_place(b, t.a, &mut pv);
                        if ok {
                            let mut lv = String::from_str("(*");
                            lv.push_string(&pv);
                            lv.push_str(")");
                            if self.mg.ptr_wraps(em9, et9) {
                                lv.push_str(".e"); // the pointer names the array's wrapper struct
                            }
                            CEmit::open_drop_guard(o, t);
                            ok = self.array_free(em9, et9, &lv, 0, o);
                            o.push_str(mbe::if_s(t.args_len == 1, " }", ""));
                            o.push_str("\n");
                        }
                        self.sput(pv);
                        return ok;
                    }
                    CEmit::open_drop_guard(o, t);
                    if !self.free_expr(em9, et9, o) {
                        return self.fail("drop-ptr");
                    }
                    o.push_str("(");
                    let ok9 = self.emit_place(b, t.a, o);
                    o.push_str(");");
                    o.push_str(mbe::if_s(t.args_len == 1, " }", ""));
                    o.push_str("\n");
                    return ok9;
                }
            }
            if y.kind == TypeKind::TYPE_FUNCTION && !self.is_destructible(rm, rt) {
                // A called closure freed its captures in its own body (the call is a move, so no
                // drop survives it); a plain fn pointer owns nothing. Only a closure dropped
                // UNCALLED with owning captures falls through to the env-glue free below.
                return true;
            }
            if y.kind == TypeKind::TYPE_ARRAY {
                let mut pv = self.sget();
                let mut ok = self.emit_place(b, t.a, &mut pv);
                if ok {
                    CEmit::open_drop_guard(o, t);
                    ok = self.array_free(rm, rt, &pv, 0, o);
                    o.push_str(mbe::if_s(t.args_len == 1, " }", ""));
                    o.push_str("\n");
                }
                self.sput(pv);
                return ok;
            }
            if y.kind != TypeKind::TYPE_BUILTIN && y.kind != TypeKind::TYPE_POINTER && y.kind != TypeKind::TYPE_REFERENCE {
                let mut fs = self.sget();
                let user = self.user_free_covers(rm, rt);
                if !self.mg.free_target(rm, rt, user, &mut fs) {
                    self.sput(fs);
                    return self.fail("drop");
                }
                if self.collect_demand {
                    self.note_free(rm, rt, &fs);
                }
                let mut pv = self.sget();
                let zdrop = self.mg.is_zst(rm, rt);
                let ok = if zdrop {
                    // No storage exists for the dropped value: its destructor runs on the sentinel.
                    self.zst_sentinel_ref(rm, rt, &mut pv)
                } else {
                    self.emit_place(b, t.a, &mut pv)
                };
                if ok {
                    CEmit::open_drop_guard(o, t);
                    o.push_string(&fs);
                    o.push_str(mbe::if_s(zdrop, "(", "(&"));
                    o.push_string(&pv);
                    o.push_str(");");
                    o.push_str(mbe::if_s(t.args_len == 1, " }", ""));
                    o.push_str("\n");
                }
                self.sput(fs);
                self.sput(pv);
                return ok;
            }
            return true;
        }
        if t.kind == ir::TM_RETURN {
            if t.args_len == ir::RET_CANCEL {
                // A cancellation return: this frame's defers and drops already ran, and every caller
                // on the path is itself unwinding, so the value is never read: spell a zero of the
                // return type rather than the (never-assigned) return slot.
                if self.noret {
                    // A noreturn frame has nothing to unwind to.
                    o.push_str("  abort();\n");
                } else if b.returns == 1 && self.arr_ret {
                    o.push_str("  return (");
                    o.push_string(&self.mret);
                    o.push_str("){0};\n");
                } else if b.returns == 1 && !self.erased(b, b.local(0).ty) {
                    let k = self.c128_of(b, b.local(0).ty);
                    o.push_str(
                        mbe::if_s(
                            k == 0,
                            "  return (",
                            mbe::if_s(k == 1, "  return SC_C128_IN_S((", "  return SC_C128_IN_U(("),
                        ),
                    );
                    if !self.ty_c(b.module, b.local(0).ty, "", o) {
                        return false;
                    }
                    o.push_str("){");
                    o.push_str("0");
                    o.push_str(mbe::if_s(k == 0, "};\n", "});\n"));
                } else if b.returns > 1 {
                    let rz9 = self.stored_returns(b);
                    if rz9 == 0 {
                        o.push_str("  return;\n");
                    } else {
                        o.push_str("  return (");
                        o.push_string(&self.mret);
                        o.push_str("){0};\n");
                    }
                } else {
                    o.push_str("  return;\n");
                }
                return true;
            }
            if b.returns == 1 && self.arr_ret {
                o.push_str("  { ");
                o.push_string(&self.mret);
                o.push_str(" __ar; memcpy(__ar._a, _0, sizeof(__ar._a)); return __ar; }\n");
            } else if b.returns == 1 {
                // A declared `void` return counts as one UNIT slot: no value to spell.
                if self.erased(b, b.local(0).ty) {
                    o.push_str("  return;\n");
                } else {
                    // A 128-bit integer returns as C's `__int128` (`Mangler::ret_ctype`).
                    let k = self.c128_of(b, b.local(0).ty);
                    o.push_str(
                        mbe::if_s(
                            k == 0,
                            "  return _0;\n",
                            mbe::if_s(k == 1, "  return SC_C128_IN_S(_0);\n", "  return SC_C128_IN_U(_0);\n"),
                        ),
                    );
                }
            } else if b.returns > 1 {
                // Zero-sized results have no carrier member (an all-erased pack returned void).
                let rmat9 = self.stored_returns(b);
                if rmat9 == 0 {
                    o.push_str("  return;\n");
                    return true;
                }
                let mut has_arr = false;
                for r in 0..b.returns {
                    has_arr = has_arr || !self.erased(b, b.local(r).ty) && self.arr_n(b, b.local(r).ty) >= 0;
                }
                if has_arr {
                    // C initializes no array member from an array: the carrier is filled member by
                    // member, an array member by copy.
                    o.push_str("  { ");
                    o.push_string(&self.mret);
                    o.push_str(" __ar;");
                    for r in 0..b.returns {
                        if self.erased(b, b.local(r).ty) {
                            continue;
                        }
                        if self.arr_n(b, b.local(r).ty) >= 0 {
                            o.push_str(" memcpy(__ar._");
                            o.push_u64(r);
                            o.push_str(", _");
                            o.push_u64(r);
                            o.push_str(", sizeof(__ar._");
                            o.push_u64(r);
                            o.push_str("));");
                            continue;
                        }
                        o.push_str(" __ar._");
                        o.push_u64(r);
                        o.push_str(" = ");
                        if *self.sx_inline.at(r as usize) != ir::IR_NONE {
                            if !self.emit_rvalue(b, *self.sx_inline.at(r as usize), o) {
                                return false;
                            }
                        } else {
                            o.push_str("_");
                            o.push_u64(r);
                        }
                        o.push_str(";");
                    }
                    o.push_str(" return __ar; }\n");
                    return true;
                }
                o.push_str("  return (");
                o.push_string(&self.mret);
                o.push_str("){ ");
                let mut re9: u32 = 0;
                for r in 0..b.returns {
                    if self.erased(b, b.local(r).ty) {
                        continue;
                    }
                    if re9 != 0 {
                        o.push_str(", ");
                    }
                    re9 += 1;
                    o.push_str("._");
                    o.push_u64(r);
                    o.push_str(" = ");
                    if *self.sx_inline.at(r as usize) != ir::IR_NONE {
                        if !self.emit_rvalue(b, *self.sx_inline.at(r as usize), o) {
                            return false;
                        }
                    } else {
                        o.push_str("_");
                        o.push_u64(r);
                    }
                }
                o.push_str(" };\n");
            } else if self.noret {
                // A noreturn fn's fall-off edge must not return.
                o.push_str("  abort();\n");
            } else {
                o.push_str("  return;\n");
            }
            return true;
        }
        if t.kind == ir::TM_UNREACHABLE {
            o.push_str("  abort();\n");
            return true;
        }
        if t.kind == ir::TM_ASSERT {
            if t.proved == ir::CP_ASSUME || self.assert_holds_const(b, t) {
                return true;
            }
            let src = self.p().modules.at(b.module as usize).source.as_str();
            let file = self.p().assert_file(b.module as usize);
            let line = self.src_line(b.module, t.span.start);
            let mut handled = false;
            if !self.emit_forwarded_assert(o, b, t, line, &mut handled) {
                return false;
            }
            if handled {
                return true;
            }
            o.push_str("  if (");
            let mut ok = self.emit_cond_negated(b, t.a, o);
            if !ok {
                return false;
            }
            o.push_str(") { ");
            if t.args_len == 4 {
                // The assert_eq/ne expression spellings ride as CK_STR constants [2] and [3].
                let lsp = b.constant(b.operand(b.oper_arg((t.args_start + 2) as usize)).data);
                let rsp = b.constant(b.operand(b.oper_arg((t.args_start + 3) as usize)).data);
                o.push_str("fprintf(stderr, \"assertion failed: `");
                if t.sw_len == 4 || t.sw_len == 5 {
                    o.push_str("allocs(");
                    push_assert_src(src.slice(lsp.raw.start as usize, lsp.raw.end as usize), ESC_FMT, o);
                    if t.sw_len == 4 {
                        o.push_str(") <= 0");
                    } else {
                        o.push_str(") <= ");
                        push_assert_src(src.slice(rsp.raw.start as usize, rsp.raw.end as usize), ESC_FMT, o);
                    }
                } else {
                    push_assert_src(src.slice(lsp.raw.start as usize, lsp.raw.end as usize), ESC_FMT, o);
                    if t.sw_len == 2 {
                        o.push_str(" == ");
                    } else {
                        o.push_str(" != ");
                    }
                    push_assert_src(src.slice(rsp.raw.start as usize, rsp.raw.end as usize), ESC_FMT, o);
                }
                o.push_str("`\\n\"); ");
                ok = self.assert_value_line(o, b, "left: ", b.oper_arg(t.args_start as usize)) && self.assert_value_line(
                    o,
                    b,
                    "right:",
                    b.oper_arg((t.args_start + 1) as usize),
                );
                if !ok {
                    return false;
                }
            } else {
                // One call of the runtime's cold failure path: the caller keeps no printing code.
                let msg = t.args_len == 1;
                if msg {
                    self.mg.need_name(fnv("str"), true);
                    o.push_str("const str __scm = ");
                    if !self.emit_operand(b, b.oper_arg(t.args_start as usize), o) {
                        return false;
                    }
                    o.push_str("; ");
                }
                // `__sc_assert_fail(head, message bytes, length, tail)`: the message sits between the two.
                o.push_str("__sc_assert_fail(\"assertion failed: `");
                push_assert_src(src.slice(t.span.start as usize, t.span.end as usize), ESC_TEXT, o);
                o.push_str(mbe::if_s(msg, "`: \", __scm.ptr, __scm.len, \"", "`\", 0, 0, \""));
                o.push_str("\\n  at ");
                push_fmt_escaped(file, false, o);
                o.push_str(":");
                o.push_u64(line);
                o.push_str("\\n\"); }\n");
                return true;
            }
            o.push_str("fprintf(stderr, \"  at ");
            push_fmt_escaped(file, true, o);
            o.push_str(":");
            o.push_u64(line);
            o.push_str("\\n\"); fflush(NULL); abort(); }\n");
            return true;
        }
        if t.kind == ir::TM_SWITCH {
            return true;
        }
        if t.kind == ir::TM_CALL {
            // An interface-member call whose receiver is a dyn value dispatches through the
            // vtable: no symbol, no call-site prototype. A receiver operand may carry the pair
            // behind references (a generic `&T` with T = Box<dyn I> stays a reference in the
            // body): peel to the pair and spell one `*` per level at the dispatch site.
            let mut dyn_stars: u32 = 0;
            let mut om0 = b.module;
            let mut ot0 = TYPE_NONE;
            let dyn_recv = self.dyn_recv_of(b, t, &mut om0, &mut ot0, &mut dyn_stars);
            if dyn_recv != ir::IR_NONE && !self.dyn_request(om0, ot0) {
                return false;
            }
            if dyn_recv == ir::IR_NONE && t.proved == ir::CP_BOUNDS && t.callee.node != NODE_NONE {
                let pr = self.emit_proved_bounds_call(b, t, o);
                if pr == 1 {
                    return true;
                }
                if pr == 2 {
                    return false;
                }
            }
            if self.collect_demand && dyn_recv == ir::IR_NONE {
                self.collect_extern_proto(t.callee);
            }
            // a forwarded destination: this call spells `f(..)` at its single read instead of storing
            // to a temporary, so it emits nothing here and builds the expression into sx_call_str.
            let mut fwd_r = ir::IR_NONE;
            if t.dests_len == 1 && b.place(b.dest_arg(t.dests_start as usize)).proj_len == 0 {
                let rb = b.place(b.dest_arg(t.dests_start as usize)).base;
                if *self.sx_call_fwd.at(rb as usize) {
                    fwd_r = rb;
                    // The result is used in place: C needs its complete type at the call.
                    self.mg.need_ty(b.module, b.local(rb).ty);
                }
            }
            // Destination analysis up front (no text): the common call then spells straight into
            // the output buffer, and only stashed/sliced/decl-fused forms build a side line.
            let mut want = false;
            let mut arrdst = false; // fixed-array dest: `{ <carrier> __ar = f(..); memcpy(dst, __ar._a, ..); }`
            let mut arrty = self.sget(); // that carrier (`Mangler::ret_pack`)
            let mut fuse_sub = false;
            let mut droot: u32 = 0;
            if t.dests_len == 1 && fwd_r == ir::IR_NONE {
                let dp = b.dest_arg(t.dests_start as usize);
                let dty = b.place(dp).ty;
                want = !self.erased(b, dty);
                if dty == TYPE_NONE && t.callee.node != NODE_NONE {
                    // Untyped dest: the callee's declared return count decides, and results that
                    // are all zero-sized have no storage.
                    let ca9 = self.p().module_ast_const(t.callee.module);
                    let fd9 = ca9.at_const(t.callee.node);
                    want = fd9.kind == NodeKind::NODE_FUNCTION && ca9.ext(t.callee.node).function.returns.len != 0 && !self.pack_void(
                        b,
                        b.place(dp).base,
                    );
                } else if dty == TYPE_NONE && t.a != ir::IR_NONE {
                    // A function value's several results: its result pack.
                    let mut pk9 = self.sget();
                    want = self.mg.fn_ret_pack(b.module, b.operand(t.a).ty, &mut pk9) && !self.pack_void(
                        b,
                        b.place(dp).base,
                    );
                    self.sput(pk9);
                }
                if want && dty != TYPE_NONE && self.arr_n(b, dty) > 0 {
                    let mut rtys = Vector::<TypeId>::new();
                    rtys.push(dty);
                    arrdst = self.mg.ret_pack(b.module, &rtys, &mut arrty);
                }
                if want && !arrdst {
                    let pl = b.place(dp);
                    droot = *self.sx_coal.at(pl.base as usize);
                    fuse_sub = pl.proj_len == 0 && *self.sx_fuse.at(droot as usize) && !*self.sx_declared.at(
                        droot as usize,
                    );
                }
            }
            let plain = fwd_r == ir::IR_NONE && !arrdst && !fuse_sub;
            let mut line = self.sget();
            let mut dplace = self.sget();
            let mut ok = true;
            {
                let sink: &mut String = if plain {
                    &mut *o
                } else {
                    &mut line
                };
                if plain {
                    sink.push_str("  ");
                }
                if t.dests_len == 1 && fwd_r == ir::IR_NONE {
                    let dp = b.dest_arg(t.dests_start as usize);
                    if want && arrdst {
                        ok = self.emit_place(b, dp, &mut dplace);
                    } else if want {
                        if fuse_sub {
                            let mut lhs = self.sget();
                            ok = self.emit_place(b, dp, &mut lhs);
                            if ok {
                                let mut decl = self.sget();
                                let lty = b.local(droot).ty;
                                if lty == TYPE_NONE {
                                    ok = self.untyped_ret_struct(b, droot, &mut decl);
                                    if ok {
                                        decl.push_str(" ");
                                        decl.push_string(&lhs);
                                    }
                                } else {
                                    ok = self.ty_c(b.module, lty, &lhs, &mut decl);
                                }
                                if ok {
                                    self.sx_declared.set(droot as usize, true);
                                    sink.push_string(&decl);
                                }
                                self.sput(decl);
                            }
                            self.sput(lhs);
                        } else {
                            ok = self.emit_place(b, dp, sink);
                        }
                        sink.push_str(" = ");
                    }
                }
                // a capturing closure value calls its hoisted function with the env first; a dyn fn
                // value dispatches through its vtable's `call` slot.
                let mut env_first = false;
                let mut dyn_val = false;
                // A direct call of a split definition: the end of the callee's symbol, and the bounds
                // of each `[]mut T` argument's spelling in `sink` (see `split_abi`).
                let mut split = false;
                let mut sym_end: usize = 0;
                let mut views = Vector::<usize>::new();
                // A 128-bit integer result, which every C signature gives as C's `__int128`
                // (`Mangler::ret_ctype`): its limbs; the call closes its own parenthesis, and the
                // statement's closes the conversion's.
                let mut c128: u8 = 0;
                if ok && t.dests_len == 1 {
                    let dty = b.place(b.dest_arg(t.dests_start as usize)).ty;
                    c128 = self.c128_of(b, dty);
                    if c128 != 0 {
                        sink.push_str("SC_C128_OUT(");
                        ok = self.ty_c(b.module, dty, "", sink);
                        sink.push_str(", ");
                    }
                }
                if ok && t.callee.node == NODE_NONE {
                    let cop = b.operand(t.a);
                    let mut cmV = b.module;
                    let mut ctV = cop.ty;
                    let mut envV: usize = 0;
                    if !self.mg.resolve_env(b.module, cop.ty, &mut cmV, &mut ctV, &mut envV) {
                        cmV = b.module;
                        ctV = cop.ty;
                        envV = self.mg.subs.len();
                    }
                    let cy = *self.p().module_ast_const(cmV).type_at(ctV);
                    if cy.kind == TypeKind::TYPE_DYN {
                        ok = self.dyn_request(cmV, ctV);
                        if ok {
                            ok = self.emit_operand(b, t.a, sink);
                        }
                        sink.push_str(".vt->call");
                        dyn_val = true;
                    } else if cy.kind == TypeKind::TYPE_FUNCTION {
                        if let Some(cf) = self.p().module_ast_const(cy.module).closure_fact_ref(cy.as_data.decl) {
                            if cf.ncaps != 0 {
                                let h0 = self.mg.hide_from(envV, cmV, ctV);
                                ok = self.mg.closure_sym_ty(cmV, &cy, sink);
                                self.mg.unhide(h0);
                                env_first = true;
                            }
                        }
                    }
                    if ok && !env_first && !dyn_val {
                        ok = self.emit_operand(b, t.a, sink);
                    }
                } else if ok && dyn_recv != ir::IR_NONE {
                    ok = self.emit_dyn_recv(b, dyn_recv, dyn_stars, sink);
                    sink.push_str(".vt->");
                    let ca0 = self.p().module_ast_const(t.callee.module);
                    let mname = ca0.at_const(ca0.ext_name(t.callee.node)).as_data.name.text;
                    if self.p().modules.at(t.callee.module as usize).source.as_str().slice(
                        mname.start as usize,
                        mname.end as usize,
                    ) == "free" {
                        // `Free::free` through a dyn value is its drop glue: the `__free` slot.
                        sink.push_str("__free");
                    } else {
                        self.mg.ident(t.callee.module, mname, sink);
                    }
                } else if ok && self.counted_call(b, t) {
                    sink.push_str("(uint32_t)"); // the comparison wrote the count
                } else if ok {
                    if t.dests_len == 1 && self.extern_fn(t.callee) && self.wrap_ptr(
                        b,
                        b.place(b.dest_arg(t.dests_start as usize)).ty,
                    ) {
                        // C declares the result a pointer to the array itself: convert the value.
                        sink.push_str("(void *)");
                    }
                    ok = self.term_callee_sym(b, t, true, sink);
                    sym_end = sink.len();
                    split = ok && self.split_callee(t.callee);
                }
                if ok {
                    sink.push_str("(");
                    let mut na9: u32 = 0; // arguments spelled (zero-sized ones take no slot)
                    if env_first {
                        sink.push_str("&");
                        ok = self.emit_operand(b, t.a, sink);
                        na9 += 1;
                    }
                    if dyn_val {
                        ok = self.emit_operand(b, t.a, sink);
                        sink.push_str(".data");
                        na9 += 1;
                    }
                    for i in 0..t.args_len {
                        if !ok {
                            break;
                        }
                        if dyn_recv != ir::IR_NONE && i == 0 {
                            // The erased receiver: its data pointer takes the self slot.
                            ok = self.emit_dyn_recv(b, dyn_recv, dyn_stars, sink);
                            sink.push_str(".data");
                            na9 += 1;
                            continue;
                        }
                        let opid2 = b.oper_arg((t.args_start + i) as usize);
                        if self.arg_slot_erased(b, t.callee, i, opid2) {
                            // Zero-sized by-value argument: no C slot (operands are pure).
                            continue;
                        }
                        if na9 != 0 {
                            sink.push_str(", ");
                        }
                        na9 += 1;
                        let view = split && self.split_arg(b, t.callee, i, opid2);
                        let a0 = sink.len();
                        let f0 = self.fwd_spelled;
                        ok = self.emit_call_arg(b, t.callee, i, opid2, sink);
                        if view {
                            // A forwarded call spelled twice would run twice: call the struct entry.
                            split = self.fwd_spelled == f0;
                            views.push(a0);
                            views.push(sink.len());
                        }
                    }
                    if ok && split && views.len() != 0 {
                        split_views(sink, &views);
                        sink.insert_str(sym_end, "__r");
                    }
                    if c128 != 0 {
                        sink.push_str(")");
                    }
                }
            }
            if ok && fwd_r != ir::IR_NONE {
                // `line` is `f(args` (no destination, no closing paren): close it and stash it for the
                // single read to spell. The call itself emits nothing here.
                line.push_str(")");
                let off = self.sx_cs_pool.len() as u32;
                self.sx_cs_pool.push_string(&line);
                let root = *self.sx_coal.at(fwd_r as usize);
                if root != fwd_r {
                    self.sx_cs_off.set(root as usize, off);
                    self.sx_cs_len.set(root as usize, line.len() as u32);
                }
                self.sx_cs_off.set(fwd_r as usize, off);
                self.sx_cs_len.set(fwd_r as usize, line.len() as u32);
            } else if ok && arrdst {
                o.push_str("  { ");
                o.push_string(&arrty);
                o.push_str(" __ar = ");
                o.push_string(&line);
                o.push_str("); memcpy(");
                o.push_string(&dplace);
                o.push_str(", __ar._a, sizeof(__ar._a)); }\n");
            } else if ok && plain {
                o.push_str(");\n");
            } else if ok {
                o.push_str("  ");
                o.push_string(&line);
                o.push_str(");\n");
            }
            self.sput(line);
            self.sput(dplace);
            self.sput(arrty);
            return ok;
        }
        return self.fail("terminator");
    }

    // Emit a prover-verified std container bounds/range/slice/set `TM_CALL` directly as unchecked C
    // pointer arithmetic / slice construction (zero bounds-check branch). Returns 0 to fall back to
    // the normal call, 1 when emitted, 2 on error.
    fn emit_proved_bounds_call(self: &mut Self, b: &ir::CoreBody, t: &ir::Terminator, o: &mut String) u8 {
        let sbk = inl::std_bounds_kind(self.p(), t.callee, t.args_len);
        if sbk == ir::SBK_NONE {
            return 0;
        }
        let op0 = b.oper_arg(t.args_start as usize);
        let aty0 = b.operand(op0).ty;
        if aty0 != TYPE_NONE {
            let mut rm0 = b.module;
            let mut rt0 = TYPE_NONE;
            if self.mg.resolve(b.module, aty0, &mut rm0, &mut rt0) {
                let y0 = *self.p().module_ast_const(rm0).type_at(rt0);
                if y0.kind == TypeKind::TYPE_REFERENCE || y0.kind == TypeKind::TYPE_POINTER {
                    self.mg.need_ty(rm0, y0.as_data.elem);
                } else {
                    self.mg.need_ty(rm0, rt0);
                }
            }
        }
        if sbk == ir::SBK_ARR_ELEM_PTR || sbk == ir::SBK_ARR_RANGE_SLICE || sbk == ir::SBK_ARR_SET {
            // Erased zero-sized array has no `.data` field in C: fall back.
            let mut rm0 = b.module;
            let mut rt0 = TYPE_NONE;
            if aty0 != TYPE_NONE && self.mg.resolve(b.module, aty0, &mut rm0, &mut rt0) {
                let y0 = *self.p().module_ast_const(rm0).type_at(rt0);
                let arr_t = if y0.kind == TypeKind::TYPE_REFERENCE || y0.kind == TypeKind::TYPE_POINTER {
                    y0.as_data.elem
                } else {
                    rt0
                };
                if self.mg.is_zst(rm0, arr_t) {
                    return 0;
                }
            }
        }
        if sbk == ir::SBK_ELEM_SET || sbk == ir::SBK_SLICE_SET || sbk == ir::SBK_ARR_SET {
            let op1 = b.oper_arg((t.args_start + 1) as usize);
            let op2 = b.oper_arg((t.args_start + 2) as usize);
            let aty2 = b.operand(op2).ty;
            let mut em = b.module;
            let mut et = TYPE_NONE;
            if aty2 == TYPE_NONE || !self.mg.resolve(b.module, aty2, &mut em, &mut et) {
                return 0;
            }
            if self.is_destructible(em, et) || self.erased(b, aty2) || self.arr_n(b, aty2) > 0 {
                return 0;
            }
            let mut recv = self.sget();
            let mut idx = self.sget();
            let mut val = self.sget();
            let ok = self.emit_call_arg(b, t.callee, 0, op0, &mut recv) && self.emit_call_arg(
                b,
                t.callee,
                1,
                op1,
                &mut idx,
            ) && self.emit_call_arg_v(b, t.callee, 2, op2, &mut val);
            if ok {
                o.push_str("  (");
                o.push_string(&recv);
                if sbk == ir::SBK_SLICE_SET {
                    o.push_str(").ptr[");
                } else if sbk == ir::SBK_ARR_SET {
                    o.push_str(")->data[");
                } else {
                    o.push_str(")->ptr[");
                }
                o.push_string(&idx);
                o.push_str("] = ");
                o.push_string(&val);
                o.push_str(";\n");
            }
            self.sput(recv);
            self.sput(idx);
            self.sput(val);
            return if ok {
                1u8
            } else {
                2u8
            };
        }
        if t.dests_len != 1 {
            return 0;
        }
        let dp = b.dest_arg(t.dests_start as usize);
        let dty = b.place(dp).ty;
        if dty == TYPE_NONE || self.erased(b, dty) || self.arr_n(b, dty) > 0 {
            return 0;
        }
        self.mg.need_ty(b.module, dty);
        let pl = b.place(dp);
        let droot = *self.sx_coal.at(pl.base as usize);
        let fuse_sub = pl.proj_len == 0 && *self.sx_fuse.at(droot as usize) && !*self.sx_declared.at(droot as usize);
        let mut lhs = self.sget();
        let mut ok = self.emit_place(b, dp, &mut lhs);
        if !ok {
            self.sput(lhs);
            return 2;
        }
        let mut recv = self.sget();
        ok = self.emit_call_arg(b, t.callee, 0, op0, &mut recv);
        if !ok {
            self.sput(lhs);
            self.sput(recv);
            return 2;
        }
        if sbk == ir::SBK_ELEM_PTR || sbk == ir::SBK_ARR_ELEM_PTR || sbk == ir::SBK_STR_BYTE_AT {
            let op1 = b.oper_arg((t.args_start + 1) as usize);
            let mut idx = self.sget();
            ok = self.emit_call_arg(b, t.callee, 1, op1, &mut idx);
            if ok {
                let mut zst_elem = false;
                if sbk == ir::SBK_ELEM_PTR {
                    let mut rm = b.module;
                    let mut rt = TYPE_NONE;
                    if self.mg.resolve(b.module, dty, &mut rm, &mut rt) {
                        let ry = *self.p().module_ast_const(rm).type_at(rt);
                        if ry.kind == TypeKind::TYPE_REFERENCE || ry.kind == TypeKind::TYPE_POINTER {
                            zst_elem = self.mg.is_zst(rm, ry.as_data.elem);
                        }
                    }
                }
                o.push_str("  ");
                if fuse_sub {
                    let mut decl = self.sget();
                    ok = self.ty_c(b.module, dty, &lhs, &mut decl);
                    if ok {
                        self.sx_declared.set(droot as usize, true);
                        o.push_string(&decl);
                    }
                    self.sput(decl);
                } else {
                    o.push_string(&lhs);
                }
                if ok {
                    o.push_str(" = ");
                    if sbk == ir::SBK_STR_BYTE_AT {
                        o.push_str("((");
                        o.push_string(&recv);
                        o.push_str(")->ptr[");
                        o.push_string(&idx);
                        o.push_str("]);\n");
                    } else if sbk == ir::SBK_ARR_ELEM_PTR {
                        o.push_str("(&(");
                        o.push_string(&recv);
                        o.push_str(")->data[");
                        o.push_string(&idx);
                        o.push_str("]);\n");
                    } else if zst_elem {
                        o.push_str("((");
                        o.push_string(&recv);
                        o.push_str(")->ptr);\n");
                    } else {
                        o.push_str("((");
                        o.push_string(&recv);
                        o.push_str(")->ptr + (");
                        o.push_string(&idx);
                        o.push_str("));\n");
                    }
                }
            }
            self.sput(idx);
            self.sput(lhs);
            self.sput(recv);
            return if ok {
                1u8
            } else {
                2u8
            };
        }
        if sbk == ir::SBK_STR_SLICE {
            let op1 = b.oper_arg((t.args_start + 1) as usize);
            let op2 = b.oper_arg((t.args_start + 2) as usize);
            let mut lo = self.sget();
            let mut hi = self.sget();
            let mut rty_s = self.sget();
            ok = self.emit_call_arg(b, t.callee, 1, op1, &mut lo) && self.emit_call_arg(b, t.callee, 2, op2, &mut hi) && self.ty_c(
                b.module,
                dty,
                "",
                &mut rty_s,
            );
            if ok && fuse_sub {
                let mut decl = self.sget();
                ok = self.ty_c(b.module, dty, &lhs, &mut decl);
                if ok {
                    self.sx_declared.set(droot as usize, true);
                    o.push_str("  ");
                    o.push_string(&decl);
                    o.push_str(";\n");
                }
                self.sput(decl);
            }
            if ok {
                o.push_str("  { size_t __sc_lo = (");
                o.push_string(&lo);
                o.push_str("); size_t __sc_hi = (");
                o.push_string(&hi);
                o.push_str("); ");
                o.push_string(&lhs);
                o.push_str(" = (");
                o.push_string(&rty_s);
                o.push_str("){ .ptr = (");
                o.push_string(&recv);
                o.push_str(")->ptr + __sc_lo, .len = __sc_hi - __sc_lo }; }\n");
            }
            self.sput(lo);
            self.sput(hi);
            self.sput(rty_s);
            self.sput(lhs);
            self.sput(recv);
            return if ok {
                1u8
            } else {
                2u8
            };
        }
        if sbk == ir::SBK_RANGE_SLICE || sbk == ir::SBK_ARR_RANGE_SLICE {
            let op1 = b.oper_arg((t.args_start + 1) as usize);
            let r_ty = b.operand(op1).ty;
            self.mg.need_ty(b.module, r_ty);
            let mut zst_elem = false;
            {
                let mut rm = b.module;
                let mut rt = TYPE_NONE;
                if self.mg.resolve(b.module, dty, &mut rm, &mut rt) {
                    let ry = *self.p().module_ast_const(rm).type_at(rt);
                    if ry.kind == TypeKind::TYPE_INSTANCE {
                        let inst = self.p().module_ast_const(rm).instance(ry.as_data.inst);
                        if inst.n != 0 {
                            zst_elem = self.mg.is_zst(rm, inst.args[0]);
                        }
                    }
                }
            }
            let mut rng = self.sget();
            let mut rng_ty = self.sget();
            let mut rty_s = self.sget();
            ok = self.emit_call_arg(b, t.callee, 1, op1, &mut rng) && self.ty_c(b.module, r_ty, "", &mut rng_ty) && self.ty_c(
                b.module,
                dty,
                "",
                &mut rty_s,
            );
            if ok && fuse_sub {
                let mut decl = self.sget();
                ok = self.ty_c(b.module, dty, &lhs, &mut decl);
                if ok {
                    self.sx_declared.set(droot as usize, true);
                    o.push_str("  ");
                    o.push_string(&decl);
                    o.push_str(";\n");
                }
                self.sput(decl);
            }
            if ok {
                o.push_str("  { ");
                o.push_string(&rng_ty);
                o.push_str(" __sc_r = (");
                o.push_string(&rng);
                o.push_str("); size_t __sc_hi = __sc_r.end + (size_t)__sc_r.inclusive; ");
                o.push_string(&lhs);
                o.push_str(" = (");
                o.push_string(&rty_s);
                o.push_str("){ .ptr = (");
                o.push_string(&recv);
                if sbk == ir::SBK_ARR_RANGE_SLICE {
                    o.push_str(")->data");
                } else {
                    o.push_str(")->ptr");
                }
                if !zst_elem {
                    o.push_str(" + __sc_r.start");
                }
                o.push_str(", .len = __sc_hi - __sc_r.start }; }\n");
            }
            self.sput(rng);
            self.sput(rng_ty);
            self.sput(rty_s);
            self.sput(lhs);
            self.sput(recv);
            return if ok {
                1u8
            } else {
                2u8
            };
        }
        self.sput(lhs);
        self.sput(recv);
        return 0;
    }
}

// The C name of the parameter that carries fixed-array value parameter local `l`: a pointer to the
// caller's array, which the body copies into the local named as the parameter (`arr_param_copies`).
fn ap_name(l: u32, o: &mut String) {
    o.push_str("__sc_ap");
    o.push_u64(l);
}

// Rewrite each `[]mut T` argument spelled at `views[2k]..views[2k + 1]` of `s` as the element pointer
// and the length a split definition takes: `x` becomes `x.ptr, x.len`, and a spelling that is not
// a plain name or member path is parenthesized. Last first, so earlier bounds stay valid.
fn split_views(s: &mut String, views: &Vector<usize>) {
    let mut k = views.len();
    while k != 0 {
        k -= 2;
        let a0 = views[k];
        let a1 = views[k + 1];
        let mut plain = true;
        for j in a0..a1 {
            let c = s.as_str().byte_at(j);
            if !(c >= 48 && c <= 57 || c >= 65 && c <= 90 || c >= 97 && c <= 122 || c == 95 || c == 46) {
                plain = false;
            }
        }
        let mut t = String::new();
        if !plain {
            t.push_str(")");
        }
        t.push_str(".ptr, ");
        if !plain {
            t.push_str("(");
        }
        t.push_str(s.as_str().slice(a0, a1));
        if !plain {
            t.push_str(")");
        }
        t.push_str(".len");
        s.insert_str(a1, &t);
        if !plain {
            s.insert_str(a0, "(");
        }
    }
}

// FNV-1a hash of an identifier: the key of the reserved-name set (dedup + O(1) lookup).
const fn ident_in(nm: str, v: &Map<u64, u64>) bool {
    return v.contains_key(&fnv(nm));
}

// Append the hash of every maximal C-identifier run in `s` (the typedef names inside a spelled
// type) to `out`.
fn collect_ident_hashes(s: str, out: &mut Vector<u64>) {
    let mut i = 0 as usize;
    while i < s.len() {
        let c = s.byte_at(i);
        if c >= 48 && c <= 57 || c >= 65 && c <= 90 || c >= 97 && c <= 122 || c == 95 {
            let start = i;
            while i < s.len() {
                let d = s.byte_at(i);
                if d >= 48 && d <= 57 || d >= 65 && d <= 90 || d >= 97 && d <= 122 || d == 95 {
                    i += 1;
                } else {
                    break;
                }
            }
            out.push(fnv(s.slice(start, i)));
        } else {
            i += 1;
        }
    }
}

/// A numeric literal's C spelling: its prefix, digits, point and exponent exactly, minus the
/// digit separators and the width suffix C cannot parse (`0x1Fu8` -> `0x1F`, `1_000` -> `1000`).
/// The longest string literal C11 guarantees (5.2.4.1): 4095 bytes. A longer string constant
/// spells as an array of its bytes.
pub(package) const STR_LIT_MAX: usize = 4095;

/// `{ (const uint8_t *)<lit>, sizeof(<lit>) - 1 }`: a `str` view initializer over C string data
/// `lit`, a string literal or the name of an array holding the bytes and a terminating 0.
pub(package) fn push_c_str_view(lit: str, dst: &mut String) {
    dst.push_str("{ (const uint8_t *)");
    dst.push_str(lit);
    dst.push_str(", sizeof(");
    dst.push_str(lit);
    dst.push_str(") - 1 }");
}

/// A file-scope `str` view initializer over string bytes `bytes`: over a C string literal, or past
/// STR_LIT_MAX bytes over a compound literal array of the bytes and a terminating 0 (outside a
/// function a compound literal has static storage).
pub(package) fn push_c_str_data(bytes: str, dst: &mut String) {
    if bytes.len() > STR_LIT_MAX {
        dst.push_str("{ (const uint8_t[]){");
        push_c_byte_list(bytes, dst);
        dst.push_str("}, ");
        dst.push_u64(bytes.len() as u64);
        dst.push_str(" }");
        return;
    }
    let mut lit = String::from_str("\"");
    push_c_escaped(bytes, &mut lit);
    lit.push_str("\"");
    push_c_str_view(&lit, dst);
}

/// `bytes` and a terminating 0 as a C initializer list: 32 decimal values per line, each line on a
/// new line indented four spaces, then a newline.
fn push_c_byte_list(bytes: str, dst: &mut String) {
    for i in 0..bytes.len() + 1 {
        dst.push_str(mbe::if_s(i % 32 == 0, "\n    ", " "));
        if i == bytes.len() {
            dst.push_str("0\n");
        } else {
            dst.push_u64(bytes.byte_at(i));
            dst.push_str(",");
        }
    }
}

/// The bytes of string constant text `raw` (the constant's source span) in literal form `form`: the
/// token kind in the low byte, bit 8 set for a FORMAT SEGMENT, whose `{{`/`}}` collapse to one
/// brace. A span keeps its quotes, byte-string prefix or matchertext frame, or has none. Quoted and
/// byte-string bodies decode their escapes; matchertext and raw bodies are the bytes themselves.
/// `tmp` is scratch.
pub(package) fn str_const_bytes(raw: str, form: i64, tmp: &mut String, out: &mut String) {
    tok::str_const_bytes(raw, form, tmp, out);
}

/// Float literal text `txt` as a C literal: the exact spelling without `_` separators, the language
/// width suffix mapped to C's. An unsuffixed literal typed f32 (`single`) gets C's `f`, so the C
/// compiler rounds it once from the text, as compile-time evaluation does.
/// The C spelling of float bits `v` (an `f32`'s in the low 32 when `single`): an exact hexadecimal
/// literal, or the builtins of an infinity and a NaN (its payload kept).
pub(package) fn push_c_float_bits(v: u64, single: bool, dst: &mut String) {
    let mb: u32 = if single {
        23
    } else {
        52
    };
    let eb: u32 = if single {
        8
    } else {
        11
    };
    let sfx = pick(single, "f", "");
    let neg = (v >> mb + eb & 1) != 0;
    let ef = (v >> mb & (1u64 << eb) - 1) as i64;
    let m = v & (1u64 << mb) - 1;
    dst.push_str(
        if neg {
            "(-"
        } else {
            "("
        },
    );
    if ef == (1i64 << eb) - 1 {
        if m == 0 {
            dst.format_into("__builtin_inf{}()", sfx);
        } else {
            // The quiet bit clear: a signaling NaN.
            dst.format_into("__builtin_nan{}{}(\"0x", pick((m >> mb - 1 & 1) == 0, "s", ""), sfx);
            dst.push_hex(m & (1u64 << mb - 1) - 1, false);
            dst.push_str("\")");
        }
    } else {
        // 0x<lead>.<fraction>p<exponent>: the fraction is the mantissa bits padded to whole digits.
        let digits = (mb + 3) / 4;
        dst.push_str(
            if ef == 0 {
                "0x0."
            } else {
                "0x1."
            },
        );
        let f = m << digits * 4 - mb;
        let mut k = digits;
        while k > 0 {
            k -= 1;
            let d = (f >> 4 * k & 0xF) as u8;
            dst.push_byte(
                if d < 10 {
                    b'0' + d
                } else {
                    b'a' + d - 10
                },
            );
        }
        let bias: i64 = (1i64 << eb - 1) - 1;
        dst.format_into(
            "p{}{}",
            if ef == 0 {
                1 - bias
            } else {
                ef - bias
            },
            sfx,
        );
    }
    dst.push_str(")");
}

pub(package) fn push_c_float_lit(txt: str, single: bool, dst: &mut String) {
    let n = txt.len();
    let mut t = txt;
    let mut sfx = "";
    if n > 3 && txt.slice(n - 3, n) == "f32" {
        t = txt.slice(0, n - 3);
        sfx = "f";
    } else if n > 3 && txt.slice(n - 3, n) == "f64" {
        t = txt.slice(0, n - 3);
    } else if single {
        sfx = pick(float_marked(txt), "f", ".0f");
    }
    for i in 0..t.len() {
        if t[i] != b'_' {
            dst.push_byte(t[i]);
        }
    }
    dst.push_str(sfx);
}

pub(package) fn push_c_number(txt: str, dst: &mut String) {
    let n = txt.len();
    // C11 has no `0o` or `0b` prefix: an octal or binary integer is spelled in hex, same value (the
    // checker guarantees it fits u64).
    if n > 2 && txt.byte_at(0) == 48 && (txt.byte_at(1) == 111 || txt.byte_at(1) == 98) {
        let shift: u64 = pick(txt.byte_at(1) == 111, 3u64, 1u64);
        let mut v: u64 = 0;
        let mut i: usize = 2;
        while i < n {
            let ch = txt.byte_at(i);
            if ch != 95 {
                if ch < 48 || ch > 55 {
                    break;
                }
                v = v << shift | (ch - 48) as u64;
            }
            i += 1;
        }
        dst.push_str("0x");
        dst.push_hex(v, false);
        return;
    }
    let hex = n > 2 && txt.byte_at(0) == 48 && (txt.byte_at(1) == 120 || txt.byte_at(1) == 88);
    let mut i: usize = 0;
    while i < n {
        let ch = txt.byte_at(i);
        let body = ch >= 48 && ch <= 57 || ch == 95 || ch == 46 || i < 2 && (ch == 120 || ch == 98 || ch == 111) || hex && (ch >= 97 && ch <= 102 || ch >= 65 && ch <= 70) || !hex && (ch == 101 || ch == 69 || ch == 43 || ch == 45);
        if !body {
            break;
        }
        if ch != 95 {
            dst.push_byte(ch);
        }
        i += 1;
    }
}

/// The most bytes of an expression's source an assertion message spells: two of them and the
/// message text stay under STR_LIT_MAX.
pub(package) const ASSERT_SRC_MAX: usize = 1000;

/// Expression source `txt` in an assertion message, escaped for an fprintf format (`fmt`) or a
/// plain C string: past ASSERT_SRC_MAX bytes, cut at a character boundary and ended with `...`.
fn push_assert_src(txt: str, mode: u8, dst: &mut String) {
    let mut n = txt.len();
    if n > ASSERT_SRC_MAX {
        n = ASSERT_SRC_MAX;
        while n > 0 && (txt.byte_at(n) & 0xC0) == 0x80 {
            n -= 1;
        }
    }
    if mode == ESC_C {
        push_c_escaped(txt.slice(0, n), dst);
    } else {
        push_fmt_escaped(txt.slice(0, n), mode == ESC_FMT, dst);
    }
    if n < txt.len() {
        dst.push_str("...");
    }
}

// How `push_assert_src` writes source text into a C string literal: C escapes (`push_c_escaped`), an
// fprintf format (`push_fmt_escaped` with `%` doubled), or text printed as it is (the same without).
const ESC_C: u8 = 0;
const ESC_FMT: u8 = 1;
const ESC_TEXT: u8 = 2;

/// Escape source text into a C string literal that prints it: C-escape quotes/backslashes/newlines, a
/// space for any other control byte, and with `pct` (an fprintf FORMAT string) `%` doubled so spelled
/// operators never read as conversions.
fn push_fmt_escaped(txt: str, pct: bool, dst: &mut String) {
    for i in 0..txt.len() {
        let b = txt.byte_at(i);
        if b == 37 && pct {
            dst.push_str("%%");
        } else if b == 34 {
            dst.push_str("\\\"");
        } else if b == 92 {
            dst.push_str("\\\\");
        } else if b == 10 {
            dst.push_str("\\n");
        } else if b < 32 {
            dst.push_str(" ");
        } else {
            dst.push_byte(b);
        }
    }
}

/// Raw bytes into a C string literal: printable ASCII stays, specials get named escapes, the rest
/// three-digit octal (fixed width, so a following digit can never extend the escape).
/// String literal `raw` of an `asm` template, constraint or clobber (its source text: a quoted literal
/// or a matchertext literal) as a C string literal.
pub(package) fn push_c_asm_str(raw: str, dst: &mut String) {
    let tk = if raw.len() != 0 && raw.byte_at(0) == b'M' {
        tt::TokenType::MatchertextLiteral
    } else {
        tt::TokenType::StringLiteral
    };
    let mut tmp = String::new();
    let mut bytes = String::new();
    str_const_bytes(raw, tk as i64, &mut tmp, &mut bytes);
    dst.push_str("\"");
    push_c_escaped(&bytes, dst);
    dst.push_str("\"");
}

/// The bytes of asm template literal `raw` (a string or a matchertext literal), appended to `dst`.
pub(package) fn asm_bytes(raw: str, dst: &mut String) {
    let tk = if raw.len() != 0 && raw.byte_at(0) == b'M' {
        tt::TokenType::MatchertextLiteral
    } else {
        tt::TokenType::StringLiteral
    };
    let mut tmp = String::new();
    str_const_bytes(raw, tk as i64, &mut tmp, dst);
}

pub(package) fn push_c_escaped(txt: str, dst: &mut String) {
    for i in 0..txt.len() {
        push_c_escaped_byte(txt.byte_at(i), dst);
    }
}

/// One raw byte of `push_c_escaped`.
fn push_c_escaped_byte(b: u8, dst: &mut String) {
    if b == 34 {
        dst.push_str("\\\"");
    } else if b == 92 {
        dst.push_str("\\\\");
    } else if b == 10 {
        dst.push_str("\\n");
    } else if b == 13 {
        dst.push_str("\\r");
    } else if b == 9 {
        dst.push_str("\\t");
    } else if b >= 32 && b <= 126 {
        dst.push_byte(b);
    } else {
        dst.push_str("\\");
        dst.push_byte(48 + (b >> 6 & 7));
        dst.push_byte(48 + (b >> 3 & 7));
        dst.push_byte(48 + (b & 7));
    }
}

// Does float literal text `t` carry a fraction, an exponent or a binary exponent (so a C `f` suffix
// may follow it)?
const fn float_marked(t: str) bool {
    for i in 0..t.len() {
        let ch = t.byte_at(i);
        if ch == b'.' || ch == b'e' || ch == b'E' || ch == b'p' || ch == b'P' {
            return true;
        }
    }
    return false;
}

// The FNV-1a step over definition `d`: the seed of a demand fingerprint.
// A feature clone's suffix for set `fs` over build set `build`: `__fs` and the 32 hex digits of the
// features beyond the build's.
fn clone_sfx_of(fs: cf::CpuFeatureSet, build: cf::CpuFeatureSet, dst: &mut String) {
    dst.push_str("__fs");
    let ws: [u64; 2] = [fs.w[0] & ~build.w[0], fs.w[1] & ~build.w[1]];
    for w in ws {
        for k in 0..16 {
            dst.push_byte("0123456789abcdef"[(w >> (60 - 4 * k) as u64 & 15) as usize]);
        }
    }
}

const fn def_fp(d: DefId) u64 {
    return (0xcbf29ce484222325u64 ^ (d.module as u64 << 32 | d.node as u64)).wrapping_mul(1099511628211u64);
}

// The C type of a lane builtin.
const fn lane_c(bt: BuiltinType) str<'static> {
    return switch bt {
        BT_I8 => "int8_t",
        BT_I16 => "int16_t",
        BT_I32 => "int32_t",
        BT_I64 => "int64_t",
        BT_U8 => "uint8_t",
        BT_U16 => "uint16_t",
        BT_U32 => "uint32_t",
        BT_U64 => "uint64_t",
        BT_F32 => "float",
        _ => "double",
    };
}

// The `<stdint.h>` limit of an integer lane builtin: its maximum (`max`) or minimum.
const fn lane_limit(bt: BuiltinType, max: bool) str<'static> {
    return switch bt {
        BT_I8 => mbe::if_s(max, "INT8_MAX", "INT8_MIN"),
        BT_I16 => mbe::if_s(max, "INT16_MAX", "INT16_MIN"),
        BT_I32 => mbe::if_s(max, "INT32_MAX", "INT32_MIN"),
        BT_I64 => mbe::if_s(max, "INT64_MAX", "INT64_MIN"),
        BT_U8 => mbe::if_s(max, "UINT8_MAX", "0"),
        BT_U16 => mbe::if_s(max, "UINT16_MAX", "0"),
        BT_U32 => mbe::if_s(max, "UINT32_MAX", "0"),
        _ => mbe::if_s(max, "UINT64_MAX", "0"),
    };
}

// The C statement of lane `__sc_i` of a vector operator (`unary`: RV_UNARY) on lanes of `bt`, with
// the placeholders of `emit_vec_lanes`; "" when the operator has none. A trap sets bit `__sc_i` of
// `__sc_f0`, or of `__sc_f1` for the second failure kind of `/` and `%`, by a predicate on the lane
// values (no `__builtin_*_overflow` below 64-bit products: the C compiler vectorizes the predicates).
const fn vec_op_tpl(unary: bool, op: u8, bt: BuiltinType) str<'static> {
    let fl = bt == BuiltinType::BT_F32 || bt == BuiltinType::BT_F64;
    let sg = int_signed(bt);
    let t = op as tt::TokenType;
    if unary {
        if t == tt::TokenType::Minus {
            return mbe::if_s(fl, "$d = -$a;", "$d = ($T)(0u - ($P)$a); __sc_f0 |= (uint64_t)($a == $X) << __sc_i;");
        }
        return mbe::if_s(fl || t != tt::TokenType::Tilde, "", "$d = ($T)~($P)$a;");
    }
    if fl {
        return switch t {
            Plus => "$d = $a + $b;",
            Minus => "$d = $a - $b;",
            Star => "$d = $a * $b;",
            Slash => "$d = $a / $b;",
            _ => "",
        };
    }
    let wide = bt == BuiltinType::BT_I64 || bt == BuiltinType::BT_U64;
    return switch t {
        Plus => mbe::if_s(
            sg,
            "{ $T __sc_s = ($T)(($P)$a + ($P)$b); $d = __sc_s; __sc_f0 |= (uint64_t)((($a ^ __sc_s) & ($b ^ __sc_s)) < 0) << __sc_i; }",
            "{ $T __sc_s = ($T)($a + $b); $d = __sc_s; __sc_f0 |= (uint64_t)(__sc_s < $a) << __sc_i; }",
        ),
        Minus => mbe::if_s(
            sg,
            "{ $T __sc_s = ($T)(($P)$a - ($P)$b); $d = __sc_s; __sc_f0 |= (uint64_t)((($a ^ $b) & ($a ^ __sc_s)) < 0) << __sc_i; }",
            "$d = ($T)($a - $b); __sc_f0 |= (uint64_t)($a < $b) << __sc_i;",
        ),
        Star => if wide {
            "{ $T __sc_w; __sc_f0 |= (uint64_t)__builtin_mul_overflow($a, $b, &__sc_w) << __sc_i; $d = __sc_w; }"
        } else if sg {
            "{ int64_t __sc_s = (int64_t)$a * $b; $d = ($T)__sc_s; __sc_f0 |= (uint64_t)(__sc_s < $X || __sc_s > $Y) << __sc_i; }"
        } else {
            "{ uint64_t __sc_s = (uint64_t)$a * $b; $d = ($T)__sc_s; __sc_f0 |= (uint64_t)(__sc_s > $Y) << __sc_i; }"
        },
        Slash => mbe::if_s(
            sg,
            "__sc_f0 |= (uint64_t)($b == 0) << __sc_i; __sc_f1 |= (uint64_t)($b == -1 && $a == $X) << __sc_i; $d = $b == 0 || ($b == -1 && $a == $X) ? 0 : $a / $b;",
            "__sc_f0 |= (uint64_t)($b == 0) << __sc_i; $d = $b == 0 ? 0 : $a / $b;",
        ),
        Percent => mbe::if_s(
            sg,
            "__sc_f0 |= (uint64_t)($b == 0) << __sc_i; __sc_f1 |= (uint64_t)($b == -1 && $a == $X) << __sc_i; $d = $b == 0 || $b == -1 ? 0 : $a % $b;",
            "__sc_f0 |= (uint64_t)($b == 0) << __sc_i; $d = $b == 0 ? 0 : $a % $b;",
        ),
        Ampersand => "$d = $a & $b;",
        Pipe => "$d = $a | $b;",
        Caret => "$d = $a ^ $b;",
        LeftShift => mbe::if_s(
            sg,
            "__sc_f0 |= (uint64_t)($b < 0 || $b >= $W) << __sc_i; $d = ($T)(($P)$a << ($b & ($W - 1)));",
            "__sc_f0 |= (uint64_t)($b >= $W) << __sc_i; $d = ($T)(($P)$a << ($b & ($W - 1)));",
        ),
        RightShift => mbe::if_s(
            sg,
            "__sc_f0 |= (uint64_t)($b < 0 || $b >= $W) << __sc_i; $d = ($T)($a >> ($b & ($W - 1)));",
            "__sc_f0 |= (uint64_t)($b >= $W) << __sc_i; $d = ($T)($a >> ($b & ($W - 1)));",
        ),
        _ => "",
    };
}

// The C statement of lane `__sc_i` of a lane-wise `as` from lanes of `bt` to lanes of `rbt`
// (operations.md: a float to an integer saturates through `__sc_f2i_*`).
const fn vec_cast_tpl(bt: BuiltinType, rbt: BuiltinType) str<'static> {
    let ff = bt == BuiltinType::BT_F32 || bt == BuiltinType::BT_F64;
    let tf = rbt == BuiltinType::BT_F32 || rbt == BuiltinType::BT_F64;
    return mbe::if_s(ff && !tf, "$d = __sc_f2i_$N($a);", "$d = ($R)$a;");
}

// The mask bit of lane `__sc_i` of SIMD_CAST_CHANGED: `$a` the source lane of `bt`, `$b` its cast to
// `rbt`; set when the value changed or the source is a NaN.
const fn vec_changed_tpl(bt: BuiltinType, rbt: BuiltinType) str<'static> {
    let ff = bt == BuiltinType::BT_F32 || bt == BuiltinType::BT_F64;
    let tf = rbt == BuiltinType::BT_F32 || rbt == BuiltinType::BT_F64;
    if ff && tf {
        return "__sc_m |= (uint64_t)!($a == $a && ($T)$b == $a) << __sc_i;";
    }
    if ff {
        return "__sc_m |= (uint64_t)!($a >= $L && $a < $H && trunc$F($a) == $a) << __sc_i;";
    }
    if tf {
        return "__sc_m |= (uint64_t)!($b >= $L && $b < $H && ($T)$b == $a) << __sc_i;";
    }
    if int_signed(bt) && !int_signed(rbt) {
        return "__sc_m |= (uint64_t)(($T)$b != $a || $a < 0) << __sc_i;";
    }
    if !int_signed(bt) && int_signed(rbt) {
        return "__sc_m |= (uint64_t)(($T)$b != $a || $b < 0) << __sc_i;";
    }
    return "__sc_m |= (uint64_t)(($T)$b != $a) << __sc_i;";
}

// The C statement of lane `__sc_i` of RV_SIMD code `c` over lanes of `bt` with result lanes `rbt`
// (the placeholders of `emit_vec_lanes`); "" for a code without a lane loop.
const fn vec_simd_tpl(c: u8, bt: BuiltinType, rbt: BuiltinType) str<'static> {
    let fl = bt == BuiltinType::BT_F32 || bt == BuiltinType::BT_F64;
    let sg = int_signed(bt);
    if c >= ir::SIMD_CMP_EQ && c <= ir::SIMD_CMP_GE {
        let cmp: []str = [
            "__sc_m |= (uint64_t)($a == $b) << __sc_i;",
            "__sc_m |= (uint64_t)($a != $b) << __sc_i;",
            "__sc_m |= (uint64_t)($a < $b) << __sc_i;",
            "__sc_m |= (uint64_t)($a <= $b) << __sc_i;",
            "__sc_m |= (uint64_t)($a > $b) << __sc_i;",
            "__sc_m |= (uint64_t)($a >= $b) << __sc_i;",
        ];
        return cmp[(c - ir::SIMD_CMP_EQ) as usize];
    }
    if c == ir::SIMD_NARROW_CHECKED {
        if sg && !int_signed(rbt) {
            return "$d = ($R)$a; __sc_f0 |= (uint64_t)(($T)$d != $a || $a < 0) << __sc_i;";
        }
        if !sg && int_signed(rbt) {
            return "$d = ($R)$a; __sc_f0 |= (uint64_t)(($T)$d != $a || $d < 0) << __sc_i;";
        }
        return "$d = ($R)$a; __sc_f0 |= (uint64_t)(($T)$d != $a) << __sc_i;";
    }
    if c == ir::SIMD_NARROW_SAT {
        if !sg {
            return "$d = $a > $y ? $y : ($R)$a;";
        }
        return mbe::if_s(
            int_signed(rbt),
            "$d = $a < $x ? $x : $a > $y ? $y : ($R)$a;",
            "$d = $a < 0 ? 0 : $a > $y ? $y : ($R)$a;",
        );
    }
    if c == ir::SIMD_BSWAP {
        return switch bt {
            BT_I8 | BT_U8 => "$d = $a;",
            BT_I16 | BT_U16 => "$d = ($T)__builtin_bswap16(($U)$a);",
            BT_I32 | BT_U32 => "$d = ($T)__builtin_bswap32(($U)$a);",
            _ => "$d = ($T)__builtin_bswap64(($U)$a);",
        };
    }
    if fl {
        return switch c {
            // `a` when `b` is NaN (quieted when both are), when it is less, or for zeros of both signs
            // `-0.0`; else `b` (also when only `a` is NaN).
            ir::SIMD_MIN => "$d = $b != $b ? ($a != $a ? __sc_qnan($a) : $a) : $a < $b || ($a == $b && signbit($a)) ? $a : $b;",
            ir::SIMD_MAX => "$d = $b != $b ? ($a != $a ? __sc_qnan($a) : $a) : $a > $b || ($a == $b && !signbit($a)) ? $a : $b;",
            ir::SIMD_MINIMUM => "$d = $a != $a ? $a : $b != $b ? $b : $a < $b ? $a : $b < $a ? $b : signbit($a) ? $a : $b;",
            ir::SIMD_MAXIMUM => "$d = $a != $a ? $a : $b != $b ? $b : $a > $b ? $a : $b > $a ? $b : signbit($a) ? $b : $a;",
            ir::SIMD_ABS => "$d = fabs$F($a);",
            ir::SIMD_COPYSIGN => "$d = copysign$F($a, $b);",
            ir::SIMD_SQRT => "$d = sqrt$F($a);",
            ir::SIMD_CEIL => "$d = ceil$F($a);",
            ir::SIMD_FLOOR => "$d = floor$F($a);",
            ir::SIMD_TRUNC => "$d = trunc$F($a);",
            ir::SIMD_ROUND_EVEN => "$d = nearbyint$F($a);",
            ir::SIMD_FMA => "$d = fma$F($a, $b, $c);",
            ir::SIMD_IS_NAN => "__sc_m |= (uint64_t)($a != $a) << __sc_i;",
            ir::SIMD_IS_INF => "__sc_m |= (uint64_t)(isinf($a) != 0) << __sc_i;",
            ir::SIMD_IS_FINITE => "__sc_m |= (uint64_t)(isfinite($a) != 0) << __sc_i;",
            ir::SIMD_IS_NORMAL => "__sc_m |= (uint64_t)(isnormal($a) != 0) << __sc_i;",
            ir::SIMD_IS_SUBNORMAL => "__sc_m |= (uint64_t)(fpclassify($a) == FP_SUBNORMAL) << __sc_i;",
            ir::SIMD_IS_SIGN_NEG => "__sc_m |= (uint64_t)(signbit($a) != 0) << __sc_i;",
            ir::SIMD_IOTA => "$d = ($T)__sc_i;",
            ir::SIMD_CHOOSE => "$d = (($a >> __sc_i) & 1) ? $b : $c;",
            ir::SIMD_APPROX_MIN => "$d = $a < $b ? $a : $b;",
            ir::SIMD_APPROX_MAX => "$d = $a > $b ? $a : $b;",
            ir::SIMD_APPROX_MADD => "$d = $a * $b + $c;",
            ir::SIMD_APPROX_MSUB => "$d = $a * $b - $c;",
            ir::SIMD_APPROX_RCP | ir::SIMD_APPROX_RCP_NR => "$d = ($T)1.0 / $a;",
            ir::SIMD_APPROX_RSQRT | ir::SIMD_APPROX_RSQRT_NR => "$d = ($T)1.0 / sqrt$F($a);",
            ir::SIMD_APPROX_TRUNC => "$d = __sc_f2i_$N($a);",
            _ => "",
        };
    }
    return switch c {
        ir::SIMD_IOTA => "$d = ($T)__sc_i;",
        ir::SIMD_CHOOSE => "$d = (($a >> __sc_i) & 1) ? $b : $c;",
        ir::SIMD_WRAP_ADD => "{ $T __sc_w; (void)__builtin_add_overflow($a, $b, &__sc_w); $d = __sc_w; }",
        ir::SIMD_WRAP_SUB => "{ $T __sc_w; (void)__builtin_sub_overflow($a, $b, &__sc_w); $d = __sc_w; }",
        ir::SIMD_WRAP_MUL => "{ $T __sc_w; (void)__builtin_mul_overflow($a, $b, &__sc_w); $d = __sc_w; }",
        ir::SIMD_WRAP_NEG => "$d = ($T)(0u - ($P)$a);",
        ir::SIMD_WRAP_SHL => "$d = ($T)(($P)$a << ($b & ($W - 1)));",
        ir::SIMD_WRAP_SHR => "$d = ($T)($a >> ($b & ($W - 1)));",
        ir::SIMD_OVF_ADD => "{ $T __sc_r; __sc_m |= (uint64_t)__builtin_add_overflow($a, $b, &__sc_r) << __sc_i; }",
        ir::SIMD_OVF_SUB => "{ $T __sc_r; __sc_m |= (uint64_t)__builtin_sub_overflow($a, $b, &__sc_r) << __sc_i; }",
        ir::SIMD_OVF_MUL => "{ $T __sc_r; __sc_m |= (uint64_t)__builtin_mul_overflow($a, $b, &__sc_r) << __sc_i; }",
        ir::SIMD_SAT_ADD => mbe::if_s(
            sg,
            "{ $T __sc_s = ($T)(($P)$a + ($P)$b); $d = (($a ^ __sc_s) & ($b ^ __sc_s)) < 0 ? ($b < 0 ? $X : $Y) : __sc_s; }",
            "{ $T __sc_s = ($T)($a + $b); $d = __sc_s < $a ? $Y : __sc_s; }",
        ),
        ir::SIMD_SAT_SUB => mbe::if_s(
            sg,
            "{ $T __sc_s = ($T)(($P)$a - ($P)$b); $d = (($a ^ $b) & ($a ^ __sc_s)) < 0 ? ($b < 0 ? $Y : $X) : __sc_s; }",
            "$d = $a < $b ? 0 : ($T)($a - $b);",
        ),
        ir::SIMD_MIN => "$d = $a < $b ? $a : $b;",
        ir::SIMD_MAX => "$d = $a > $b ? $a : $b;",
        ir::SIMD_ABS => "__sc_f0 |= (uint64_t)($a == $X) << __sc_i; $d = $a < 0 ? ($T)(0u - ($P)$a) : $a;",
        ir::SIMD_WRAP_ABS => "$d = $a < 0 ? ($T)(0u - ($P)$a) : $a;",
        ir::SIMD_ABS_DIFF => "$d = $a > $b ? ($R)(($P)$a - ($P)$b) : ($R)(($P)$b - ($P)$a);",
        ir::SIMD_CLZ => "$d = ($T)(sc_clz64((uint64_t)($U)$a) - (64 - $W));",
        ir::SIMD_CTZ => "$d = ($T)($a == 0 ? $Wu : sc_ctz64((uint64_t)($U)$a));",
        ir::SIMD_POPCNT => "$d = ($T)sc_popcount64((uint64_t)($U)$a);",
        ir::SIMD_ROTL => "{ $P __sc_x = ($U)$a; unsigned __sc_n = (unsigned)$b & ($W - 1); $d = ($T)($U)((__sc_x << __sc_n) | (__sc_x >> (($W - __sc_n) & ($W - 1)))); }",
        ir::SIMD_ROTR => "{ $P __sc_x = ($U)$a; unsigned __sc_n = (unsigned)$b & ($W - 1); $d = ($T)($U)((__sc_x >> __sc_n) | (__sc_x << (($W - __sc_n) & ($W - 1)))); }",
        ir::SIMD_BITREV => "$d = ($T)(sc_bitrev64((uint64_t)($U)$a) >> (64 - $W));",
        _ => "",
    };
}

const fn int_signed(bt: BuiltinType) bool {
    return bt == BuiltinType::BT_I8 || bt == BuiltinType::BT_I16 || bt == BuiltinType::BT_I32 || bt == BuiltinType::BT_I64 || bt == BuiltinType::BT_ISIZE;
}

// The inputs of CEmit::cmp_fold for one comparison operand: every value it can take, `lo..=hi` as
// 64-bit patterns read unsigned when `uns` is set (one value when `konst`), and the signedness and
// width in bits of its C type after integer promotion.
struct CmpSide {
    pub(package) lo: i64,
    pub(package) hi: i64,
    pub(package) uns: bool,
    pub(package) konst: bool,
    pub(package) c_uns: bool,
    pub(package) c_w: u32,
}

// The order of two exact integers, each a 64-bit pattern read unsigned when its flag is set: -1, 0
// or 1.
const fn exact_cmp(a: i64, au: bool, b: i64, bu: bool) i32 {
    let an = !au && a < 0;
    let bn = !bu && b < 0;
    if an != bn {
        return if an {
            -1
        } else {
            1
        };
    }
    if a == b {
        return 0;
    }
    // Both negative compare signed, both non-negative compare as unsigned patterns.
    let less = if an {
        a < b
    } else {
        a as u64 < b as u64
    };
    return if less {
        -1
    } else {
        1
    };
}

// A comparison result: 1 when `yes`, 0 when `no`, -1 when neither decides it.
const fn fold_result(yes: bool, no: bool) i32 {
    if yes {
        return 1;
    }
    if no {
        return 0;
    }
    return -1;
}

// `l op r` over constants, as C computes it, into `s`: a shift in the promoted type of `l`, any other
// operator in the usual arithmetic conversion of both. False for an operator this does not model
// or a result C leaves undefined.
// The root of local `l`'s pack group in `root` (`CEmit::pv_build`): a root links to itself and a
// union links one root to another, so the links form trees and the walk ends within the locals.
const fn pv_find(root: &Vector<u32>, l: u32) u32 {
    let mut x = l;
    for _ in 0..root.len() {
        if root[x as usize] == x {
            return x;
        }
        x = root[x as usize];
    }
    return x;
}

const fn c_const_op(t: tt::TokenType, l: &CmpSide, r: &CmpSide, s: &mut CmpSide) bool {
    let shift = t == tt::TokenType::LeftShift || t == tt::TokenType::RightShift;
    let uns = if shift || l.c_uns == r.c_uns {
        l.c_uns
    } else if l.c_uns {
        l.c_w >= r.c_w
    } else {
        r.c_w >= l.c_w
    };
    let w = pick(shift || l.c_w >= r.c_w, l.c_w, r.c_w);
    // Each operand's value in the operation type: a bit pattern of width `w` when it is unsigned.
    let a = wrap_to(l.lo, w, uns);
    let bv = wrap_to(r.lo, w, uns);
    let mut v: i64 = 0;
    if shift {
        if !r.uns && r.lo < 0 || r.lo as u64 >= w as u64 {
            return false;
        }
        if t == tt::TokenType::RightShift {
            v = if uns {
                (a as u64 >> r.lo as u64) as i64
            } else {
                a >> r.lo
            };
        } else if uns {
            v = (a as u64 << r.lo as u64) as i64;
        } else {
            // A signed left shift can overflow; the emitter spells it as a helper.
            return false;
        }
    } else if t == tt::TokenType::Ampersand {
        v = a & bv;
    } else if t == tt::TokenType::Pipe {
        v = a | bv;
    } else if t == tt::TokenType::Caret {
        v = a ^ bv;
    } else if t == tt::TokenType::Slash || t == tt::TokenType::Percent {
        if bv == 0 || !uns && bv == 0 - 1 {
            return false;
        }
        if uns {
            v = if t == tt::TokenType::Slash {
                (a as u64 / bv as u64) as i64
            } else {
                (a as u64 % bv as u64) as i64
            };
        } else {
            v = if t == tt::TokenType::Slash {
                a / bv
            } else {
                a % bv
            };
        }
    } else {
        return false;
    }
    s.uns = uns;
    s.c_uns = uns;
    s.c_w = w;
    s.set_val(wrap_to(v, w, uns));
    return true;
}

// Integer `v` (a 64-bit pattern) reduced to `w` bits: zero-extended when `uns`, else sign-extended.
const fn wrap_to(v: i64, w: i64, uns: bool) i64 {
    if w >= 64 {
        return v;
    }
    let m = (1i64 << w) - 1;
    if uns || (v >> w - 1 & 1) == 0 {
        return v & m;
    }
    return v | ~m;
}

extend CmpSide {
    // One value `v`, read in the signedness `uns` already holds, in the C type already set.
    const fn set_val(self: &mut Self, v: i64) {
        self.konst = true;
        self.lo = v;
        self.hi = v;
    }

    // One value, `v` read unsigned when `uns`, spelled as emit_place_base and emit_rvalue spell a
    // folded count or parameter: `ULL` past i64::MAX, a parenthesized long long MIN, or a bare
    // decimal, an `int` when it fits one (`long` or `long long` otherwise).
    const fn set_dec(self: &mut Self, v: i64, uns: bool) {
        self.konst = true;
        self.lo = v;
        self.hi = v;
        self.uns = uns;
        self.c_uns = uns && v < 0;
        self.c_w = pick(v >= 0 - 2147483648i64 && v <= 2147483647 && !self.c_uns, 32u32, 64u32);
    }
}

// A planned vector statement (`CEmit::emit_planned`): the plan, what each argument is (a vector, a
// mask, a scalar, or lane-mask temps), what the result is, and the table indexes of the entries
// applied to each call's result and to its argument 0 (-1: none).
struct VPlan {
    pub(package) pl: sp::Plan,
    pub(package) kinds: [u8; 3],
    pub(package) res: u8,
    pub(package) wres: i64,
    pub(package) warg: i64,
    /// VR_ALL: the value of a true result, every lane's bit; VR_FOLD: the lane mask type's bits, the
    /// count's width (0: no count).
    pub(package) ones: u64,
    /// VR_FOLD: the entry that folds the chunks' lane masks, and the entry that reduces the fold.
    pub(package) cadd: i64,
    pub(package) cred: i64,
    /// VR_LANES for a `choose` of narrower lanes: the truncating cast entry of each of `nsteps`
    /// steps that halve the lane masks' width, step `s` over chunk pairs when bit `s` of `npairs`.
    pub(package) narrow: [i64; 3],
    pub(package) nsteps: u32,
    pub(package) npairs: u32,
    /// A pointer operand of a raw form (`load_raw`, `store_raw`, the masked pointer forms) may address
    /// a vector operand or the result whose address the body takes (`vec_addr_taken`): every operand
    /// is copied before any chunk is written.
    pub(package) raw: bool,
    /// VR_LANES: the temps declare up front (`lf_scan`), not before the call.
    pub(package) top: bool,
}

// One local's lane-mask form beyond `lane_only` (`CEmit::lf_scan`).
struct LfMask {
    pub(package) state: u8, // LF_NONE, LF_LANES or LF_BITS
    pub(package) u: BuiltinType, // the lane masks' unsigned lane type
    pub(package) n: i64,
    // The defining comparison's lane-mask plan: its chunks, and the entry whose result spells a temp.
    pub(package) pl: sp::Plan,
}

// No lane-mask form.
const fn lf_none() LfMask {
    return LfMask { state: LF_NONE, u: BT_VOID, n: 0, pl: sp::Plan { form: sp::PF_SCALAR } };
}

const LF_NONE: u8 = 0;
const LF_LANES: u8 = 1; // lane-mask temps `__sc_ml<l>_<k>` (an alias's: its root's)
const LF_BITS: u8 = 2; // and its bits, from the lanes after its definition

const VK_VEC: u8 = 0;
const VK_MASK: u8 = 1;
const VK_SCALAR: u8 = 2;
const VK_LANES: u8 = 3;
const VK_PTR: u8 = 4; // the elements' address: chunk `k` starts at element `k * chunk_lanes`
const VR_VEC: u8 = 0;
const VR_MASK: u8 = 1;
const VR_LANES: u8 = 2;
const VR_UNIT: u8 = 3;
const VR_ANY: u8 = 4; // a comparison tested once by `any`: 1 or 0 (`mask_red`)
const VR_ALL: u8 = 5; // .. by `all`: `ones` or 0
// A comparison's chunks of lane masks folded by entry `cadd`, then reduced by `cred`: with `ones`, the
// active lane count of a comparison read once by `count` (`mask_count`); else `cred`'s result.
const VR_FOLD: u8 = 6;
// How a comparison gives `count` its lane count (`CEmit::count_kind`).
const CK_BITS: u8 = 0;
const CK_FOLD: u8 = 1;
const CK_SUM: u8 = 2;
// `ml_use` of a local whose one read is the argument of `sc_popcount64` (`count` of a mask).
const ML_POP: u32 = ir::IR_NONE - 2;
const VP_RET: u32 = 0xFFFFFFFF;

// A fresh plan: the lane loop, nothing applied.
const fn vplan_none() VPlan {
    return VPlan {
        pl: sp::Plan { form: sp::PF_SCALAR },
        res: VR_VEC,
        wres: -1,
        warg: -1,
        cadd: -1,
        cred: -1,
        narrow: [-1, -1, -1],
    };
}

// The operation (`ir::OP_ADD` to `ir::OP_SHR`) of binary operator token `t`; OP_COUNT for another.
const fn tok_op(t: tt::TokenType) u32 {
    return switch t {
        Plus => ir::OP_ADD,
        Minus => ir::OP_SUB,
        Star => ir::OP_MUL,
        Slash => ir::OP_DIV,
        Percent => ir::OP_REM,
        Ampersand => ir::OP_AND,
        Pipe => ir::OP_OR,
        Caret => ir::OP_XOR,
        LeftShift => ir::OP_SHL,
        RightShift => ir::OP_SHR,
        _ => ir::OP_COUNT,
    };
}

// Whether statement `di` of block `bd` runs before statement `ui` of block `bu` on every path to `bu`,
// with nothing in between but calls and gotos: the same block in order, or a chain of blocks from `bd`
// each ending in a call or goto whose successor (past empty gotos) has one reachable predecessor
// (`cf`; an inlined body leaves dead blocks whose edges are no real paths). A lane-mask temporary
// written at `di` then holds its value at `ui` (the calls are `inf()`, `splat(..)`, ..).
const fn straight(b: &ir::CoreBody, cf: &cfl::CFlow, bd: u32, bu: u32, di: u32, ui: u32) bool {
    if bd == bu {
        return di < ui;
    }
    let mut k = bd;
    for _ in 0..b.blocks_len() {
        let t = &b.block(k).term;
        if t.kind != ir::TM_CALL && t.kind != ir::TM_GOTO || t.t0 == ir::IR_NONE || cf.preds[cf.thread[t.t0 as usize] as usize] != 1 {
            return false;
        }
        k = cf.thread[t.t0 as usize];
        if k == bu {
            return true;
        }
    }
    return false;
}

// The whole local operand `x` names, or IR_NONE (a constant, a projection).
const fn lf_local(b: &ir::CoreBody, x: u32) u32 {
    let o = b.operand(x);
    if o.kind != ir::OP_COPY && o.kind != ir::OP_MOVE || b.place(o.data).proj_len != 0 {
        return ir::IR_NONE;
    }
    return b.place(o.data).base;
}

// The lane type of a lane mask of lanes `bt`: the unsigned integer of its width.
const fn lane_mask_bt(bt: BuiltinType) BuiltinType {
    return switch bt {
        BT_I8 | BT_U8 => BT_U8,
        BT_I16 | BT_U16 => BT_U16,
        BT_I32 | BT_U32 | BT_F32 => BT_U32,
        _ => BT_U64,
    };
}

// The range check of a masked access at `st` of slice `s` over `n` lanes with active lanes `m`: the bits
// of the active lanes past the end (every one when `st` is), then the trap at the lowest.
fn range_bits(o: &mut String, m: str, st: str, s: str, n: i64) {
    // `len >= n` is loop-invariant: an access inside the slice costs one comparison.
    o.format_into(
        "  uint64_t __sc_f = {}.len >= {}u && {} <= {}.len - {}u ? 0 : {} > {}.len ? (uint64_t)({}) : (uint64_t)({}) & ~0ULL << ({}.len - {});\n",
        s,
        n,
        st,
        s,
        n,
        st,
        s,
        m,
        m,
        s,
        st,
    );
    o.format_into("  if (__sc_f) __sc_mem_oob(__sc_f, {}, {}.len, 1);\n", st, s);
}

// The index check of a gather or scatter of slice `s` by index vector `x` over `n` lanes with active
// lanes `m`: the bits of the active lanes whose index is past the end, then the trap at the lowest.
fn index_bits(o: &mut String, n: i64, m: str, x: str, s: str) {
    o.format_into(
        "  uint64_t __sc_f = 0;\n  for (uint32_t __sc_i = 0; __sc_i < {}; __sc_i++) __sc_f |= (uint64_t)((({} >> __sc_i) & 1) && (uint64_t){}.l[__sc_i] >= {}.len) << __sc_i;\n",
        n,
        m,
        x,
        s,
    );
    o.format_into("  if (__sc_f) __sc_mem_oob(__sc_f, (uint64_t){}.l[__builtin_ctzll(__sc_f)], {}.len, 0);\n", x, s);
}

// The halves order of a split reduction of `x`'s `chunks` 16-byte chunks: level `l` of the tree at
// chunk `i` combines (`cn`) level `l - 1` at `i` and at `i + chunks >> l`; level 0 is chunk `i`.
fn reduce_tree(o: &mut String, cn: str, x: str, chunks: u64, l: u64, i: u64) {
    if l == 0 {
        o.format_into("{}.c[{}]", x, i);
        return;
    }
    o.format_into("{}(", cn);
    reduce_tree(o, cn, x, chunks, l - 1, i);
    o.push_str(", ");
    reduce_tree(o, cn, x, chunks, l - 1, i + (chunks >> l));
    o.push_byte(b')');
}

// Whether C spelling `s` is a name or a member of one: reading it twice reads one value and runs
// nothing. (A literal stays bound: compared with an unsigned length, GCC's `-Wtype-limits` rejects
// `0 <= len`.)
// Whether `s` is an integer literal (`0ULL`, `16`): digits, then letters of a suffix.
const fn int_literal(s: str) bool {
    if s.len() == 0 || s.byte_at(0) < b'0' || s.byte_at(0) > b'9' {
        return false;
    }
    for i in 0..s.len() {
        let c = s.byte_at(i);
        if !(c >= b'0' && c <= b'9' || c >= b'a' && c <= b'z' || c >= b'A' && c <= b'Z') {
            return false;
        }
    }
    return true;
}

const fn plain_spelling(s: str) bool {
    if s.len() == 0 || s.byte_at(0) >= b'0' && s.byte_at(0) <= b'9' {
        return false;
    }
    for i in 0..s.len() {
        let c = s.byte_at(i);
        if !(c >= b'a' && c <= b'z' || c >= b'A' && c <= b'Z' || c >= b'0' && c <= b'9' || c == b'_' || c == b'.') {
            return false;
        }
    }
    return true;
}

// The unsigned lane type of `w` bytes.
const fn mask_bt_of(w: u64) BuiltinType {
    return switch w {
        1 => BT_U8,
        2 => BT_U16,
        4 => BT_U32,
        _ => BT_U64,
    };
}

// The bytes of lane type `bt`.
const fn lane_bytes(bt: BuiltinType) u64 {
    return switch bt {
        BT_I8 | BT_U8 => 1,
        BT_I16 | BT_U16 => 2,
        BT_I32 | BT_U32 | BT_F32 => 4,
        _ => 8,
    };
}
