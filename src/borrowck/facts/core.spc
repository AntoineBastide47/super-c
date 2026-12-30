// Borrow-check fact types, constants, memos, and conflict algebra.
import borrowck::facts::gen as *;
import borrowck::facts::owner as *;
import ast::ast as *;
import lexer::token as tok;
import module::loader as loader;
import ir::core as ir;
import borrowck::move_paths as mp;
import atomic;

/// Sentinel for an absent origin, point, local, or slot id in `BodyFacts`.
pub(package) const BF_NONE: u32 = 0xFFFFFFFF;

/// Loan kinds for `Loan.kind`.
pub(package) const LK_SHARED: u8 = 0;
pub(package) const LK_MUT: u8 = 1;
pub(package) const LK_RESERVED: u8 = 2; // two-phase `&mut` borrow before activation
pub(package) const LK_CAP: u8 = 3; // closure capture loan

/// Access kinds for `Access.kind` (`ACC_DEAD = 5` is defined in `borrowck::loans`).
pub(package) const ACC_READ: u8 = 0;
pub(package) const ACC_WRITE: u8 = 1;
pub(package) const ACC_MOVE: u8 = 2;
pub(package) const ACC_FREE: u8 = 3;
pub(package) const ACC_CAP: u8 = 4;
pub(package) const ACC_ACT: u8 = 6; // two-phase activation read

/// Init/move event kinds packed into the high byte of `Event.pk`.
pub(package) const EV_ASSIGN: u8 = 0;
pub(package) const EV_MOVE: u8 = 1;
pub(package) const EV_USE: u8 = 2;
pub(package) const EV_DEAD: u8 = 3;
pub(package) const EV_MOVE_CUT: u8 = 4; // move behind a cut (deref/index) place

/// Borrow loan issued into `origin` at `issued_at`, protecting `place` against conflicting accesses.
/// Linked per origin via `BodyFacts.origin_loans` / `loan_next`.
pub(package) struct Loan {
    pub(package) through: bool, // loan flows through an interior-mutable or reference-bearing container
    pub(package) pin: bool, // pinned reborrow loan that survives shallow reassignment
    pub(package) deref: bool, // issued by reborrowing behind a dereference projection
    pub(package) level: u8, // initial reference nesting depth `{0, 1, 2}` for `sd_level` propagation
    pub(package) place: ir::PlaceId, // borrowed place
    pub(package) kind: u8, // LK_SHARED, LK_MUT, LK_RESERVED, or LK_CAP
    pub(package) origin: u32, // receiving origin id in `BodyFacts`
    pub(package) issued_at: u32, // Core IR point where the loan is created
    pub(package) activated_at: u32, // activation point for LK_RESERVED two-phase borrows (or issued_at)
    pub(package) span: tok::Span,
}

/// Recorded read, write, move, free, or activation of `place` (or whole `local`) checked against
/// active loans at `point`.
pub(package) struct Access {
    pub(package) place: ir::PlaceId, // accessed place, or BF_NONE for whole-local storage death
    pub(package) local: u32, // base local id when `place == BF_NONE`
    pub(package) kind: u8, // ACC_* access kind
    pub(package) copy_out: bool, // shallow copy of a non-borrow-carrying value
    pub(package) def: bool, // write defines the place completely (kills overwritten interior loans)
    pub(package) point: u32, // Core IR program point
    pub(package) span: tok::Span,
}

/// 4-bit subset-edge level transformers mapping reference nesting depth `{0, 1}` (2 bits each);
/// level 2 is absorbing and `SD_DROP` (3) discards the loan along the edge.
pub(package) const SD_DROP: u8 = 3;
pub(package) const SD_KEEP: u8 = 4;
pub(package) const SD_DEREF: u8 = 3;
pub(package) const SD_DEREF2: u8 = 15;
pub(package) const SD_REF: u8 = 9;
pub(package) const SD_SAT: u8 = 10;
pub(package) const SD_KEEP_SAT: u8 = 8;

/// Apply 4-bit edge transformer `e` to reference level `d` (level >= 2 saturates at 2).
pub(package) const fn sd_level(e: u8, d: u32) u32 {
    if d >= 2 {
        return 2;
    }
    return e >> (2 * d) as u8 & 3u8;
}

pub(package) const fn sd_then(a: u8, b: u8) u8 {
    let mut r: u8 = 0;
    for d in 0..2u32 {
        let x = sd_level(a, d);
        let y = if x == SD_DROP as u32 {
            SD_DROP as u32
        } else {
            sd_level(b, x)
        };
        r = r | y as u8 << (2 * d) as u8;
    }
    return r;
}

pub(package) const fn sd_lift(k: u32) u8 {
    if k == 0 {
        return SD_KEEP;
    }
    if k == 1 {
        return SD_REF;
    }
    return SD_SAT;
}

pub(package) const fn sd_sink(k: u32) u8 {
    if k == 0 {
        return SD_KEEP;
    }
    if k == 1 {
        return SD_DEREF;
    }
    return SD_DEREF2;
}

pub(package) const fn sd_unlift(e: u8, k: u32) u8 {
    let mut r: u8 = 0;
    for d in 0..2u32 {
        let x = sd_level(e, d);
        let y = if x == SD_DROP as u32 || x == 2 {
            x
        } else if x >= k {
            x - k
        } else {
            0u32
        };
        r = r | y as u8 << (2 * d) as u8;
    }
    return r;
}

pub(package) const fn sd_keeps(e: u8) bool {
    return sd_level(e, 0) == 0;
}

pub(module) const ELIDED_TOK: u64 = 1u64 << 62;

pub(module) const STATIC_PARAMS_MAX: u32 = 28;

/// Cached per-callee signature summary computed once per `(module, def)` by `Owner::call_sig`.
/// Bit-packs receiver/free/elision flags, per-parameter `'static` tags, outlives relation id, and
/// return lifetime token slice into `Owner.tok_pool`.
pub(package) struct CallSig {
    pub(package) fl: u64, // low 8b: recv/free/elide flags; bits [8..64): 2b static-kind per param
    pub(package) rel: u64, // interned outlives relation id in `Owner`
    pub(package) rbeh: u64, // bitmask of return lifetime positions located behind a reference
    pub(package) rtok: u64, // packed `tok_pool_start << 16 | len` for return lifetime tokens
    pub(package) lts: u64, // bitmask of parameters carrying explicit or implicit lifetimes
}

/// Directed Polonius-style origin-subset constraint `from <: to` active at `point` with 4-bit
/// reference-depth transformer `delta` (`SD_*`).
pub(package) struct SubsetAt {
    pub(package) from: u32,
    pub(package) to: u32,
    pub(package) point: u32,
    pub(package) delta: u8, // 4-bit `SD_*` level transformer
}

/// Deferred store-through-reference edge resolved during `Gen::finish` once indirect target origins
/// are known (handles storing borrows into `&mut T`, interior-mutable containers, and closure envs).
pub(package) struct StoreVia {
    pub(package) from: u32, // source origin being stored
    pub(package) via: u32, // pointer/reference or closure origin through which the store occurs
    pub(package) point: u32, // Core IR point of the store
    pub(package) e: u8, // source `SD_*` level transformer
    pub(package) te: u8, // target `SD_*` level transformer
    pub(package) inner: bool, // store writes behind an extra reference indirection
    pub(package) more: u8, // additional nested reference depth to lift
    pub(package) cnode: NodeId, // closure AST node when storing through a closure capture (or NODE_NONE)
    pub(package) caps: u64, // bitmask of closure captures reachable by the store
}

extend StoreVia {
    pub(module) const fn plain(from: u32, via: u32, point: u32, e: u8, te: u8, inner: bool, more: u8) StoreVia {
        return StoreVia {
            from: from,
            via: via,
            point: point,
            e: e,
            te: te,
            inner: inner,
            more: more,
            cnode: NODE_NONE,
            caps: 0,
        };
    }

    pub(module) const fn with_cap(
        from: u32,
        via: u32,
        point: u32,
        e: u8,
        te: u8,
        inner: bool,
        more: u8,
        cnode: NodeId,
        caps: u64,
    ) StoreVia {
        return StoreVia {
            from: from,
            via: via,
            point: point,
            e: e,
            te: te,
            inner: inner,
            more: more,
            cnode: cnode,
            caps: caps,
        };
    }
}

/// Associates a closure construction loan or capture subset edge with `(closure node, capture index k)`
/// so `Gen::finish` routes indirect stores into closure environments only to matching captures.
pub(package) struct CapTag {
    pub(package) loan: u32, // capture loan id, or BF_NONE for a value-capture subset edge
    pub(package) from: u32,
    pub(package) to: u32,
    pub(package) node: NodeId, // closure AST node
    pub(package) k: u32, // capture index inside closure env
}

pub(module) const INTERIOR_BUSY: u64 = 1u64 << 63;

pub(module) const MB_STATIC: u8 = 1;
pub(module) const MB_THROUGH: u8 = 2;

/// Deferred drop-observability record for `ST_STORAGE_DEAD` on a local whose destructor may observe
/// borrowed data; patched into `luse` or `dead_free` after move dataflow decides whether the drop runs.
pub(package) struct DropUse {
    pub(package) block: u32,
    pub(package) slot: u32, // liveness slot (local id or dedicated closure `drop_slot`)
    pub(package) path: u32, // root move-path id queried against `MoveFlow`
    pub(package) point: u32,
    pub(package) access: u32, // index into `BodyFacts.accesses` suppressed if drop is dead
    pub(package) seen: bool, // true if `slot` was already defined earlier in `block`
}

/// Loan invalidation event emitted when a borrowed local or owning place is overwritten or killed.
pub(package) struct KillAt {
    pub(package) loan: u32,
    pub(package) point: u32,
}

/// Call-site aliasing conflict between two argument indices (`first`, `second`) borrowing the same
/// place incompatibly within one call terminator.
pub(package) struct ArgClash {
    pub(package) span: tok::Span,
    pub(package) first: u8,
    pub(package) second: u8,
}

/// Packed init/move event (`pk = kind << 24 | path_id`); sized to 16 bytes for cache density.
pub(package) struct Event {
    pub(package) pk: u32,
    pub(package) point: u32,
    pub(package) span: tok::Span,
}

static_assert(sizeof(Event) == 16, "Event is deliberately packed to a quarter cache line");

pub(package) const fn ev(kind: u8, path: u32, point: u32, span: tok::Span) Event {
    return Event { pk: kind as u32 << 24 | path, point: point, span: span };
}

extend Event {
    pub(package) const fn kind(self: &Self) u8 {
        return (self.pk >> 24) as u8;
    }

    pub(package) const fn path(self: &Self) u32 {
        return self.pk & 0xFFFFFF;
    }
}

/// Generated borrow/move facts for one `CoreBody`; rebuilt in place via `Owner::generate_into`.
pub(package) struct BodyFacts {
    pub(package) npoints: u32,
    pub(package) nmoves: u32,
    pub(package) block_base: Vector<u32>,
    pub(package) norigins: u32,
    pub(package) nuniversal: u32,
    pub(package) local_origin: Vector<u32>,
    pub(package) origin_local: Vector<u32>,
    pub(package) uni_name: Vector<tok::Span>,
    pub(package) named: Vector<u64>,
    pub(package) arg_universal: Vector<u32>,
    pub(package) ret_origin: Vector<u32>,
    pub(package) loans: Vector<Loan>,
    pub(package) origin_loans: Vector<u32>,
    pub(package) loan_next: Vector<u32>,
    pub(package) subsets: Vector<SubsetAt>,
    pub(package) accesses: Vector<Access>,
    pub(package) kills: Vector<KillAt>,
    pub(package) clashes: Vector<ArgClash>,
    pub(package) events: Vector<Event>,
    pub(package) ev_start: Vector<u32>,
    pub(package) mev: Vector<Event>,
    pub(package) mev_start: Vector<u32>,
    pub(package) rep_blk: Vector<bool>,
    pub(package) easy_blk: Vector<bool>,
    pub(package) easy_use: Vector<u64>,
    pub(package) freed: Vector<u32>,
    pub(package) observed: Vector<bool>,
    pub(package) cuts: Vector<u64>,
    pub(package) ewords: u32,
    pub(package) nlive: u32,
    pub(package) drop_slot: Vector<u32>,
    pub(package) drop_origin: Vector<u32>,
    pub(package) lwords: u32,
    pub(package) luse: Vector<u64>,
    pub(package) ldef: Vector<u64>,
    pub(package) drop_uses: Vector<DropUse>,
    pub(package) dead_free: Vector<u32>,
}

// Generic type-parameter substitution entry pushed during recursive `Owner::owns`/`carries`/`observes` walks.
pub(module) struct OwnSubst {
    pub(package) pmod: ModuleId, // generic parameter declaring module
    pub(package) pdecl: NodeId, // generic parameter AST node
    pub(package) amod: ModuleId, // concrete argument module
    pub(package) aty: TypeId, // concrete argument type
    pub(package) f0: u32, // caller substitution frame start slice
    pub(package) f1: u32, // caller substitution frame end slice
}

pub(module) const BUSY_NONE: i64 = 0x7FFFFFFFFFFFFFFFi64;
pub(module) const BUSY_CUT: i64 = -1i64;
pub(module) const BUSY_HIT: i64 = -2i64;
pub(module) const WALK_DEPTH_MAX: u32 = 64;
pub(module) const COPY_CLOSURE_MAX: usize = 16;

/// Cross-body ownership, borrow-carrying, variance, and lifetime-relation memo cache.
/// Ownership: `pkg` (and optional `shared`) must outlive `Owner`.
pub(package) struct Owner {
    pub(package) pkg: *const loader::Package,
    pub(package) slice_mut: DefId,
    pub(package) slice: DefId,
    pub(package) str_def: DefId,
    pub(module) free_ext: Map<u64, u64>,
    pub(module) ext_built: bool,
    pub(module) owns_arr: Vector<Vector<u64>>,
    pub(module) carry_arr: Vector<Vector<u64>>,
    pub(module) obs_arr: Vector<Vector<u64>>,
    pub(module) busy: Vector<u64>,
    pub(module) low: i64,
    pub(module) at: DefId,
    pub(module) subst: Vector<OwnSubst>,
    pub(module) tys: Vector<TypeId>,
    pub(package) call_sigs: Map<u64, CallSig>,
    pub(package) gen_sigs: Map<u64, TypeId>,
    pub(package) gen_cls: Map<u64, u64>,
    pub(package) gen_cls_pool: Vector<u8>,
    pub(package) cap_reach: Map<u64, u64>,
    pub(package) cap_reach_pool: Vector<u64>,
    pub(package) cap_keep: Map<u64, u64>,
    pub(package) res_deep: Map<u64, bool>,
    pub(package) kinds_memo: Map<u64, u64>,
    pub(package) kinds_pool: Vector<u8>,
    pub(package) tok_memo: Map<u64, u64>,
    pub(package) beh_memo: Map<u64, u64>,
    pub(package) tok_pool: Vector<u64>,
    pub(module) rel_memo: Map<u64, u64>,
    pub(module) rel_pool: Vector<u64>,
    pub(module) sc_assign_sites: Vector<KillSite>,
    pub(module) sc_seen: Vector<u64>,
    pub(package) sc_kinds: Vector<u8>,
    pub(package) sc_ptyn: Vector<NodeId>,
    pub(package) sc_tys: Vector<TypeId>,
    pub(package) sc_lb_start: Vector<u32>,
    pub(package) sc_lb_flat: Vector<u32>,
    pub(package) sc_curp: Vector<u32>,
    pub(package) sc_tok_a: Vector<u64>,
    pub(package) sc_tok_b: Vector<u64>,
    pub(package) sc_tok_r: Vector<u64>,
    pub(package) sc_tok_c: Vector<u64>,
    pub(package) sc_stat: Vector<u64>,
    pub(package) sc_stores: Vector<StoreVia>,
    pub(package) sc_visit: Vector<u64>,
    pub(package) sc_ties: Vector<u64>,
    pub(package) sc_istores: Vector<StoreVia>,
    pub(module) unsafe_cell: DefId,
    pub(module) interior_memo: Map<u64, u64>,
    pub(module) cell_memo: Map<u64, bool>,
    pub(module) var_memo: Map<u64, u64>,
    pub(package) shared: *const SharedMemos,
}

/// Lock-free 2-bit per-type memo table (`0 = unknown, 1 = false, 2 = true`) shared across parallel
/// borrowck workers for `owns`, `carries`, and `observes` queries. Buffers are fixed-size after `new`.
pub(package) struct SharedMemos {
    gwords: UnsafeCell<Vector<u64>>,
    gw: usize,
    words: UnsafeCell<Vector<u64>>,
    at: Vector<usize>,
    n: Vector<usize>,
}

extend SharedMemos {
    pub(package) fn new(p: &loader::Package) SharedMemos {
        let nm = p.modules.len();
        let mut gw: usize = 0;
        let mut at = Vector::<usize>::with_capacity(nm);
        let mut n = Vector::<usize>::with_capacity(nm);
        let mut total: usize = 0;
        for m in 0..nm {
            let mut w: usize = 0;
            if p.modules.at(m).has_ast {
                let a = p.module_ast_const(m as ModuleId);
                if gw == 0 {
                    if let Some(g) = a.gt_ref() {
                        gw = (g.len() + 31) / 32;
                    }
                }
                w = (a.pool.len() + 31) / 32;
            }
            at.push(total);
            n.push(w);
            total += 3 * w;
        }
        let mut gwords = Vector::<u64>::with_capacity(3 * gw);
        gwords.resize_default(3 * gw);
        let mut words = Vector::<u64>::with_capacity(total);
        words.resize_default(total);
        return SharedMemos {
            gwords: UnsafeCell::<Vector<u64>>::new(gwords),
            gw: gw,
            words: UnsafeCell::<Vector<u64>>::new(words),
            at: at,
            n: n,
        };
    }
}

pub(module) const fn memo_words_for(a: &Ast, global: bool) usize {
    if global {
        if let Some(g) = a.gt_ref() {
            return (g.len() + 31) / 32;
        }
    }
    return (a.pool.len() + 31) / 32;
}

@always_inline
const fn shared_word(sh: *const SharedMemos, k: usize, mid: ModuleId, i: usize, global: bool) *mut u64 {
    if sh == null {
        return null;
    }
    // Safety: non-null `sh` outlives all workers; `gwords`/`words` have fixed length from `SharedMemos::new`
    // and index bounds (`i >> 5 < gw` or `s.n[m]`, `k < 3`) keep the returned pointer in bounds.
    let s = unsafe &*sh;
    if global {
        if i >> 5 >= s.gw {
            return null;
        }
        let base = unsafe (*s.gwords.get()).as_mut_ptr();
        return unsafe (base + k * s.gw + (i >> 5));
    }
    let m = mid as usize;
    if i >> 5 >= s.n[m] {
        return null;
    }
    let off = s.at[m] + k * s.n[m] + (i >> 5);
    let base = unsafe (*s.words.get()).as_mut_ptr();
    return unsafe (base + off);
}

@always_inline
pub(module) const fn cache_get(
    arr: &mut Vector<Vector<u64>>,
    sh: *const SharedMemos,
    k: usize,
    mid: ModuleId,
    ty: TypeId,
    global: bool,
) i32 {
    let i = if global {
        ty as usize
    } else {
        (ty & TYPE_PROV_MASK) as usize
    };
    let w = shared_word(sh, k, mid, i, global);
    if w != null {
        // Safety: `w` is an aligned in-bounds `u64` slot updated only by monotone atomic ORs.
        return (unsafe atomic::load_u64(w, 0) >> (i & 31) as u64 * 2 & 3) as i32 - 1;
    }
    let slot = if global {
        0usize
    } else {
        mid as usize + 1
    };
    if arr.len() <= slot {
        return -1;
    }
    return memo2_get(arr.at(slot), i);
}

@always_inline
pub(module) fn cache_set(
    arr: &mut Vector<Vector<u64>>,
    sh: *const SharedMemos,
    k: usize,
    mid: ModuleId,
    ty: TypeId,
    global: bool,
    r: bool,
    words: usize,
) {
    let i = if global {
        ty as usize
    } else {
        (ty & TYPE_PROV_MASK) as usize
    };
    let w = shared_word(sh, k, mid, i, global);
    if w != null {
        let val: u64 = if r {
            2
        } else {
            1
        };
        // Safety: `w` is an aligned in-bounds `u64` slot; 2-bit entry transitions monotonically from 0 to 1 or 2.
        let _ = unsafe atomic::or_u64(w, val << (i & 31) as u64 * 2, 0);
        return;
    }
    let slot = if global {
        0usize
    } else {
        mid as usize + 1
    };
    while arr.len() <= slot {
        arr.push(Vector::<u64>::new());
    }
    let v = arr.index_mut(slot);
    if v.capacity() == 0 {
        v.reserve_exact(words);
    }
    memo2_set(v, i, r);
}

pub(package) fn bucket_loans_by_base(
    b: &ir::CoreBody,
    loans: &Vector<Loan>,
    start: &mut Vector<u32>,
    flat: &mut Vector<u32>,
    cur: &mut Vector<u32>,
) {
    let nlc = b.locals_len();
    start.truncate(0);
    start.resize_default(nlc + 1);
    for l in 0..loans.len() {
        let base = b.place(loans.at(l).place).base as usize;
        start.set(base + 1, start[base + 1] + 1);
    }
    cur.truncate(0);
    for i in 0..nlc {
        start.set(i + 1, start[i + 1] + start[i]);
        cur.push(start[i]);
    }
    flat.truncate(0);
    flat.resize_default(loans.len());
    for l in 0..loans.len() {
        let base = b.place(loans.at(l).place).base as usize;
        flat.set(cur[base] as usize, l as u32);
        cur.set(base, cur[base] + 1);
    }
}

pub(module) const fn static_tok() u64 {
    return 1u64 << 63 | fnv("'static") & 0x7FFFFFFFFFFFFFFF;
}

pub(module) const fn lt_class_hit(cls: &Vector<u8>, k: usize, tk: u64) bool {
    let c = (tk >> 32 & 255) as u8;
    if c == LC_OUTER {
        return k as u64 == (tk & 0xFFFFFFFF);
    }
    return cls[k] == c;
}

pub(module) const fn lt_meet(ca: &Vector<u8>, a0: u32, a1: u32, cb: &Vector<u8>, b0: u32, b1: u32) bool {
    for i in a0..a1 {
        for j in b0..b1 {
            if i as usize < ca.len() && j as usize < cb.len() && ca[i as usize] >= LC_GROUP && ca[i as usize] == cb[j as usize] {
                return true;
            }
        }
    }
    return false;
}

pub(module) const fn lt_meet_where(cls: &Vector<u8>, s0: u32, s1: u32, base: u32, reach: &Vector<bool>) bool {
    for k in 0..reach.len() {
        if reach[k] && lt_meet(cls, s0, s1, cls, base + k as u32, base + k as u32 + 1) {
            return true;
        }
    }
    return false;
}

pub(module) fn rel_push(out: &mut Vector<u64>, sup: u64, sub: u64) {
    if sup != 0 && sub != 0 && sup != sub {
        out.push(sup);
        out.push(sub);
    }
}

pub(module) const fn tokens_meet(a: &Vector<u64>, b: &Vector<u64>) bool {
    for x in 0..a.len() {
        if b.contains(&a[x]) {
            return true;
        }
    }
    return false;
}

/// Per-body fact generator state wrapping `BodyFacts` and transient resolution buffers (`stores`,
/// `ties`, `cap_tags`, `assign_sites`) flushed into final subset/kill facts by `finish`.
pub(package) struct Gen {
    pub(package) ow: *mut Owner,
    pub(package) b: *const ir::CoreBody,
    pub(package) mf: *const mp::MoveForest,
    pub(package) f: BodyFacts,
    pub(package) assign_sites: Vector<KillSite>,
    pub(package) cur_block: u32,
    pub(package) ghost: Vector<u64>, // bitset of ghost/spec basic blocks excluded from runtime checks
    pub(package) in_ghost: bool,
    pub(package) in_caps: bool, // true while reading by-value closure capture operands
    pub(package) calling: bool, // true while reading call/assert/binary operands
    pub(package) plain_copy: bool,
    pub(package) no_drop: bool,
    pub(package) copy_out: bool,
    pub(package) loans: bool, // false skips loan/origin/subset fact emission for loan-free bodies
    pub(package) seen: Vector<u64>, // per-block liveness kill mask (`ldef` tracking)
    pub(package) stores: Vector<StoreVia>,
    pub(package) ties: Vector<u64>, // packed `arg_origin << 32 | ret_origin` interior-mutable ties
    pub(package) istores: Vector<StoreVia>,
    pub(package) cap_ph: Vector<u32>, // closure capture local origin -> universal placeholder origin
    pub(package) cap_tags: Vector<CapTag>,
    pub(package) ext: NodeId,
    pub(package) ext_mod: ModuleId,
    pub(package) rel: u64,
    pub(package) pre_v: Vector<u64>,
}

/// Assignment or storage-dead point recorded during `walk` so `finish` emits `KillAt` facts for
/// every loan whose borrowed place is overwritten at `point`.
pub(package) struct KillSite {
    pub(package) place: ir::PlaceId, // overwritten place, or BF_NONE for whole-local storage death
    pub(package) local: u32,
    pub(package) point: u32,
}

extend BodyFacts {
    pub(package) const fn empty() BodyFacts {
        return BodyFacts {};
    }

    pub(package) const fn scratch_bytes(self: &Self) u64 {
        return (self.block_base.capacity() * sizeof(u32) + self.local_origin.capacity() * sizeof(u32) + self.origin_local.capacity() * sizeof(u32) + self.uni_name.capacity() * sizeof(tok::Span) + self.named.capacity() * sizeof(u64) + self.arg_universal.capacity() * sizeof(u32) + self.ret_origin.capacity() * sizeof(u32) + self.loans.capacity() * sizeof(Loan) + (self.origin_loans.capacity() + self.loan_next.capacity()) * sizeof(u32) + self.subsets.capacity() * sizeof(SubsetAt) + self.accesses.capacity() * sizeof(Access) + self.kills.capacity() * sizeof(KillAt) + self.clashes.capacity() * sizeof(ArgClash) + self.events.capacity() * sizeof(Event) + self.ev_start.capacity() * sizeof(u32) + self.mev.capacity() * sizeof(Event) + self.mev_start.capacity() * sizeof(u32) + self.rep_blk.capacity() * sizeof(bool) + self.easy_blk.capacity() * sizeof(bool) + self.easy_use.capacity() * sizeof(u64) + self.freed.capacity() * sizeof(u32) + self.observed.capacity() * sizeof(bool) + (self.drop_slot.capacity() + self.drop_origin.capacity()) * sizeof(u32) + self.cuts.capacity() * sizeof(u64) + self.luse.capacity() * sizeof(u64) + self.ldef.capacity() * sizeof(u64) + self.drop_uses.capacity() * sizeof(DropUse) + self.dead_free.capacity() * sizeof(u32)) as u64;
    }

    pub(package) fn drop_use(self: &mut Self, i: usize, runs: bool) {
        let du = *self.drop_uses.at(i);
        if !runs {
            self.dead_free.push(du.access);
            return;
        }
        if !du.seen {
            let k = du.block as usize * self.lwords as usize + (du.slot / 64) as usize;
            self.luse.set(k, self.luse[k] | 1u64 << (du.slot & 63) as u64);
        }
    }

    pub(package) fn reset(self: &mut Self) {
        self.npoints = 0;
        self.nmoves = 0;
        self.norigins = 0;
        self.nuniversal = 0;
        self.ewords = 0;
        self.nlive = 0;
        self.lwords = 0;
        self.block_base.truncate(0);
        self.local_origin.truncate(0);
        self.origin_local.truncate(0);
        self.uni_name.truncate(0);
        self.named.truncate(0);
        self.arg_universal.truncate(0);
        self.ret_origin.truncate(0);
        self.loans.truncate(0);
        self.origin_loans.truncate(0);
        self.loan_next.truncate(0);
        self.subsets.truncate(0);
        self.accesses.truncate(0);
        self.kills.truncate(0);
        self.clashes.truncate(0);
        self.events.truncate(0);
        self.ev_start.truncate(0);
        self.mev.truncate(0);
        self.mev_start.truncate(0);
        self.rep_blk.truncate(0);
        self.easy_blk.truncate(0);
        self.easy_use.truncate(0);
        self.freed.truncate(0);
        self.observed.truncate(0);
        self.drop_slot.truncate(0);
        self.drop_origin.truncate(0);
        self.cuts.truncate(0);
        self.luse.truncate(0);
        self.ldef.truncate(0);
        self.drop_uses.truncate(0);
        self.dead_free.truncate(0);
    }
}

pub(package) const fn places_conflict(b: &ir::CoreBody, a: ir::PlaceId, c: ir::PlaceId) bool {
    let pa = b.place(a);
    let pc = b.place(c);
    if pa.base != pc.base {
        return false;
    }
    let n = pa.proj_len.min(pc.proj_len);
    for i in 0..n {
        let ea = b.proj(pa.proj_start + i);
        let ec = b.proj(pc.proj_start + i);
        if ea.kind != ec.kind {
            return true;
        }
        if ea.kind == ir::PJ_FIELD && ea.data == ir::IR_NONE && ea.sub == NODE_NONE {
            return false;
        }
        if ea.kind == ir::PJ_FIELD && (ea.data == ir::PJ_UNION_FIELD || ec.data == ir::PJ_UNION_FIELD) {
            return true;
        }
        if ea.kind == ir::PJ_FIELD && ir::fields_differ(&ea, &ec) {
            return false;
        }
        if (ea.kind == ir::PJ_DOWNCAST || ea.kind == ir::PJ_INDEX_CONST) && (ea.data != ec.data || ea.sub != ec.sub) {
            return false;
        }
    }
    return true;
}

lemma bf_sd_level_canonical(e: u8, d: u32)
    ensures d >= 2 ==> sd_level(e, d) == 2
    ensures sd_level(SD_KEEP, 0) == 0 && sd_level(SD_KEEP, 1) == 1
    ensures sd_level(SD_DEREF, 0) == SD_DROP && sd_level(SD_DEREF, 1) == 0
    ensures sd_level(SD_DEREF2, 0) == SD_DROP && sd_level(SD_DEREF2, 1) == SD_DROP
    ensures sd_level(SD_REF, 0) == 1 && sd_level(SD_REF, 1) == 2
    ensures sd_level(SD_SAT, 0) == 2 && sd_level(SD_SAT, 1) == 2
    ensures sd_level(SD_KEEP_SAT, 0) == 0 && sd_level(SD_KEEP_SAT, 1) == 2
{}

lemma bf_sd_then_action(a: u8, b: u8, d: u32)
    requires d <= 2
    ensures sd_level(sd_then(a, b), d) == if sd_level(a, d) == SD_DROP {
        3u32
    } else {
        sd_level(b, sd_level(a, d))
    }
{}

lemma bf_sd_then_identity(e: u8)
    requires e < 16
    ensures sd_then(SD_KEEP, e) == e
    ensures sd_then(e, SD_KEEP) == e
{}

@prove_exhaustive
lemma bf_sd_then_assoc(a: u8, b: u8, c: u8)
    requires a < 16 && b < 16 && c < 16
    ensures sd_then(sd_then(a, b), c) == sd_then(a, sd_then(b, c))
{}

lemma bf_sd_lift_sink_unlift(k: u32)
    ensures sd_level(sd_then(SD_REF, SD_DEREF), 0) == 0
    ensures sd_level(sd_then(SD_REF, SD_DEREF), 1) == 2
    ensures sd_level(sd_unlift(SD_REF, 1), 0) == 0 && sd_level(sd_unlift(SD_REF, 1), 1) == 2
    ensures sd_keeps(SD_KEEP) && sd_keeps(SD_KEEP_SAT) && !sd_keeps(SD_DEREF) && !sd_keeps(SD_REF)
    ensures k >= 2 ==> sd_lift(k) == SD_SAT && sd_sink(k) == SD_DEREF2
{}

lemma bf_event_pack_roundtrip(kind: u8, path: u32, point: u32, sp: tok::Span)
    requires path <= 0xFFFFFFu32
    ensures ev(kind, path, point, sp).kind() == kind
    ensures ev(kind, path, point, sp).path() == path
{}
