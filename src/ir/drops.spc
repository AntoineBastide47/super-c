// Drop elaboration: destruction becomes a Core IR property. The storage markers the
// lowerer already places at every scope exit (including early returns, break, and continue) ARE the
// lexical drop points; this pass classifies each one against the move/init dataflow -- unconditional,
// flag-guarded, per-field after a partial move, or omitted -- and rewrites the body so each
// elaborated drop is an explicit `Drop(place)` terminator. The borrow pass runs it on every body it
// keeps, over the move facts and dataflow it already built (`flow_ir::bc_elaborate`), so the kept
// body is the elaborated one; emission elaborates only the bodies it lowers itself (per-instance
// re-lowerings and wrappers) and never a body twice (`CoreBody.elaborated`). `verify_drops` is the
// validation build's independent check of an elaborated body.
import ast::ast as *;
import lexer::token as tok;
import ir::core as ir;
import borrowck::move_paths as mp;
import borrowck::facts as bf;
import borrowck::dataflow as df;
import utils::bits as bits;

/// Drop classifications.
pub(package) const DK_UNCOND: u8 = 0;
pub(package) const DK_COND: u8 = 1; // reachable with differing init states: one flag guards the free
pub(package) const DK_FIELD: u8 = 2; // partial move upstream: this entry drops one still-owned sub-place
pub(package) const DK_OVER: u8 = 3; // assignment overwrites an initialized value: free it first (path = PlaceId)
pub(package) const DK_OVERC: u8 = 4; // overwrite of a maybe-moved value: the local's flag guards the free
pub(package) const DK_FIELD_COND: u8 = 5; // partial move upstream: this entry drops a maybe-held sub-place guarded by a per-path flag

pub(package) struct DropAt {
    pub(package) local: u32,
    pub(package) path: u32, // move path (root for whole-value drops)
    pub(package) kind: u8,
    pub(package) stmt: u32, // the storage marker's statement index (body order)
    pub(package) block: u32,
    // DK_FIELD of a member no place names (`path` is the root): its projection's `data` and `sub`
    // (a named field's decl, or the positional index) and its declared type.
    pub(package) fdata: u32,
    pub(package) fsub: NodeId,
    pub(package) fty: TypeId,
}

const fn drop_at(local: u32, path: u32, kind: u8, stmt: u32, block: u32) DropAt {
    return DropAt {
        local: local,
        path: path,
        kind: kind,
        stmt: stmt,
        block: block,
        fdata: 0,
        fsub: NODE_NONE,
        fty: TYPE_NONE,
    };
}

/// A MOVE event of a root local's path (stmt 0xFFFFFFFF = at the block's terminator).
pub(package) struct MoveAt {
    pub(package) local: u32,
    pub(package) path: u32,
    pub(package) stmt: u32,
    pub(package) block: u32,
}

const fn path_is_ancestor(forest: &mp::MoveForest, anc: u32, mut p: u32) bool {
    while p != mp::MP_NONE {
        if p == anc {
            return true;
        }
        p = forest.parent[p as usize];
    }
    return false;
}

const fn path_overlaps(forest: &mp::MoveForest, a: u32, b: u32) bool {
    return path_is_ancestor(forest, a, b) || path_is_ancestor(forest, b, a);
}

pub(package) struct Schedule {
    pub(package) drops: Vector<DropAt>,
    /// The MOVE events: the rewrite turns them into flag clears so guarded drops test real state.
    pub(package) moves: Vector<MoveAt>,
}

// Overwrite classification of an assignment target: 2 = fully tracked (dataflow decides),
// 1 = the chain's only cuts are REFERENCE derefs (the checker guarantees an initialized
// referent: overwrite frees unconditionally), 0 = raw-pointer or index storage (never
// auto-free: fresh allocations and array literals write through these before values exist).
fn place_over_class(a: &Ast, b: &ir::CoreBody, pl: &ir::Place) u8 {
    let mut cur = b.local(pl.base).ty;
    let mut cls: u8 = 2;
    for i in 0..pl.proj_len {
        let pr = b.proj(pl.proj_start + i);
        if pr.kind == ir::PJ_DEREF {
            if cur == TYPE_NONE || a.type_at(cur).kind != TypeKind::TYPE_REFERENCE {
                return 0; // raw-pointer storage: unsafe writes never auto-free
            }
            cls = 1;
        } else if pr.kind == ir::PJ_INDEX_CONST || pr.kind == ir::PJ_INDEX_OP {
            if cur == TYPE_NONE || a.type_at(cur).kind == TypeKind::TYPE_POINTER {
                return 0;
            }
            cls = 1; // container/array element: the tracked ancestor's init bit decides
        } else if pr.kind == ir::PJ_DOWNCAST {
            return 0;
        }
        cur = pr.ty;
    }
    return cls;
}

fn push_block_succs(b: &ir::CoreTables, bi: usize, out: &mut Vector<u32>) {
    out.truncate(0);
    let t = b.blocks.at(bi).term;
    if t.kind == ir::TM_GOTO || t.kind == ir::TM_CALL || t.kind == ir::TM_ASSERT || t.kind == ir::TM_DROP {
        if t.t0 != ir::IR_NONE {
            out.push(t.t0);
        }
    } else if t.kind == ir::TM_SWITCH {
        for i in 0..t.sw_len {
            let tgt = (b.switch_pool[(t.sw_start + i) as usize] & 0xFFFFFFFFu64) as u32;
            out.push(tgt);
        }
        if t.t0 != ir::IR_NONE {
            out.push(t.t0);
        }
    }
}

fn push_body_succs(b: &ir::CoreBody, bi: usize, out: &mut Vector<u32>) {
    out.truncate(0);
    let t = b.block(bi as u32).term;
    if t.kind == ir::TM_GOTO || t.kind == ir::TM_CALL || t.kind == ir::TM_ASSERT || t.kind == ir::TM_DROP {
        if t.t0 != ir::IR_NONE {
            out.push(t.t0);
        }
    } else if t.kind == ir::TM_SWITCH {
        for i in 0..t.sw_len {
            let tgt = (b.switch_pair((t.sw_start + i) as usize) & 0xFFFFFFFFu64) as u32;
            out.push(tgt);
        }
        if t.t0 != ir::IR_NONE {
            out.push(t.t0);
        }
    }
}

// 2-bit flat lattice for exact runtime drop-flag constant propagation (join is bitwise `|`).
const FL_BOT: u8 = 0; // unreachable
const FL_FALSE: u8 = 1; // definitely false on every reaching path
const FL_TRUE: u8 = 2; // definitely true on every reaching path
const FL_TOP: u8 = 3; // may be false or true (runtime flag required)

// Effective per-block flag write codes for `insert_drops` coalescing and dead-store elimination.
const FW_NONE: u8 = 0;
const FW_FALSE: u8 = 1;
const FW_TRUE: u8 = 2;

// A tuple member's fdecl is a bare type node (not NODE_FIELD); its move path is keyed positionally.
fn tuple_member_child(ow: &bf::Owner, forest: &mp::MoveForest, root: u32, m: ModuleId, fdecl: NodeId, idx: u32) u32 {
    if fdecl != NODE_NONE && ow.p().module_ast_const(m).at_const(fdecl).kind != NodeKind::NODE_FIELD {
        return forest.tuple_child(root, idx);
    }
    return forest.field_child(root, fdecl);
}

/// The elaboration's schedule plus every per-body temporary, pooled by the driver: one instance
/// rebuilds in place per body, so elaboration allocates nothing on the steady state.
pub(package) struct ElabCtx {
    pub(package) sched: Schedule,
    pub(package) mi: Vector<u64>,
    pub(package) di: Vector<u64>,
    pub(package) mm: Vector<u64>,
    pub(package) scratch: Vector<u32>,
    pub(package) sub: Vector<u32>,
    // insert_drops scratch (see there).
    pub(package) ins_cond_l: Vector<u32>,
    pub(package) ins_cond_f: Vector<u32>,
    pub(package) ins_clr_at: Vector<u32>,
    pub(package) ins_clr_fl: Vector<u32>,
    pub(package) ins_flag: Vector<u32>,
    pub(package) ins_off: Vector<u32>,
    pub(package) ins_idx: Vector<u32>,
    pub(package) ins_fill: Vector<u32>,
    // The aggregate field lists a partial move's per-field drops enumerate.
    pub(package) fdecls: Vector<NodeId>,
    pub(package) ftys: Vector<TypeId>,
    // Reachable cut-move locals, cut-store re-arms, and drop-flag optimization scratch.
    pub(package) cut_locals: Vector<u64>,
    pub(package) cut_sets: Vector<MoveAt>,
    pub(package) fl_in: Vector<u8>,
    pub(package) fl_cur: Vector<u8>,
    pub(package) fl_val: Vector<u8>,
    pub(package) fl_sp: Vector<tok::Span>,
    pub(package) fl_work: Vector<u32>,
    pub(package) fl_queued: Vector<bool>,
    pub(package) fl_succ: Vector<u32>,
    pub(package) fl_pred_off: Vector<u32>,
    pub(package) fl_pred: Vector<u32>,
    pub(package) fl_use: Vector<u64>,
    pub(package) fl_def: Vector<u64>,
    pub(package) fl_live_in: Vector<u64>,
    pub(package) fl_live_out: Vector<u64>,
    pub(package) blk_tail: Vector<u32>,
    pub(package) mv_off: Vector<u32>,
    pub(package) cs_off: Vector<u32>,
}

extend ElabCtx {
    pub(package) const fn empty() ElabCtx {
        return ElabCtx {};
    }

    /// Heap bytes the context keeps across bodies (capacity, not length).
    pub(package) const fn scratch_bytes(self: &Self) u64 {
        return (self.sched.drops.capacity() * sizeof(DropAt) + (self.sched.moves.capacity() + self.cut_sets.capacity()) * sizeof(MoveAt) + (self.mi.capacity() + self.di.capacity() + self.mm.capacity() + self.cut_locals.capacity() + self.fl_use.capacity() + self.fl_def.capacity() + self.fl_live_in.capacity() + self.fl_live_out.capacity()) * 8 + (self.scratch.capacity() + self.sub.capacity() + self.ins_cond_l.capacity() + self.ins_cond_f.capacity() + self.ins_clr_at.capacity() + self.ins_clr_fl.capacity() + self.ins_flag.capacity() + self.ins_off.capacity() + self.ins_idx.capacity() + self.ins_fill.capacity() + self.fdecls.capacity() + self.ftys.capacity() + self.fl_work.capacity() + self.fl_succ.capacity() + self.fl_pred_off.capacity() + self.fl_pred.capacity() + self.blk_tail.capacity() + self.mv_off.capacity() + self.cs_off.capacity()) * 4 + self.fl_in.capacity() + self.fl_cur.capacity() + self.fl_val.capacity() + self.fl_queued.capacity() + self.fl_sp.capacity() * sizeof(tok::Span)) as u64;
    }
}

/// Can a store of `b` schedule an overwrite drop: a destination that owns, reached through storage
/// that auto-frees (`place_over_class` 1 or 2; raw-pointer and pointer-element stores never do)?
/// The caller has already answered for the locals' own types, so a whole-local store spelled with
/// the local's type is skipped; the storage class is tested before the ownership oracle, whose
/// answer for a generic type is not memoized.
pub(package) fn assign_may_schedule(ow: &mut bf::Owner, b: &ir::CoreBody) bool {
    let a = ow.p().module_ast_const(b.module);
    for si in 0..b.stmts_len() {
        let s = b.stmt(si as u32);
        if s.kind == ir::ST_ASSIGN {
            let pl = b.place(s.place);
            if pl.ty == TYPE_NONE || pl.proj_len == 0 && pl.ty == b.local(pl.base).ty {
                continue;
            }
            if place_over_class(a, b, &pl) != 0 && ow.owns(b.owner, b.module, pl.ty) {
                return true;
            }
        }
    }
    return false;
}

/// Can elaboration schedule any drop for `b`? Every drop frees either a declared owning local at
/// its storage death or the old value of a store whose destination place owns (through a reference
/// too), so a body with neither needs no move facts and no elaboration at all.
pub(package) fn may_schedule(ow: &mut bf::Owner, b: &ir::CoreBody) bool {
    for l in 0..b.locals_len() {
        let ty = b.local(l as u32).ty;
        if ty != TYPE_NONE && ow.owns(b.owner, b.module, ty) {
            return true;
        }
    }
    return assign_may_schedule(ow, b);
}

/// Classify every storage-death point of `b` against the move/init solution.
pub(package) fn elaborate_into(
    ow: &mut bf::Owner,
    b: &ir::CoreBody,
    forest: &mp::MoveForest,
    facts: &bf::BodyFacts,
    fl: &df::MoveFlow,
    cx: &mut ElabCtx,
) {
    cx.sched.drops.truncate(0);
    cx.sched.moves.truncate(0);
    cx.cut_sets.truncate(0);
    // Precompute locals targeted by a reachable `EV_MOVE_CUT` once (O(E) instead of O(E) per assign).
    let nl = b.locals_len();
    cx.cut_locals.truncate(0);
    cx.cut_locals.resize_default((nl + 63) / 64);
    for bi in 0..b.blocks_len() {
        if !fl.reached(bi as u32) {
            continue;
        }
        for e in facts.ev_start[bi]..facts.ev_start[bi + 1] {
            let ev0 = *facts.events.at(e as usize);
            if ev0.kind() == bf::EV_MOVE_CUT {
                bits::bit_set(&mut cx.cut_locals, forest.paths.at(ev0.path() as usize).base);
            }
        }
    }
    let sched = &mut cx.sched;
    let w = fl.words as usize;
    let mi = &mut cx.mi;
    let di = &mut cx.di;
    let mm = &mut cx.mm;
    let scratch = &mut cx.scratch;
    let sub = &mut cx.sub;
    let fdecls = &mut cx.fdecls;
    let ftys = &mut cx.ftys;
    for bi in 0..b.blocks_len() {
        // Unreachable blocks never execute on any path from entry: emit no drops, moves, or flags.
        if !fl.reached(bi as u32) {
            continue;
        }
        dv_load(w, bi, &fl.mi, &fl.di, &fl.mm, mi, di, mm);
        let blk = b.block(bi as u32);
        let mut ev = facts.ev_start[bi];
        let ev_end = facts.ev_start[bi + 1];
        for si in 0..blk.stmt_len {
            let sx = (blk.stmt_start + si) as usize;
            let s = b.stmt(sx as u32);
            let exit = facts.block_base[bi] + si * 2 + 1;
            // Entry-point events (reads, moves) land before this statement's own effect.
            while ev < ev_end && facts.events.at(ev as usize).point < exit {
                let e = *facts.events.at(ev as usize);
                if e.kind() == bf::EV_MOVE || e.kind() == bf::EV_MOVE_CUT {
                    // FIELD moves clear the root local's guard flag too: an overwrite drop of a
                    // conditionally-moved FIELD must not free what the branch moved out
                    sched.moves.push(
                        MoveAt {
                            local: forest.paths.at(e.path() as usize).base,
                            path: e.path(),
                            stmt: sx as u32,
                            block: bi as u32,
                        },
                    );
                }
                df::apply_event(forest, &e, scratch, sub, mi, di, mm);
                ev += 1;
            }
            if s.kind == ir::ST_ASSIGN {
                // overwriting an initialized destructible value frees it first (language rule);
                // stores through raw pointers are unsafe storage and never auto-free
                let pl0 = b.place(s.place);
                if pl0.ty != TYPE_NONE && ow.owns(b.owner, b.module, pl0.ty) {
                    let a0 = ow.p().module_ast_const(b.module);
                    let cls0 = place_over_class(a0, b, &pl0);
                    if cls0 != 0 {
                        // fully tracked places answer from their own path; cut chains (through a
                        // reference or a container element) answer from the nearest tracked
                        // ancestor -- fresh storage (array literals filling a new local) shows
                        // uninitialized there and schedules nothing
                        let mut dp0 = forest.place_path[s.place as usize];
                        if cls0 == 1 || dp0 == mp::MP_NONE {
                            dp0 = forest.place_cut[s.place as usize];
                        }
                        if dp0 != mp::MP_NONE {
                            if cls0 == 1 {
                                // A place reached through a REFERENCE deref or container element (cls == 1):
                                // the referent holds an initialized value unless a reachable `unsafe` move
                                // cut it out (`EV_MOVE_CUT`), in which case `refine_guarded_drops` resolves
                                // the exact flag state (eliminating dead drops and promoting proven-true ones).
                                if bits::bit_get(&cx.cut_locals, pl0.base) {
                                    sched.drops.push(drop_at(pl0.base, s.place, DK_OVERC, sx as u32, bi as u32));
                                    cx.cut_sets.push(
                                        MoveAt {
                                            local: pl0.base,
                                            path: forest.local_root[pl0.base as usize],
                                            stmt: sx as u32,
                                            block: bi as u32,
                                        },
                                    );
                                } else {
                                    sched.drops.push(drop_at(pl0.base, s.place, DK_OVER, sx as u32, bi as u32));
                                }
                            } else {
                                forest.subtree(dp0, scratch, sub);
                                let mut all_di = true;
                                let mut sub_moved = false;
                                for i in 0..sub.len() {
                                    if !bits::bit_get(di, sub[i]) {
                                        all_di = false;
                                    }
                                    if sub[i] != dp0 && bits::bit_get(mm, sub[i]) && !bits::bit_get(di, sub[i]) {
                                        sub_moved = true;
                                    }
                                }
                                if all_di {
                                    sched.drops.push(drop_at(pl0.base, s.place, DK_OVER, sx as u32, bi as u32));
                                } else if bits::bit_get(mi, dp0) && (!sub_moved || bits::bit_get(mm, dp0)) {
                                    sched.drops.push(drop_at(pl0.base, s.place, DK_OVERC, sx as u32, bi as u32));
                                }
                            }
                        }
                    }
                }
            }
            if s.kind == ir::ST_STORAGE_DEAD {
                let l = s.a;
                let decl = b.local(l).decl;
                let lty = b.local(l).ty;
                let declared = decl != NODE_NONE || b.local(l).storage == ir::LS_INL;
                if declared && ow.owns(b.owner, b.module, lty) {
                    let root = forest.local_root[l as usize];
                    forest.subtree(root, scratch, sub);
                    let mut all_di = true;
                    let mut any_mi = false;
                    let mut sub_moved = false;
                    for i in 0..sub.len() {
                        if !bits::bit_get(di, sub[i]) {
                            all_di = false;
                        }
                        if bits::bit_get(mi, sub[i]) {
                            any_mi = true;
                        }
                        if sub[i] != root && bits::bit_get(mm, sub[i]) {
                            sub_moved = true;
                        }
                    }
                    let mut fom: ModuleId = 0;
                    if all_di {
                        sched.drops.push(drop_at(l, root, DK_UNCOND, sx as u32, bi as u32));
                    } else if sub_moved && !bits::bit_get(mm, root) && ow.agg_fields(
                        b.module,
                        lty,
                        fdecls,
                        ftys,
                        &mut fom,
                    ) {
                        // Partially moved struct or tuple (never wholly): every still-owned member
                        // drops. A member some place names has a move path of concrete type. A
                        // member no place names is owned by construction and drops through its
                        // declared type, which must be concrete: a destructuring names every
                        // member (the lowering's `mention_members`), since a declared type
                        // parameter says nothing about the instance. A member only partly held
                        // releases its own held parts (`part_drops`).
                        for fi in 0..fdecls.len() {
                            let child = tuple_member_child(ow, forest, root, fom, fdecls[fi], fi as u32);
                            if child != mp::MP_NONE {
                                let _ = part_drops(
                                    ow,
                                    b,
                                    forest,
                                    mi,
                                    di,
                                    mm,
                                    true,
                                    l,
                                    child,
                                    sx as u32,
                                    bi as u32,
                                    &mut sched.drops,
                                    scratch,
                                    sub,
                                );
                            } else if ow.ast_of(fom).type_concrete(ftys[fi]) && ow.owns(b.owner, fom, ftys[fi]) {
                                let mut da = drop_at(l, root, DK_FIELD, sx as u32, bi as u32);
                                if ow.ast_of(fom).at_const(fdecls[fi]).kind == NodeKind::NODE_FIELD {
                                    da.fdata = ir::IR_NONE;
                                    da.fsub = fdecls[fi];
                                } else {
                                    da.fdata = fi as u32;
                                }
                                da.fty = ftys[fi];
                                sched.drops.push(da);
                            }
                        }
                    } else if sub_moved && !bits::bit_get(mm, root) && part_drops(
                        ow,
                        b,
                        forest,
                        mi,
                        di,
                        mm,
                        false,
                        l,
                        root,
                        sx as u32,
                        bi as u32,
                        &mut sched.drops,
                        scratch,
                        sub,
                    ) {
                        // A partially moved enum: the members of the variant it holds drop.
                    } else if !sub_moved && !bits::bit_get(di, root) && bits::bit_get(mi, root) && ow.agg_fields(
                        b.module,
                        lty,
                        fdecls,
                        ftys,
                        &mut fom,
                    ) {
                        // Struct or tuple initialized field-by-field without a whole-local store:
                        // resolve statically to unconditional per-field drops (zero drop flag) when
                        // every member is tracked and resolved by `part_drops`.
                        let mark = sched.drops.len();
                        let mut ok = true;
                        for fi in 0..fdecls.len() {
                            let child = tuple_member_child(ow, forest, root, fom, fdecls[fi], fi as u32);
                            if child == mp::MP_NONE || !part_drops(
                                ow,
                                b,
                                forest,
                                mi,
                                di,
                                mm,
                                false,
                                l,
                                child,
                                sx as u32,
                                bi as u32,
                                &mut sched.drops,
                                scratch,
                                sub,
                            ) {
                                ok = false;
                                break;
                            }
                        }
                        if !ok {
                            sched.drops.truncate(mark);
                            sched.drops.push(drop_at(l, root, DK_COND, sx as u32, bi as u32));
                        }
                    } else if bits::bit_get(di, root) || bits::bit_get(mi, root) {
                        // The whole value may or may not still be here: one flag guards it.
                        sched.drops.push(drop_at(l, root, DK_COND, sx as u32, bi as u32));
                    } else if any_mi && member_count(ow, b.module, lty) >= 0 {
                        // A wholly moved struct or tuple with members stored again: those drop.
                        for i in 0..sub.len() {
                            if forest.parent[sub[i] as usize] == root && bits::bit_get(di, sub[i]) && ow.owns(
                                b.owner,
                                b.module,
                                forest.paths.at(sub[i] as usize).ty,
                            ) {
                                sched.drops.push(drop_at(l, sub[i], DK_FIELD, sx as u32, bi as u32));
                            }
                        }
                    }
                }
            }
            while ev < ev_end && facts.events.at(ev as usize).point <= exit {
                let e = *facts.events.at(ev as usize);
                if e.kind() == bf::EV_MOVE || e.kind() == bf::EV_MOVE_CUT {
                    // FIELD moves clear the root local's guard flag too: an overwrite drop of a
                    // conditionally-moved FIELD must not free what the branch moved out
                    sched.moves.push(
                        MoveAt {
                            local: forest.paths.at(e.path() as usize).base,
                            path: e.path(),
                            stmt: sx as u32,
                            block: bi as u32,
                        },
                    );
                }
                df::apply_event(forest, &e, scratch, sub, mi, di, mm);
                ev += 1;
            }
        }
        // terminator-point moves (call arguments): the consume lands after the block's statements
        while ev < ev_end {
            let e = *facts.events.at(ev as usize);
            if e.kind() == bf::EV_MOVE || e.kind() == bf::EV_MOVE_CUT {
                sched.moves.push(
                    MoveAt {
                        local: forest.paths.at(e.path() as usize).base,
                        path: e.path(),
                        stmt: 0xFFFFFFFFu32,
                        block: bi as u32,
                    },
                );
            }
            ev += 1;
        }
    }
    refine_guarded_drops(b, cx);
}

// Forward 2-bit constant-flag propagation over the Core IR CFG (`FL_BOT/FL_FALSE/FL_TRUE/FL_TOP`,
// join = bitwise `|`): eliminates provably dead `DK_OVERC` drops (`FL_FALSE`/`FL_BOT`) and
// promotes provably always-true `DK_OVERC` drops (`FL_TRUE`) to unconditional `DK_OVER`, removing
// every static drop flag before `insert_drops` allocates bool locals.
fn refine_guarded_drops(b: &ir::CoreBody, cx: &mut ElabCtx) {
    let nd = cx.sched.drops.len();
    if nd == 0 {
        return;
    }
    let nl = b.locals_len();
    let nb = b.blocks_len();
    cx.ins_cond_l.truncate(0);
    cx.ins_flag.truncate(0);
    for _i in 0..nl {
        cx.ins_flag.push(NO_FLAG);
    }
    for d in 0..nd {
        let da = *cx.sched.drops.at(d);
        if da.kind != DK_COND && da.kind != DK_OVERC {
            continue;
        }
        if cx.ins_flag[da.local as usize] == NO_FLAG {
            let idx = cx.ins_cond_l.len() as u32;
            cx.ins_cond_l.push(da.local);
            cx.ins_flag.set(da.local as usize, idx);
        }
    }
    let nf = cx.ins_cond_l.len();
    if nf == 0 || nb == 0 {
        return;
    }
    // Build per-block slice offsets for `sched.moves` and `cut_sets` (both already in block order).
    cx.mv_off.truncate(0);
    cx.mv_off.resize_default(nb + 1);
    for i in 0..cx.sched.moves.len() {
        let bi = cx.sched.moves.at(i).block as usize;
        cx.mv_off.set(bi + 1, cx.mv_off[bi + 1] + 1);
    }
    for bi in 0..nb {
        cx.mv_off.set(bi + 1, cx.mv_off[bi] + cx.mv_off[bi + 1]);
    }
    cx.cs_off.truncate(0);
    cx.cs_off.resize_default(nb + 1);
    for i in 0..cx.cut_sets.len() {
        let bi = cx.cut_sets.at(i).block as usize;
        cx.cs_off.set(bi + 1, cx.cs_off[bi + 1] + 1);
    }
    for bi in 0..nb {
        cx.cs_off.set(bi + 1, cx.cs_off[bi] + cx.cs_off[bi + 1]);
    }
    // Initialize entry-state lattice rows (`FL_BOT` everywhere except `b.entry`).
    cx.fl_in.truncate(0);
    cx.fl_in.resize_default(nb * nf);
    cx.fl_cur.truncate(0);
    cx.fl_cur.resize_default(nf);
    cx.fl_queued.truncate(0);
    cx.fl_queued.resize_default(nb);
    cx.fl_work.truncate(0);
    let eb = b.entry as usize;
    for fi in 0..nf {
        let l = cx.ins_cond_l[fi] as usize;
        let init = if b.local(l as u32).storage == ir::LS_ARG {
            FL_TRUE
        } else {
            FL_FALSE
        };
        cx.fl_in.set(eb * nf + fi, init);
    }
    cx.fl_queued.set(eb, true);
    cx.fl_work.push(b.entry);
    let mut succs = replace(&mut cx.fl_succ, Vector::<u32>::new());
    while cx.fl_work.len() != 0 {
        let bi = cx.fl_work[cx.fl_work.len() - 1] as usize;
        let _ = cx.fl_work.pop();
        cx.fl_queued.set(bi, false);
        for fi in 0..nf {
            cx.fl_cur.set(fi, cx.fl_in[bi * nf + fi]);
        }
        let blk = b.block(bi as u32);
        let mut mi = cx.mv_off[bi] as usize;
        let me = cx.mv_off[bi + 1] as usize;
        let mut ci = cx.cs_off[bi] as usize;
        let ce = cx.cs_off[bi + 1] as usize;
        for si in 0..blk.stmt_len {
            let sx = blk.stmt_start + si;
            while mi < me && cx.sched.moves.at(mi).stmt == sx {
                let sl = cx.ins_flag[cx.sched.moves.at(mi).local as usize];
                if sl != NO_FLAG {
                    cx.fl_cur.set(sl as usize, FL_FALSE);
                }
                mi += 1;
            }
            let st = b.stmt(sx);
            if st.kind == ir::ST_STORAGE_LIVE {
                let sl = cx.ins_flag[st.a as usize];
                if sl != NO_FLAG {
                    cx.fl_cur.set(sl as usize, FL_FALSE);
                }
            } else if st.kind == ir::ST_ASSIGN && b.place(st.place).proj_len == 0 {
                let sl = cx.ins_flag[b.place(st.place).base as usize];
                if sl != NO_FLAG {
                    cx.fl_cur.set(sl as usize, FL_TRUE);
                }
            }
            while ci < ce && cx.cut_sets.at(ci).stmt == sx {
                let sl = cx.ins_flag[cx.cut_sets.at(ci).local as usize];
                if sl != NO_FLAG {
                    cx.fl_cur.set(sl as usize, FL_TRUE);
                }
                ci += 1;
            }
        }
        while mi < me {
            let sl = cx.ins_flag[cx.sched.moves.at(mi).local as usize];
            if sl != NO_FLAG {
                cx.fl_cur.set(sl as usize, FL_FALSE);
            }
            mi += 1;
        }
        if blk.term.kind == ir::TM_CALL {
            for k in 0..blk.term.dests_len {
                let dp = b.place(b.dest_arg((blk.term.dests_start + k) as usize));
                if dp.proj_len == 0 {
                    let sl = cx.ins_flag[dp.base as usize];
                    if sl != NO_FLAG {
                        cx.fl_cur.set(sl as usize, FL_TRUE);
                    }
                }
            }
        }
        push_body_succs(b, bi, &mut succs);
        for s in 0..succs.len() {
            let t = succs[s] as usize;
            let mut changed = false;
            for fi in 0..nf {
                let old_v = cx.fl_in[t * nf + fi];
                let new_v = old_v | cx.fl_cur[fi];
                if new_v != old_v {
                    cx.fl_in.set(t * nf + fi, new_v);
                    changed = true;
                }
            }
            if changed && !cx.fl_queued[t] {
                cx.fl_queued.set(t, true);
                cx.fl_work.push(t as u32);
            }
        }
    }
    cx.fl_succ = succs;
    // Replay each block that has guarded drops and refine `DK_OVERC` / `DK_COND` against exact `fl_cur`.
    let mut di: usize = 0;
    let mut removed = false;
    while di < nd {
        let bi = cx.sched.drops.at(di).block as usize;
        let mut dj = di;
        let mut has_guarded = false;
        while dj < nd && cx.sched.drops.at(dj).block as usize == bi {
            let k = cx.sched.drops.at(dj).kind;
            if k == DK_COND || k == DK_OVERC {
                has_guarded = true;
            }
            dj += 1;
        }
        if !has_guarded {
            di = dj;
            continue;
        }
        for fi in 0..nf {
            cx.fl_cur.set(fi, cx.fl_in[bi * nf + fi]);
        }
        let blk = b.block(bi as u32);
        let mut mi = cx.mv_off[bi] as usize;
        let me = cx.mv_off[bi + 1] as usize;
        let mut ci = cx.cs_off[bi] as usize;
        let ce = cx.cs_off[bi + 1] as usize;
        let mut dp = di;
        for si in 0..blk.stmt_len {
            let sx = blk.stmt_start + si;
            while mi < me && cx.sched.moves.at(mi).stmt == sx {
                let sl = cx.ins_flag[cx.sched.moves.at(mi).local as usize];
                if sl != NO_FLAG {
                    cx.fl_cur.set(sl as usize, FL_FALSE);
                }
                mi += 1;
            }
            while dp < dj && cx.sched.drops.at(dp).stmt == sx {
                let mut da = *cx.sched.drops.at(dp);
                if da.kind == DK_OVERC {
                    let fv = cx.fl_cur[cx.ins_flag[da.local as usize] as usize];
                    if fv == FL_BOT || fv == FL_FALSE {
                        da.kind = 0xFFu8;
                        cx.sched.drops.set(dp, da);
                        removed = true;
                    } else if fv == FL_TRUE {
                        da.kind = DK_OVER;
                        cx.sched.drops.set(dp, da);
                    }
                } else if da.kind == DK_COND {
                    let fv = cx.fl_cur[cx.ins_flag[da.local as usize] as usize];
                    if fv == FL_BOT {
                        da.kind = 0xFFu8;
                        cx.sched.drops.set(dp, da);
                        removed = true;
                    }
                }
                dp += 1;
            }
            let st = b.stmt(sx);
            if st.kind == ir::ST_STORAGE_LIVE {
                let sl = cx.ins_flag[st.a as usize];
                if sl != NO_FLAG {
                    cx.fl_cur.set(sl as usize, FL_FALSE);
                }
            } else if st.kind == ir::ST_ASSIGN && b.place(st.place).proj_len == 0 {
                let sl = cx.ins_flag[b.place(st.place).base as usize];
                if sl != NO_FLAG {
                    cx.fl_cur.set(sl as usize, FL_TRUE);
                }
            }
            while ci < ce && cx.cut_sets.at(ci).stmt == sx {
                let sl = cx.ins_flag[cx.cut_sets.at(ci).local as usize];
                if sl != NO_FLAG {
                    cx.fl_cur.set(sl as usize, FL_TRUE);
                }
                ci += 1;
            }
        }
        di = dj;
    }
    if removed {
        let mut out: usize = 0;
        for d in 0..nd {
            let da = *cx.sched.drops.at(d);
            if da.kind != 0xFFu8 {
                if out != d {
                    cx.sched.drops.set(out, da);
                }
                out += 1;
            }
        }
        cx.sched.drops.truncate(out);
    }
}

// The member count of struct or tuple type `ty` (as `Owner::agg_fields` lists them), or -1 for
// every other shape.
fn member_count(ow: &bf::Owner, mid: ModuleId, ty: TypeId) i64 {
    let y = *ow.ast_of(mid).type_at(ty);
    let mut om: ModuleId = 0;
    let mut od = NODE_NONE;
    if y.kind == TypeKind::TYPE_STRUCT {
        om = y.module;
        od = y.as_data.decl;
    } else if y.kind == TypeKind::TYPE_INSTANCE {
        let it = *ow.ast_of(mid).instance(y.as_data.inst);
        om = it.module;
        od = it.decl;
    } else {
        return 0 - 1;
    }
    let oa = ow.ast_of(om);
    let dn = *oa.at_const(od);
    if dn.kind != NodeKind::NODE_STRUCT || oa.ext_agg(od).is_union {
        return 0 - 1;
    }
    if oa.ext_agg(od).is_tuple {
        return oa.ext(od).aggregate.members.len;
    }
    let mut n: i64 = 0;
    for i in 0..oa.ext(od).aggregate.members.len {
        if oa.at_const(oa.list(oa.ext(od).aggregate.members)[i as usize]).kind == NodeKind::NODE_FIELD {
            n += 1;
        }
    }
    return n;
}

// The payload member count of the variant downcast path `d` names (its key's `sub` is the variant
// declaration, in the module of the enum type's declaration), or -1.
const fn payload_count(ow: &bf::Owner, mid: ModuleId, forest: &mp::MoveForest, d: u32) i64 {
    let y = *ow.ast_of(mid).type_at(forest.paths.at(d as usize).ty);
    let mut om: ModuleId = 0;
    if y.kind == TypeKind::TYPE_ENUM || y.kind == TypeKind::TYPE_STRUCT {
        om = y.module;
    } else if y.kind == TypeKind::TYPE_INSTANCE {
        om = ow.ast_of(mid).instance(y.as_data.inst).module;
    } else {
        return 0 - 1;
    }
    let vn = *ow.ast_of(om).at_const((forest.paths.at(d as usize).elem & 0xFFFFFFFFu64) as NodeId);
    if vn.kind != NodeKind::NODE_VARIANT {
        return 0 - 1;
    }
    return vn.as_data.variant.payload.len;
}

const fn child_count(forest: &mp::MoveForest, p: u32) i64 {
    let mut n: i64 = 0;
    let mut c = forest.paths.at(p as usize).first_child;
    while c != mp::MP_NONE {
        n += 1;
        c = forest.paths.at(c as usize).next_sibling;
    }
    return n;
}

// Schedule a DK_FIELD drop, at the storage death (`stmt`, `block`) of local `l`, for every part of
// its path `p` still held. A path held whole drops whole; a struct or tuple releases member by
// member; an enum releases the members of the variant that a definite move below it proves: a
// payload member moves only after its tag test passed, and only a whole store changes the tag,
// which initializes every path below again. Every member of an aggregate released by parts has a
// path (the lowering's `mention_parts`). False, with nothing scheduled for
// `p`, when a part is only maybe held: no flag guards a part.
fn part_drops(
    ow: &mut bf::Owner,
    b: &ir::CoreBody,
    forest: &mp::MoveForest,
    mi: &Vector<u64>,
    di: &Vector<u64>,
    mm: &Vector<u64>,
    allow_cond: bool,
    l: u32,
    p: u32,
    stmt: u32,
    block: u32,
    drops: &mut Vector<DropAt>,
    scratch: &mut Vector<u32>,
    sub: &mut Vector<u32>,
) bool {
    forest.subtree(p, scratch, sub);
    let mut all_di = true;
    let mut any_mi = false;
    let mut sub_mm = false;
    for i in 0..sub.len() {
        if !bits::bit_get(di, sub[i]) {
            all_di = false;
        }
        if bits::bit_get(mi, sub[i]) {
            any_mi = true;
        }
        if sub[i] != p && bits::bit_get(mm, sub[i]) {
            sub_mm = true;
        }
    }
    if all_di {
        if ow.owns(b.owner, b.module, forest.paths.at(p as usize).ty) {
            drops.push(drop_at(l, p, DK_FIELD, stmt, block));
        }
        return true;
    }
    if !any_mi {
        return true; // moved out whole
    }
    if !bits::bit_get(di, p) {
        if !allow_cond {
            return false;
        }
        if !sub_mm {
            if ow.owns(b.owner, b.module, forest.paths.at(p as usize).ty) {
                drops.push(drop_at(l, p, DK_FIELD_COND, stmt, block));
            }
            return true;
        }
    }
    let mut c = forest.paths.at(p as usize).first_child;
    if c != mp::MP_NONE && (forest.paths.at(c as usize).elem >> 56) as u8 == ir::PJ_DOWNCAST {
        let mut held = mp::MP_NONE;
        while c != mp::MP_NONE {
            forest.subtree(c, scratch, sub);
            let mut proven = false;
            for i in 0..sub.len() {
                if !bits::bit_get(mi, sub[i]) {
                    proven = true;
                }
            }
            if proven {
                if held != mp::MP_NONE {
                    return false;
                }
                held = c;
            }
            c = forest.paths.at(c as usize).next_sibling;
        }
        if held == mp::MP_NONE || payload_count(ow, b.module, forest, held) != child_count(forest, held) {
            return false;
        }
        c = forest.paths.at(held as usize).first_child;
    } else if member_count(ow, b.module, forest.paths.at(p as usize).ty) != child_count(forest, p) {
        return false;
    }
    let mark = drops.len();
    while c != mp::MP_NONE {
        if !part_drops(ow, b, forest, mi, di, mm, allow_cond, l, c, stmt, block, drops, scratch, sub) {
            drops.truncate(mark);
            return false;
        }
        c = forest.paths.at(c as usize).next_sibling;
    }
    return true;
}

// A fresh place of local `l` naming move path `path` (not a root): the path's projection chain,
// rebuilt from the keys (bits 56.. the kind, 32..55 the `data` with 0xFFFFFF for a named field's
// IR_NONE, the low 32 the `sub`).
fn path_place(b: &mut ir::CoreTables, forest: &mp::MoveForest, l: u32, path: u32) ir::Place {
    let mut n: u32 = 0;
    let mut p = path;
    while forest.paths.at(p as usize).parent != mp::MP_NONE {
        n += 1;
        p = forest.paths.at(p as usize).parent;
    }
    let start = b.projections.len() as u32;
    for _i in 0..n {
        b.projections.push(ir::Projection { kind: 0, data: 0, sub: 0, ty: TYPE_NONE });
    }
    p = path;
    for i in 0..n {
        let mp0 = *forest.paths.at(p as usize);
        let mut data = (mp0.elem >> 32 & 0xFFFFFFu64) as u32;
        if data == 0xFFFFFF {
            data = ir::IR_NONE;
        }
        b.projections.set(
            (start + n - 1 - i) as usize,
            ir::Projection {
                kind: (mp0.elem >> 56) as u8,
                data: data,
                sub: (mp0.elem & 0xFFFFFFFFu64) as u32,
                ty: mp0.ty,
            },
        );
        p = mp0.parent;
    }
    return ir::Place { base: l, proj_start: start, proj_len: n, ty: forest.paths.at(path as usize).ty };
}

const NO_FLAG: u32 = 0xFFFFFFFF;

// One `flag = <v>` statement appended to the pool (fresh constant/operand/rvalue/place entries).
fn flag_stmt(b: &mut ir::CoreTables, fl: u32, v: i64, sp: tok::Span) {
    let bt = Ast::builtin(BuiltinType::BT_BOOL);
    b.constants.push(
        ir::Constant { kind: ir::CK_BOOL, ty: bt, val: v, raw: sp, item: DefId { module: 0, node: NODE_NONE } },
    );
    b.operands.push(ir::Operand { kind: ir::OP_CONST, data: b.constants.len() as u32 - 1, ty: bt });
    b.assign_local_use(fl, b.operands.len() as u32 - 1, sp);
}

/// Rewrite `b` so every scheduled whole-value drop is an explicit `Drop(place)` terminator: the
/// marker's block splits there, the drop chains to the remainder, and `args_len` carries the
/// conditional flag. Statement storage is shared -- split parts reference subranges.
pub(package) fn insert_drops(b: &mut ir::CoreBody, cx: &mut ElabCtx, forest: &mp::MoveForest) {
    let mut bt = b.unseal();
    let nb = bt.blocks.len();
    let nl_orig = bt.locals.len() as u32;
    // Scratch rides in the context (capacity survives across bodies); every vector is taken here
    // and handed back at the end, the one exit.
    let mut cond_l = replace(&mut cx.ins_cond_l, Vector::<u32>::new());
    let mut cond_f = replace(&mut cx.ins_cond_f, Vector::<u32>::new());
    let mut clr_at = replace(&mut cx.ins_clr_at, Vector::<u32>::new());
    let mut clr_fl = replace(&mut cx.ins_clr_fl, Vector::<u32>::new());
    let mut flag = replace(&mut cx.ins_flag, Vector::<u32>::new());
    let mut ins_off = replace(&mut cx.ins_off, Vector::<u32>::new());
    let mut ins_idx = replace(&mut cx.ins_idx, Vector::<u32>::new());
    cond_l.truncate(0);
    cond_f.truncate(0);
    clr_at.truncate(0);
    clr_fl.truncate(0);
    // The guard flag slot index (into `cond_l`/`cond_f`) of each original local, NO_FLAG when none.
    flag.assign_fill(bt.locals.len(), NO_FLAG);
    let sched = &cx.sched;
    // Conditional drops test a REAL hold flag: one bool temp per guarded local, true while the local
    // holds a value: at entry for an argument, after a whole-local store, a cut-store re-arm, or a
    // call that writes the local; false at entry for any other local, at every storage-live and
    // after every move. The guarded Drop carries the flag local in `args_start` (args_len 1).
    // Per-path guard for `DK_FIELD_COND`: `cond_p[fi]` is `MP_NONE` for whole-local flags and the
    // guarded move path for field flags.
    let mut cond_p = Vector::<u32>::new();
    let mut has_field_cond = false;
    for d in 0..sched.drops.len() {
        let da = *sched.drops.at(d);
        if da.kind == DK_COND || da.kind == DK_OVERC {
            if flag[da.local as usize] != NO_FLAG {
                continue;
            }
            let fi = cond_l.len() as u32;
            cond_l.push(da.local);
            cond_p.push(mp::MP_NONE);
            bt.locals.push(
                ir::LocalDecl::anon(
                    Ast::builtin(BuiltinType::BT_BOOL),
                    ir::LS_TEMP,
                    bt.locals.at(da.local as usize).span,
                ),
            );
            cond_f.push(bt.locals.len() as u32 - 1);
            flag.set(da.local as usize, fi);
        } else if da.kind == DK_FIELD_COND {
            let mut found = false;
            for fi in 0..cond_l.len() {
                if cond_l[fi] == da.local && cond_p[fi] == da.path {
                    found = true;
                    break;
                }
            }
            if !found {
                cond_l.push(da.local);
                cond_p.push(da.path);
                bt.locals.push(
                    ir::LocalDecl::anon(
                        Ast::builtin(BuiltinType::BT_BOOL),
                        ir::LS_TEMP,
                        bt.locals.at(da.local as usize).span,
                    ),
                );
                cond_f.push(bt.locals.len() as u32 - 1);
                has_field_cond = true;
            }
        }
    }
    let nst = bt.statements.len() as u32;
    // The scheduled whole-value drops per block in schedule order (statement order within a block),
    // as one bucketed index list: `ins_idx[ins_off[bi] .. ins_off[bi + 1]]`.
    ins_off.clear();
    ins_off.resize_default(nb + 1);
    for d in 0..sched.drops.len() {
        let da = sched.drops.at(d);
        ins_off.set(da.block as usize + 1, ins_off[da.block as usize + 1] + 1);
    }
    for bi in 0..nb {
        ins_off.set(bi + 1, ins_off[bi] + ins_off[bi + 1]);
    }
    ins_idx.clear();
    ins_idx.resize_default(ins_off[nb] as usize);
    {
        let mut fill = replace(&mut cx.ins_fill, Vector::<u32>::new());
        fill.truncate(0);
        for bi in 0..nb {
            fill.push(ins_off[bi]);
        }
        for d in 0..sched.drops.len() {
            let da = sched.drops.at(d);
            let k = fill[da.block as usize];
            ins_idx.set(k as usize, d as u32);
            fill.set(da.block as usize, k + 1);
        }
        cx.ins_fill = fill;
    }
    // Map each original block `bi` to its post-split tail block carrying original `blk.term`.
    let mut blk_tail = replace(&mut cx.blk_tail, Vector::<u32>::new());
    blk_tail.truncate(0);
    for bi in 0..nb {
        blk_tail.push(bi as u32);
    }
    for bi in 0..nb {
        let c0 = ins_off[bi] as usize;
        let c1 = ins_off[bi + 1] as usize;
        if c0 == c1 {
            continue;
        }
        let blk = *bt.blocks.at(bi);
        let mut run_start = blk.stmt_start;
        let mut cur = bi as u32;
        for c in c0..c1 {
            let da = *sched.drops.at(ins_idx[c] as usize);
            let cut = da.stmt;
            let kind = da.kind;
            let over = kind == DK_OVER || kind == DK_OVERC;
            // The current part keeps [run_start, cut] (the marker stays; the drop follows it);
            // an OVERWRITE drop splits BEFORE its assignment instead.
            let keep = if over {
                cut - run_start
            } else {
                cut + 1 - run_start
            };
            let l = da.local;
            if kind == DK_FIELD || kind == DK_FIELD_COND {
                // the still-owned part: a member no place names (the path is the root) from its
                // decl, index and type; else the path's projection chain from the root
                let mp0 = *forest.paths.at(da.path as usize);
                if mp0.parent == mp::MP_NONE {
                    bt.projections.push(ir::Projection { kind: ir::PJ_FIELD, data: da.fdata, sub: da.fsub, ty: da.fty });
                    bt.places.push(
                        ir::Place { base: l, proj_start: bt.projections.len() as u32 - 1, proj_len: 1, ty: da.fty },
                    );
                } else {
                    bt.places.push(path_place(&mut bt, forest, l, da.path));
                }
            } else if !over {
                bt.places.push(ir::Place { base: l, proj_start: 0, proj_len: 0, ty: bt.locals.at(l as usize).ty });
            }
            let pl = if over {
                da.path
            } else {
                bt.places.len() as u32 - 1
            };
            let next = bt.add_block();
            let sp = bt.statements.at(cut as usize).span;
            let mut t = ir::term0(ir::TM_DROP, sp);
            t.a = pl;
            t.t0 = next;
            if kind == DK_COND || kind == DK_OVERC {
                t.args_len = 1;
                t.args_start = cond_f[flag[l as usize] as usize];
            } else if kind == DK_FIELD_COND {
                for fi in 0..cond_l.len() {
                    if cond_l[fi] == l && cond_p[fi] == da.path {
                        t.args_len = 1;
                        t.args_start = cond_f[fi];
                        break;
                    }
                }
            }
            bt.blocks[cur as usize].stmt_start = run_start;
            bt.blocks[cur as usize].stmt_len = keep;
            bt.blocks[cur as usize].term = t;
            bt.blocks[cur as usize].sealed = true;
            run_start = if over {
                cut
            } else {
                cut + 1
            };
            cur = next;
        }
        // The final part carries the original run tail and terminator, and so the sites that name the
        // block by its terminator: a contract's check and the block that enters its chain, a quantifier's
        // check.
        bt.blocks[cur as usize].stmt_start = run_start;
        bt.blocks[cur as usize].stmt_len = blk.stmt_start + blk.stmt_len - run_start;
        bt.blocks[cur as usize].term = blk.term;
        bt.blocks[cur as usize].sealed = true;
        blk_tail.set(bi, cur);
        for j in 0..b.contracts.len() {
            let mut cs = b.contracts[j];
            if cs.check == bi as u32 || cs.pred == bi as u32 {
                cs.check = pick(cs.check == bi as u32, cur, cs.check);
                cs.pred = pick(cs.pred == bi as u32, cur, cs.pred);
                b.contracts.set(j, cs);
            }
        }
        for j in 0..b.quants.len() {
            if b.quants[j].check == bi as u32 {
                let mut q = b.quants[j];
                q.check = cur;
                b.quants.set(j, q);
            }
        }
    }
    // Materialize ONLY the minimal live, non-redundant flag statements:
    // 1. Intra-block coalescing: every post-split block keeps at most its final write per flag
    //    (statements never read drop flags; only `TM_DROP` terminators do).
    // 2. Backward flag liveness: drop writes that can never reach a guarding `TM_DROP`.
    // 3. Forward same-value elimination: drop writes whose value the flag already provably holds.
    let nf = cond_l.len();
    if nf != 0 {
        let nb2 = bt.blocks.len();
        // Bucket statement moves (`0..nst`), cut-store re-arms (`nst..2*nst`), and terminator
        // moves attached to each original block's post-split tail (`2*nst..2*nst+nb2`).
        for mvi in 0..sched.moves.len() {
            let mv = *sched.moves.at(mvi);
            let at_key = if mv.stmt != 0xFFFFFFFFu32 {
                mv.stmt
            } else {
                2 * nst + blk_tail[mv.block as usize]
            };
            let sl = flag[mv.local as usize];
            if sl != NO_FLAG {
                clr_at.push(at_key);
                clr_fl.push(sl);
            }
            if has_field_cond {
                for fi in 0..nf {
                    if cond_p[fi] != mp::MP_NONE && cond_l[fi] == mv.local && path_overlaps(forest, mv.path, cond_p[fi]) {
                        clr_at.push(at_key);
                        clr_fl.push(fi as u32);
                    }
                }
            }
        }
        for csi in 0..cx.cut_sets.len() {
            let cs = *cx.cut_sets.at(csi);
            let sl = flag[cs.local as usize];
            if sl != NO_FLAG {
                clr_at.push(nst + cs.stmt);
                clr_fl.push(sl);
            }
            if has_field_cond {
                for fi in 0..nf {
                    if cond_p[fi] != mp::MP_NONE && cond_l[fi] == cs.local && path_is_ancestor(
                        forest,
                        cs.path,
                        cond_p[fi],
                    ) {
                        clr_at.push(nst + cs.stmt);
                        clr_fl.push(fi as u32);
                    }
                }
            }
        }
        let nk = 2 * nst as usize + nb2;
        ins_off.clear();
        ins_off.resize_default(nk + 1);
        for i in 0..clr_at.len() {
            ins_off.set(clr_at[i] as usize + 1, ins_off[clr_at[i] as usize + 1] + 1);
        }
        for k in 0..nk {
            ins_off.set(k + 1, ins_off[k] + ins_off[k + 1]);
        }
        ins_idx.clear();
        ins_idx.resize_default(clr_at.len());
        {
            let mut fill = replace(&mut cx.ins_fill, Vector::<u32>::new());
            fill.truncate(0);
            for k in 0..nk {
                fill.push(ins_off[k]);
            }
            for i in 0..clr_at.len() {
                let k = fill[clr_at[i] as usize];
                ins_idx.set(k as usize, i as u32);
                fill.set(clr_at[i] as usize, k + 1);
            }
            cx.ins_fill = fill;
        }
        // Step 1: Intra-block coalescing of flag writes across all `nb2` post-split blocks.
        let mut fl_val = replace(&mut cx.fl_val, Vector::<u8>::new());
        let mut fl_sp = replace(&mut cx.fl_sp, Vector::<tok::Span>::new());
        fl_val.truncate(0);
        fl_val.resize_default(nb2 * nf);
        fl_sp.truncate(0);
        for _i in 0..nb2 * nf {
            fl_sp.push(tok::Span {});
        }
        for bi in 0..nb2 {
            let blk = *bt.blocks.at(bi);
            let row = bi * nf;
            if bi as u32 == b.entry {
                for fi in 0..nf {
                    let ld = *bt.locals.at(cond_l[fi] as usize);
                    let wv = if ld.storage == ir::LS_ARG {
                        FW_TRUE
                    } else {
                        FW_FALSE
                    };
                    fl_val.set(row + fi, wv);
                    fl_sp.set(row + fi, ld.span);
                }
            }
            for si in 0..blk.stmt_len {
                let sx = blk.stmt_start + si;
                let st = *bt.statements.at(sx as usize);
                // Entry-point moves at `sx` run before `st`'s own store effect.
                for c in ins_off[sx as usize]..ins_off[sx as usize + 1] {
                    let fi = clr_fl[ins_idx[c as usize] as usize] as usize;
                    fl_val.set(row + fi, FW_FALSE);
                    fl_sp.set(row + fi, st.span);
                }
                if st.kind == ir::ST_STORAGE_LIVE {
                    let sl = flag[st.a as usize];
                    if sl != NO_FLAG {
                        fl_val.set(row + sl as usize, FW_FALSE);
                        fl_sp.set(row + sl as usize, st.span);
                    }
                    if has_field_cond {
                        for fi in 0..nf {
                            if cond_p[fi] != mp::MP_NONE && cond_l[fi] == st.a {
                                fl_val.set(row + fi, FW_FALSE);
                                fl_sp.set(row + fi, st.span);
                            }
                        }
                    }
                } else if st.kind == ir::ST_ASSIGN {
                    let apl = *bt.places.at(st.place as usize);
                    if apl.proj_len == 0 {
                        let sl = flag[apl.base as usize];
                        if sl != NO_FLAG {
                            fl_val.set(row + sl as usize, FW_TRUE);
                            fl_sp.set(row + sl as usize, st.span);
                        }
                        if has_field_cond {
                            for fi in 0..nf {
                                if cond_p[fi] != mp::MP_NONE && cond_l[fi] == apl.base {
                                    fl_val.set(row + fi, FW_TRUE);
                                    fl_sp.set(row + fi, st.span);
                                }
                            }
                        }
                    } else if has_field_cond && st.place as usize < forest.place_path.len() {
                        let ap = forest.place_path[st.place as usize];
                        if ap != mp::MP_NONE {
                            for fi in 0..nf {
                                if cond_p[fi] != mp::MP_NONE && cond_l[fi] == apl.base && path_is_ancestor(
                                    forest,
                                    ap,
                                    cond_p[fi],
                                ) {
                                    fl_val.set(row + fi, FW_TRUE);
                                    fl_sp.set(row + fi, st.span);
                                }
                            }
                        }
                    }
                }
                for c in ins_off[nst as usize + sx as usize]..ins_off[nst as usize + sx as usize + 1] {
                    let fi = clr_fl[ins_idx[c as usize] as usize] as usize;
                    fl_val.set(row + fi, FW_TRUE);
                    fl_sp.set(row + fi, st.span);
                }
            }
            // Terminator moves attached to this post-split tail block run before `TM_CALL` dests.
            for c in ins_off[2 * nst as usize + bi]..ins_off[2 * nst as usize + bi + 1] {
                let fi = clr_fl[ins_idx[c as usize] as usize] as usize;
                fl_val.set(row + fi, FW_FALSE);
                fl_sp.set(row + fi, blk.term.span);
            }
            if blk.term.kind == ir::TM_CALL {
                for k in 0..blk.term.dests_len {
                    let dpid = bt.dest_pool[(blk.term.dests_start + k) as usize];
                    let dp = *bt.places.at(dpid as usize);
                    if dp.proj_len == 0 {
                        let sl = flag[dp.base as usize];
                        if sl != NO_FLAG {
                            fl_val.set(row + sl as usize, FW_TRUE);
                            fl_sp.set(row + sl as usize, blk.term.span);
                        }
                        if has_field_cond {
                            for fi in 0..nf {
                                if cond_p[fi] != mp::MP_NONE && cond_l[fi] == dp.base {
                                    fl_val.set(row + fi, FW_TRUE);
                                    fl_sp.set(row + fi, blk.term.span);
                                }
                            }
                        }
                    } else if has_field_cond && dpid as usize < forest.place_path.len() {
                        let ap = forest.place_path[dpid as usize];
                        if ap != mp::MP_NONE {
                            for fi in 0..nf {
                                if cond_p[fi] != mp::MP_NONE && cond_l[fi] == dp.base && path_is_ancestor(
                                    forest,
                                    ap,
                                    cond_p[fi],
                                ) {
                                    fl_val.set(row + fi, FW_TRUE);
                                    fl_sp.set(row + fi, blk.term.span);
                                }
                            }
                        }
                    }
                }
            }
        }
        // Step 2: Backward flag liveness over the `nb2`-block CFG to eliminate dead flag writes.
        let fw = (nf + 63) / 64;
        let mut fl_use = replace(&mut cx.fl_use, Vector::<u64>::new());
        let mut fl_def = replace(&mut cx.fl_def, Vector::<u64>::new());
        let mut fl_live_in = replace(&mut cx.fl_live_in, Vector::<u64>::new());
        let mut fl_live_out = replace(&mut cx.fl_live_out, Vector::<u64>::new());
        let mut fl_pred_off = replace(&mut cx.fl_pred_off, Vector::<u32>::new());
        let mut fl_pred = replace(&mut cx.fl_pred, Vector::<u32>::new());
        let mut fl_work = replace(&mut cx.fl_work, Vector::<u32>::new());
        let mut fl_queued = replace(&mut cx.fl_queued, Vector::<bool>::new());
        let mut succs = replace(&mut cx.fl_succ, Vector::<u32>::new());
        fl_use.truncate(0);
        fl_use.resize_default(nb2 * fw);
        fl_def.truncate(0);
        fl_def.resize_default(nb2 * fw);
        fl_live_in.truncate(0);
        fl_live_in.resize_default(nb2 * fw);
        fl_live_out.truncate(0);
        fl_live_out.resize_default(nb2 * fw);
        fl_pred_off.truncate(0);
        fl_pred_off.resize_default(nb2 + 1);
        for bi in 0..nb2 {
            let t = bt.blocks.at(bi).term;
            if t.kind == ir::TM_DROP && t.args_len == 1 && t.args_start >= nl_orig && t.args_start - nl_orig < nf as u32 {
                let fi = (t.args_start - nl_orig) as usize;
                let idx = bi * fw + fi / 64;
                fl_use.set(idx, fl_use[idx] | 1u64 << (fi & 63) as u64);
            }
            for fi in 0..nf {
                if fl_val[bi * nf + fi] != FW_NONE {
                    let idx = bi * fw + fi / 64;
                    fl_def.set(idx, fl_def[idx] | 1u64 << (fi & 63) as u64);
                }
            }
            push_block_succs(&bt, bi, &mut succs);
            for s in 0..succs.len() {
                let dst = succs[s] as usize;
                fl_pred_off.set(dst + 1, fl_pred_off[dst + 1] + 1);
            }
        }
        for bi in 0..nb2 {
            fl_pred_off.set(bi + 1, fl_pred_off[bi] + fl_pred_off[bi + 1]);
        }
        fl_pred.truncate(0);
        fl_pred.resize_default(fl_pred_off[nb2] as usize);
        {
            let mut fill = replace(&mut cx.ins_fill, Vector::<u32>::new());
            fill.truncate(0);
            for bi in 0..nb2 {
                fill.push(fl_pred_off[bi]);
            }
            for bi in 0..nb2 {
                push_block_succs(&bt, bi, &mut succs);
                for s in 0..succs.len() {
                    let dst = succs[s] as usize;
                    let pos = fill[dst];
                    fl_pred.set(pos as usize, bi as u32);
                    fill.set(dst, pos + 1);
                }
            }
            cx.ins_fill = fill;
        }
        fl_work.truncate(0);
        fl_queued.truncate(0);
        fl_queued.resize_default(nb2);
        for bi in 0..nb2 {
            fl_queued.set(bi, true);
            fl_work.push(bi as u32);
        }
        while fl_work.len() != 0 {
            let bi = fl_work[fl_work.len() - 1] as usize;
            let _ = fl_work.pop();
            fl_queued.set(bi, false);
            push_block_succs(&bt, bi, &mut succs);
            let mut changed = false;
            for k in 0..fw {
                let mut out_w: u64 = 0;
                for s in 0..succs.len() {
                    out_w = out_w | fl_live_in[succs[s] as usize * fw + k];
                }
                let bk = bi * fw + k;
                if out_w != fl_live_out[bk] {
                    fl_live_out.set(bk, out_w);
                    changed = true;
                }
                let in_w = (fl_use[bk] | out_w) & ~fl_def[bk];
                if in_w != fl_live_in[bk] {
                    fl_live_in.set(bk, in_w);
                    changed = true;
                }
            }
            if changed {
                for p in fl_pred_off[bi]..fl_pred_off[bi + 1] {
                    let pb = fl_pred[p as usize] as usize;
                    if !fl_queued[pb] {
                        fl_queued.set(pb, true);
                        fl_work.push(pb as u32);
                    }
                }
            }
        }
        // Eliminate every flag write that is neither read at `bi`'s terminator nor live-out of `bi`.
        for bi in 0..nb2 {
            for fi in 0..nf {
                if fl_val[bi * nf + fi] == FW_NONE {
                    continue;
                }
                let bk = bi * fw + fi / 64;
                let live_after_writes = fl_use[bk] | fl_live_out[bk];
                if (live_after_writes >> (fi & 63) as u64 & 1u64) == 0 {
                    fl_val.set(bi * nf + fi, FW_NONE);
                }
            }
        }
        // Step 3: Forward 2-bit flag propagation over `nb2` blocks to eliminate redundant same-value
        // writes (`fl = v` when `fl` already provably holds `v` on every path into `bi`).
        // Seed `b.entry` with `FL_TOP` (unwritten until its first live write) so `FL_BOT` means
        // strictly unreachable and a first write after a DSE'd entry init is never treated as redundant.
        let mut fl_in = replace(&mut cx.fl_in, Vector::<u8>::new());
        fl_in.truncate(0);
        fl_in.resize_default(nb2 * nf);
        for fi in 0..nf {
            fl_in.set(b.entry as usize * nf + fi, FL_TOP);
        }
        fl_work.truncate(0);
        for bi in 0..nb2 {
            fl_queued.set(bi, false);
        }
        fl_queued.set(b.entry as usize, true);
        fl_work.push(b.entry);
        while fl_work.len() != 0 {
            let bi = fl_work[fl_work.len() - 1] as usize;
            let _ = fl_work.pop();
            fl_queued.set(bi, false);
            push_block_succs(&bt, bi, &mut succs);
            for s in 0..succs.len() {
                let t = succs[s] as usize;
                let mut changed = false;
                for fi in 0..nf {
                    let wv = fl_val[bi * nf + fi];
                    let out_v = if wv == FW_FALSE {
                        FL_FALSE
                    } else if wv == FW_TRUE {
                        FL_TRUE
                    } else {
                        fl_in[bi * nf + fi]
                    };
                    let old_v = fl_in[t * nf + fi];
                    let new_v = old_v | out_v;
                    if new_v != old_v {
                        fl_in.set(t * nf + fi, new_v);
                        changed = true;
                    }
                }
                if changed && !fl_queued[t] {
                    fl_queued.set(t, true);
                    fl_work.push(t as u32);
                }
            }
        }
        for bi in 0..nb2 {
            if bi as u32 == b.entry {
                continue;
            }
            for fi in 0..nf {
                let wv = fl_val[bi * nf + fi];
                let iv = fl_in[bi * nf + fi];
                if wv == FW_FALSE && (iv == FL_BOT || iv == FL_FALSE) || wv == FW_TRUE && (iv == FL_BOT || iv == FL_TRUE) {
                    fl_val.set(bi * nf + fi, FW_NONE);
                }
            }
        }
        // Step 4: Materialize each block's statements plus only its surviving flag writes.
        // Keep a trailing `ST_STORAGE_DEAD` immediately before its `TM_DROP` terminator so
        // `verify_drops` sees the marker at `si + 1 == blk.stmt_len`.
        let old = bt.statements.len();
        for bi in 0..nb2 {
            let blk = *bt.blocks.at(bi);
            let ns = bt.statements.len() as u32;
            let keep_tail_dead = blk.term.kind == ir::TM_DROP && blk.stmt_len != 0 && bt.statements.at(
                (blk.stmt_start + blk.stmt_len - 1) as usize,
            ).kind == ir::ST_STORAGE_DEAD;
            let pre = if keep_tail_dead {
                blk.stmt_len - 1
            } else {
                blk.stmt_len
            };
            for si in 0..pre {
                let sx = blk.stmt_start + si;
                bt.statements.push(*bt.statements.at(sx as usize));
            }
            for fi in 0..nf {
                let wv = fl_val[bi * nf + fi];
                if wv != FW_NONE {
                    flag_stmt(&mut bt, cond_f[fi], (wv == FW_TRUE) as i64, fl_sp[bi * nf + fi]);
                }
            }
            if keep_tail_dead {
                bt.statements.push(*bt.statements.at((blk.stmt_start + blk.stmt_len - 1) as usize));
            }
            bt.blocks[bi].stmt_start = ns;
            bt.blocks[bi].stmt_len = bt.statements.len() as u32 - ns;
        }
        let n = bt.statements.len();
        for i in old..n {
            let st = *bt.statements.at(i);
            bt.statements.set(i - old, st);
        }
        bt.statements.truncate(n - old);
        for bi in 0..nb2 {
            bt.blocks[bi].stmt_start -= old as u32;
        }
        cx.fl_val = fl_val;
        cx.fl_sp = fl_sp;
        cx.fl_use = fl_use;
        cx.fl_def = fl_def;
        cx.fl_live_in = fl_live_in;
        cx.fl_live_out = fl_live_out;
        cx.fl_pred_off = fl_pred_off;
        cx.fl_pred = fl_pred;
        cx.fl_work = fl_work;
        cx.fl_queued = fl_queued;
        cx.fl_succ = succs;
        cx.fl_in = fl_in;
    }
    cx.blk_tail = blk_tail;
    cx.ins_cond_l = cond_l;
    cx.ins_cond_f = cond_f;
    cx.ins_clr_at = clr_at;
    cx.ins_clr_fl = clr_fl;
    cx.ins_flag = flag;
    cx.ins_off = ins_off;
    cx.ins_idx = ins_idx;
    b.seal(bt);
}

// The elaborated-body verifier (validation builds). It recomputes the move/init state of every
// move path from the elaborated body's own events (`df::apply_event`, the one transfer function)
// with its own fixpoint, then judges every drop terminator and storage marker against that state:
// no unguarded drop of a value that is not definitely held, no guarded whole-value drop of a
// partially moved value, no storage death or return that leaves a maybe-held value without a drop.
// A marker's drops follow it in a chain of cut blocks, so the chain is judged against the state
// before the marker, releasing path by path.

// True when `row` holds a path of `sub` that `owned` marks (see `dv_owned_paths`).
const fn dv_any_owned(row: &Vector<u64>, owned: &Vector<u64>, sub: &Vector<u32>) bool {
    for i in 0..sub.len() {
        if bits::bit_get(row, sub[i]) && bits::bit_get(owned, sub[i]) {
            return true;
        }
    }
    return false;
}

const fn dv_all(row: &Vector<u64>, sub: &Vector<u32>) bool {
    for i in 0..sub.len() {
        if !bits::bit_get(row, sub[i]) {
            return false;
        }
    }
    return true;
}

// Release the paths of `sub` in the rows (what a drop does to the state).
const fn dv_release(mi: &mut Vector<u64>, di: &mut Vector<u64>, mm: &mut Vector<u64>, sub: &Vector<u32>) {
    for i in 0..sub.len() {
        bits::bit_clear(mi, sub[i]);
        bits::bit_clear(di, sub[i]);
        bits::bit_set(mm, sub[i]);
    }
}

// Judge the drop terminator `t` against the rows, then apply its release to them. The first
// violated rule, or "".
fn dv_check_drop(
    b: &ir::CoreBody,
    forest: &mp::MoveForest,
    t: &ir::Terminator,
    mi: &mut Vector<u64>,
    di: &mut Vector<u64>,
    mm: &mut Vector<u64>,
    scratch: &mut Vector<u32>,
    sub: &mut Vector<u32>,
) str<'static> {
    let pl = b.place(t.a);
    if pl.proj_len == 0 {
        let root = forest.local_root[pl.base as usize];
        forest.subtree(root, scratch, sub);
        if t.args_len == 0 && !dv_all(di, sub) {
            return "drop-of-unowned"; // a second release, or a value not definitely initialized
        }
        if t.args_len == 1 {
            if !bits::bit_get(mi, root) && !bits::bit_get(di, root) {
                return "guarded-drop-of-unowned";
            }
            if !bits::bit_get(mm, root) {
                for i in 0..sub.len() {
                    if sub[i] != root && bits::bit_get(mm, sub[i]) && !bits::bit_get(di, sub[i]) {
                        return "guarded-drop-of-partial"; // the flag would free a moved-out field
                    }
                }
            }
        }
        dv_release(mi, di, mm, sub);
        return "";
    }
    let path = forest.place_path[t.a as usize];
    if path == mp::MP_NONE {
        return ""; // a store through a reference or an element: not this body's tracked storage
    }
    forest.subtree(path, scratch, sub);
    if t.args_len == 0 && !bits::bit_get(di, path) {
        return "field-drop-of-unowned";
    }
    if t.args_len == 1 && !bits::bit_get(mi, path) && !bits::bit_get(di, path) {
        return "guarded-field-drop-of-unowned";
    }
    dv_release(mi, di, mm, sub);
    return "";
}

// A definite move below one variant of an enum path proves the value holds that variant (see
// `part_drops`): the enum and its variant paths then hold nothing beyond that variant's members,
// which are judged as paths of their own. Clears those paths' bits in `mi` for every enum path of
// `sub` with exactly one proven variant.
fn dv_prove_variants(
    forest: &mp::MoveForest,
    sub: &Vector<u32>,
    mi: &mut Vector<u64>,
    scratch: &mut Vector<u32>,
    csub: &mut Vector<u32>,
) {
    for i in 0..sub.len() {
        let e = sub[i];
        let c0 = forest.paths.at(e as usize).first_child;
        if c0 == mp::MP_NONE || (forest.paths.at(c0 as usize).elem >> 56) as u8 != ir::PJ_DOWNCAST {
            continue;
        }
        let mut held = mp::MP_NONE;
        let mut proofs: u32 = 0;
        let mut c = c0;
        while c != mp::MP_NONE {
            forest.subtree(c, scratch, csub);
            for k in 0..csub.len() {
                if !bits::bit_get(mi, csub[k]) {
                    held = c;
                    proofs += 1;
                    break;
                }
            }
            c = forest.paths.at(c as usize).next_sibling;
        }
        if proofs != 1 {
            continue;
        }
        bits::bit_clear(mi, e);
        bits::bit_clear(mi, held);
        c = c0;
        while c != mp::MP_NONE {
            if c != held {
                forest.subtree(c, scratch, csub);
                for k in 0..csub.len() {
                    bits::bit_clear(mi, csub[k]);
                }
            }
            c = forest.paths.at(c as usize).next_sibling;
        }
    }
}

// Copy row `bi` of the three tables into the working rows.
fn dv_load(
    w: usize,
    bi: usize,
    rmi: &Vector<u64>,
    rdi: &Vector<u64>,
    rmm: &Vector<u64>,
    mi: &mut Vector<u64>,
    di: &mut Vector<u64>,
    mm: &mut Vector<u64>,
) {
    mi.clear();
    di.clear();
    mm.clear();
    for k in 0..w {
        mi.push(rmi[bi * w + k]);
        di.push(rdi[bi * w + k]);
        mm.push(rmm[bi * w + k]);
    }
}

// The failing block and local, with the local's init/move events, for the validation build's report.
fn dv_where(ow: &mut bf::Owner, b: &ir::CoreBody, bi: usize, l: u32) {
    eprintln("verify_drops: block bb{} local _{}", bi, l);
    dump_events(ow, b, l);
}

/// Independent check of an elaborated body (validation builds): with the move/init state of
/// every move path recomputed from the body's events, every drop terminator releases a value the
/// path definitely holds (or may hold, through a flag guard), never a partially moved whole, and
/// every storage death and return leaves nothing a declared owning local may still hold. Returns
/// "" or the first violated rule; a violation also prints its block and local, and the local's
/// events, to stderr.
// The paths whose holding needs a release: the type owns memory, and the path is a leaf or a
// value some member of which has no path of its own. A held member that owns nothing (an integer
// beside a moved-out string) needs none, and a struct or tuple whose every member has a path (a
// destructuring names them all, see the lowering's `mention_members`) is released member by
// member.
fn dv_owned_paths(ow: &mut bf::Owner, b: &ir::CoreBody, forest: &mp::MoveForest) Vector<u64> {
    let mut owned = Vector::<u64>::new();
    owned.resize_default((forest.paths.len() + 63) / 64);
    let mut fdecls = Vector::<NodeId>::new();
    let mut ftys = Vector::<TypeId>::new();
    for p in 0..forest.paths.len() {
        let ty = forest.paths.at(p).ty;
        if !ow.owns(b.owner, b.module, ty) {
            continue;
        }
        let mut covered = false;
        let mut fom: ModuleId = 0;
        if !forest.is_leaf(p as u32) && ow.agg_fields(b.module, ty, &mut fdecls, &mut ftys, &mut fom) {
            covered = true;
            for fi in 0..fdecls.len() {
                if tuple_member_child(ow, forest, p as u32, fom, fdecls[fi], fi as u32) == mp::MP_NONE {
                    covered = false;
                }
            }
        }
        if !covered {
            bits::bit_set(&mut owned, p as u32);
        }
    }
    return owned;
}

pub(package) fn verify_drops(ow: &mut bf::Owner, b: &ir::CoreBody) str<'static> {
    let nl = b.locals_len();
    // A closure's captures are argument locals the body never destroys: the env owns them across
    // every call (see `Lowerer::lower_closure_body`).
    let mut cap_lo: u32 = 0xFFFFFFFFu32;
    let mut cap_hi: u32 = 0;
    let oa = ow.p().module_ast_const(b.owner.module);
    if b.owner.node != NODE_NONE && oa.at_const(b.owner.node).kind == NodeKind::NODE_CLOSURE {
        cap_lo = b.returns + oa.ext(b.owner.node).closure.params.len;
        cap_hi = b.returns + b.args;
    }
    let mut tracked = Vector::<bool>::new();
    for l in 0..nl {
        let ld = b.local(l as u32);
        // A ghost variable holds a snapshot nothing destroys: no code reads it at run time.
        let declared = (ld.decl != NODE_NONE || ld.storage == ir::LS_INL) && ld.dkind != ir::LK_GHOST;
        let cap = l as u32 >= cap_lo && l as u32 < cap_hi;
        tracked.push(
            declared && !cap && l as u32 >= b.returns && ld.ty != TYPE_NONE && ow.owns(b.owner, b.module, ld.ty),
        );
    }
    let mut forest = mp::MoveForest::empty();
    forest.build_into(b);
    let owned = dv_owned_paths(ow, b, &forest);
    let mut facts = bf::BodyFacts::empty();
    ow.generate_into(b, &forest, &mut facts, false);
    let mut cfg = df::Cfg::empty();
    cfg.build_into(b);
    let nb = b.blocks_len();
    let np = forest.paths.len() as u32;
    let mut w = ((np + 63) / 64) as usize;
    if w == 0 {
        w = 1;
    }
    let mut rmi = Vector::<u64>::new();
    let mut rdi = Vector::<u64>::new();
    let mut rmm = Vector::<u64>::new();
    for _i in 0..nb * w {
        rmi.push(0u64);
        rdi.push(0u64);
        rmm.push(0u64);
    }
    let mut scratch = Vector::<u32>::new();
    let mut sub = Vector::<u32>::new();
    let mut csub = Vector::<u32>::new();
    let eb = b.entry as usize * w;
    for l in 0..nl {
        let st = b.local(l as u32).storage;
        if (st == ir::LS_ARG || st == ir::LS_STATIC_REF) && l as u32 >= b.returns {
            forest.subtree(forest.local_root[l], &mut scratch, &mut sub);
            for i in 0..sub.len() {
                let p = sub[i];
                rmi.set(eb + (p / 64) as usize, rmi[eb + (p / 64) as usize] | 1u64 << (p & 63) as u64);
                rdi.set(eb + (p / 64) as usize, rdi[eb + (p / 64) as usize] | 1u64 << (p & 63) as u64);
            }
        }
    }
    let mut reached = Vector::<bool>::new();
    let mut queued = Vector::<bool>::new();
    for _i in 0..nb {
        reached.push(false);
        queued.push(false);
    }
    reached.set(b.entry as usize, true);
    let mut queue = Vector::<u32>::new();
    for i in 0..cfg.rpo.len() {
        queue.push(cfg.rpo[cfg.rpo.len() - 1 - i]);
        queued.set(cfg.rpo[i] as usize, true);
    }
    let mut mi = Vector::<u64>::new();
    let mut di = Vector::<u64>::new();
    let mut mm = Vector::<u64>::new();
    // The fixpoint over the plain event semantics: maybe rows only grow, the definite row only
    // shrinks, so every block re-queues at most once per bit.
    while queue.len() != 0 {
        let bi = queue[queue.len() - 1] as usize;
        let _ = queue.pop();
        queued.set(bi, false);
        dv_load(w, bi, &rmi, &rdi, &rmm, &mut mi, &mut di, &mut mm);
        for e in facts.ev_start[bi]..facts.ev_start[bi + 1] {
            df::apply_event(&forest, facts.events.at(e as usize), &mut scratch, &mut sub, &mut mi, &mut di, &mut mm);
        }
        for si in cfg.succ_start[bi]..cfg.succ_start[bi + 1] {
            let t = cfg.succ[si as usize] as usize;
            let mut changed = false;
            for k in 0..w {
                let mut nmi = mi[k];
                let mut ndi = di[k];
                let mut nmm = mm[k];
                if reached[t] {
                    nmi = nmi | rmi[t * w + k];
                    ndi = ndi & rdi[t * w + k];
                    nmm = nmm | rmm[t * w + k];
                }
                if nmi != rmi[t * w + k] || ndi != rdi[t * w + k] || nmm != rmm[t * w + k] {
                    rmi.set(t * w + k, nmi);
                    rdi.set(t * w + k, ndi);
                    rmm.set(t * w + k, nmm);
                    changed = true;
                }
            }
            if !reached[t] {
                reached.set(t, true);
                changed = true;
            }
            if changed && !queued[t] {
                queued.set(t, true);
                queue.push(t as u32);
            }
        }
    }
    // The judging pass. A marker's drop chain is judged from the marker's block; the chain's own
    // blocks (cut after it, with empty runs) are then skipped as terminators.
    let mut chain = Vector::<bool>::new();
    for _i in 0..nb {
        chain.push(false);
    }
    let mut smi = Vector::<u64>::new();
    let mut sdi = Vector::<u64>::new();
    let mut smm = Vector::<u64>::new();
    for bi in 0..nb {
        if !reached[bi] {
            continue;
        }
        dv_load(w, bi, &rmi, &rdi, &rmm, &mut mi, &mut di, &mut mm);
        let blk = b.block(bi as u32);
        let t = blk.term;
        let base = facts.block_base[bi];
        let mut ev = facts.ev_start[bi];
        let ev_end = facts.ev_start[bi + 1];
        for si in 0..blk.stmt_len {
            let exit = base + si * 2 + 1;
            while ev < ev_end && facts.events.at(ev as usize).point < exit {
                df::apply_event(
                    &forest,
                    facts.events.at(ev as usize),
                    &mut scratch,
                    &mut sub,
                    &mut mi,
                    &mut di,
                    &mut mm,
                );
                ev += 1;
            }
            let s = b.stmt(blk.stmt_start + si);
            if s.kind == ir::ST_STORAGE_DEAD && tracked[s.a as usize] {
                let root = forest.local_root[s.a as usize];
                let dropped = si + 1 == blk.stmt_len && t.kind == ir::TM_DROP && b.place(t.a).base == s.a;
                if dropped {
                    smi.clear();
                    sdi.clear();
                    smm.clear();
                    for k in 0..w {
                        smi.push(mi[k]);
                        sdi.push(di[k]);
                        smm.push(mm[k]);
                    }
                    let mut cb = bi;
                    let mut n: usize = 0;
                    while n <= nb {
                        n += 1;
                        let ct = b.block(cb as u32).term;
                        if ct.kind != ir::TM_DROP || b.place(ct.a).base != s.a {
                            break;
                        }
                        let r = dv_check_drop(b, &forest, &ct, &mut smi, &mut sdi, &mut smm, &mut scratch, &mut sub);
                        if r.len() != 0 {
                            dv_where(ow, b, cb, s.a);
                            return r;
                        }
                        chain.set(cb, true);
                        cb = ct.t0 as usize;
                        if b.block(cb as u32).stmt_len != 0 {
                            break;
                        }
                    }
                    forest.subtree(root, &mut scratch, &mut sub);
                    dv_prove_variants(&forest, &sub, &mut smi, &mut scratch, &mut csub);
                    if dv_any_owned(&smi, &owned, &sub) {
                        dv_where(ow, b, bi, s.a);
                        return "dead-with-unreleased-value"; // a maybe-held path the chain never drops
                    }
                } else {
                    forest.subtree(root, &mut scratch, &mut sub);
                    smi.clear();
                    for k in 0..w {
                        smi.push(mi[k]);
                    }
                    dv_prove_variants(&forest, &sub, &mut smi, &mut scratch, &mut csub);
                    if dv_any_owned(&smi, &owned, &sub) {
                        dv_where(ow, b, bi, s.a);
                        return "dead-without-drop";
                    }
                }
            }
            while ev < ev_end && facts.events.at(ev as usize).point <= exit {
                df::apply_event(
                    &forest,
                    facts.events.at(ev as usize),
                    &mut scratch,
                    &mut sub,
                    &mut mi,
                    &mut di,
                    &mut mm,
                );
                ev += 1;
            }
        }
        if t.kind == ir::TM_DROP && !chain[bi] && tracked[b.place(t.a).base as usize] {
            // An overwrite drop or a user-written destruction: judged where it stands.
            let r = dv_check_drop(b, &forest, &t, &mut mi, &mut di, &mut mm, &mut scratch, &mut sub);
            if r.len() != 0 {
                dv_where(ow, b, bi, b.place(t.a).base);
                return r;
            }
        }
        while ev < ev_end {
            df::apply_event(&forest, facts.events.at(ev as usize), &mut scratch, &mut sub, &mut mi, &mut di, &mut mm);
            ev += 1;
        }
        if t.kind == ir::TM_RETURN {
            for l in 0..nl {
                if !tracked[l] {
                    continue;
                }
                forest.subtree(forest.local_root[l], &mut scratch, &mut sub);
                if dv_any_owned(&mi, &owned, &sub) {
                    dv_where(ow, b, bi, l as u32);
                    return "return-with-live-value";
                }
            }
        }
    }
    return "";
}

// The init/move events of local `l` in `b`, one line each, for a validation report.
fn dump_events(ow: &mut bf::Owner, b: &ir::CoreBody, l: u32) {
    let mut forest = mp::MoveForest::empty();
    forest.build_into(b);
    let mut facts = bf::BodyFacts::empty();
    ow.generate_into(b, &forest, &mut facts, false);
    for e in 0..facts.events.len() {
        let ev = *facts.events.at(e);
        let mp0 = forest.paths.at(ev.path() as usize);
        if mp0.base != l || ev.kind() == bf::EV_USE {
            continue;
        }
        let mut eb: usize = 0;
        while eb + 1 < facts.block_base.len() && facts.block_base[eb + 1] <= ev.point {
            eb += 1;
        }
        eprintln(
            "  event kind {} on path {} (root {}) at point {} in bb{}",
            ev.kind(),
            ev.path(),
            mp0.parent == mp::MP_NONE,
            ev.point,
            eb,
        );
    }
}

// ---- RAII init/move/drop state machine and drop-flag elimination proofs ----------------------------------

/// Concrete runtime state of one owning slot and its drop-guard flag.
struct SlotState {
    held: bool, // true iff the slot currently owns a live resource
    flag: bool, // runtime value of the slot's drop-guard boolean
    frees: u64, // number of valid frees performed
    leaks: u64, // number of live resources abandoned without freeing
    double_frees: u64, // number of frees executed on an unheld slot
}

/// Entry state: by-value arguments arrive held (`flag == true`); locals arrive unheld (`flag == false`).
spec fn slot_entry(is_arg: bool) SlotState {
    return SlotState { held: is_arg, flag: is_arg, frees: 0, leaks: 0, double_frees: 0 };
}

/// Execute an unconditional drop (`DK_UNCOND` / `DK_OVER`).
spec fn slot_drop_uncond(s: SlotState) SlotState
    requires s.frees < 0xFFFFFFFFFFFFFFFFu64 && s.double_frees < 0xFFFFFFFFFFFFFFFFu64
{
    return if s.held {
        SlotState { held: false, flag: s.flag, frees: s.frees + 1, leaks: s.leaks, double_frees: s.double_frees }
    } else {
        SlotState { held: false, flag: s.flag, frees: s.frees, leaks: s.leaks, double_frees: s.double_frees + 1 }
    };
}

/// Execute a flag-guarded drop (`DK_COND` / `DK_OVERC`): frees iff `s.flag` is true.
spec fn slot_drop_guarded(s: SlotState) SlotState
    requires s.frees < 0xFFFFFFFFFFFFFFFFu64 && s.double_frees < 0xFFFFFFFFFFFFFFFFu64
{
    return if s.flag {
        slot_drop_uncond(s)
    } else {
        s
    };
}

/// Move out of the slot (`EV_MOVE` / `EV_MOVE_CUT`): transfers ownership away and clears the flag.
spec fn slot_move(s: SlotState) SlotState {
    return SlotState { held: false, flag: false, frees: s.frees, leaks: s.leaks, double_frees: s.double_frees };
}

/// Storage-live marker (`ST_STORAGE_LIVE`): slot starts empty and clears the flag.
spec fn slot_storage_live(s: SlotState) SlotState
    requires s.leaks < 0xFFFFFFFFFFFFFFFFu64
{
    return SlotState {
        held: false,
        flag: false,
        frees: s.frees,
        leaks: s.leaks + if s.held {
            1u64
        } else {
            0u64
        },
        double_frees: s.double_frees,
    };
}

/// Whole-local store or call destination (`ST_ASSIGN` / `TM_CALL` / `cut_sets`): stores a fresh
/// resource and sets the flag; overwriting an already-held slot without dropping first leaks it.
spec fn slot_assign(s: SlotState) SlotState
    requires s.leaks < 0xFFFFFFFFFFFFFFFFu64
{
    return SlotState {
        held: true,
        flag: true,
        frees: s.frees,
        leaks: s.leaks + if s.held {
            1u64
        } else {
            0u64
        },
        double_frees: s.double_frees,
    };
}

/// Scope exit, normal return, or unwind exit: any still-held resource leaks.
spec fn slot_exit(s: SlotState) SlotState
    requires s.leaks < 0xFFFFFFFFFFFFFFFFu64
{
    return SlotState {
        held: false,
        flag: false,
        frees: s.frees,
        leaks: s.leaks + if s.held {
            1u64
        } else {
            0u64
        },
        double_frees: s.double_frees,
    };
}

/// Abstract dataflow soundness relation between concrete `held` and `(mi, di)`.
spec fn abs_sound(held: bool, mi: bool, di: bool) bool {
    return (!di || held) && (!held || mi) && (!di || mi);
}

/// Containment of a concrete runtime flag boolean in the 2-bit flat lattice `FL_*`.
spec fn fl_contains(st: u8, b: bool) bool {
    return st == FL_FALSE && !b || st == FL_TRUE && b || st == FL_TOP;
}

/// Drop-flag bit consistency (`flag == held`) holds at entry and is preserved by every init, move,
/// storage-live, and overwrite-then-assign transition, with zero leaks and zero double-frees.
lemma drop_flag_consistency(s: SlotState, is_arg: bool)
    requires s.flag == s.held && s.frees < 0xFFFFFFFFFFFFFFFEu64 && s.leaks == 0 && s.double_frees == 0
    ensures slot_entry(is_arg).flag == slot_entry(is_arg).held
    ensures slot_move(s).flag == slot_move(s).held && slot_move(s).leaks == 0 && slot_move(s).double_frees == 0
    ensures !s.held ==> slot_storage_live(s).flag == slot_storage_live(s).held && slot_storage_live(s).leaks == 0
    ensures slot_assign(slot_drop_guarded(s)).flag == slot_assign(slot_drop_guarded(s)).held
    ensures slot_assign(slot_drop_guarded(s)).leaks == 0 && slot_assign(slot_drop_guarded(s)).double_frees == 0
{}

/// Guarded drop (`DK_COND`/`DK_OVERC`) followed by scope exit or unwind causes zero double-frees,
/// zero leaks, and frees the resource iff `s.held` was true.
lemma drop_guarded_no_leak_no_double_free(s: SlotState)
    requires s.flag == s.held && s.frees < 0xFFFFFFFFFFFFFFFEu64 && s.leaks == 0 && s.double_frees == 0
    ensures slot_drop_guarded(s).held == false
    ensures slot_drop_guarded(s).double_frees == 0 && slot_drop_guarded(s).leaks == 0
    ensures slot_drop_guarded(s).frees == s.frees + if s.held {
        1u64
    } else {
        0u64
    }
    ensures slot_exit(slot_drop_guarded(s)).leaks == 0 && slot_exit(slot_drop_guarded(s)).double_frees == 0
{}

/// Unconditional drop (`DK_UNCOND`/`DK_OVER`) on a definitely-held slot frees exactly once with
/// zero double-frees and zero leaks on exit or overwrite; a second drop after release is forbidden.
lemma drop_uncond_no_leak_no_double_free(s: SlotState)
    requires s.held && s.frees < 0xFFFFFFFFFFFFFFFEu64 && s.leaks == 0 && s.double_frees == 0
    ensures slot_drop_uncond(s).held == false
    ensures slot_drop_uncond(s).frees == s.frees + 1
    ensures slot_drop_uncond(s).double_frees == 0 && slot_drop_uncond(s).leaks == 0
    ensures slot_exit(slot_drop_uncond(s)).leaks == 0
    ensures slot_assign(slot_drop_uncond(s)).leaks == 0 && slot_assign(slot_drop_uncond(s)).held
    ensures slot_drop_uncond(slot_drop_uncond(s)).double_frees == 1
{}

/// Abstract `(mi, di)` soundness is preserved by entry, assign, move, storage-dead, and CFG join.
lemma drop_abs_soundness_preserved(held: bool, mi1: bool, di1: bool, mi2: bool, di2: bool, is_arg: bool)
    ensures abs_sound(is_arg, is_arg, is_arg)
    ensures abs_sound(true, true, true)
    ensures abs_sound(false, false, false)
    ensures abs_sound(held, mi1, di1) && abs_sound(held, mi2, di2) ==> abs_sound(held, mi1 || mi2, di1 && di2)
    ensures abs_sound(held, mi1, di1) && (!di2 || mi2) ==> abs_sound(held, mi1 || mi2, di1 && di2)
{}

/// Classification soundness (`elaborate_into`): under `abs_sound(s.held, mi, di)` and `s.flag == s.held`:
/// - `di` -> unconditional drop (`DK_UNCOND`/`DK_OVER`): 0 double-free, 0 leak.
/// - `!mi` -> omitted drop: `s.held == false`, 0 leak on exit or assign, 0 double-free.
/// - `mi && !di` -> guarded drop (`DK_COND`/`DK_OVERC`): 0 double-free, 0 leak.
lemma drop_classification_sound(s: SlotState, mi: bool, di: bool)
    requires s.flag == s.held && s.frees < 0xFFFFFFFFFFFFFFFEu64 && s.leaks == 0 && s.double_frees == 0
    requires abs_sound(s.held, mi, di)
    ensures di ==> slot_exit(slot_drop_uncond(s)).leaks == 0 && slot_drop_uncond(s).double_frees == 0
    ensures !mi ==> !s.held && slot_exit(s).leaks == 0 && slot_assign(s).leaks == 0
    ensures mi && !di ==> slot_exit(slot_drop_guarded(s)).leaks == 0 && slot_drop_guarded(s).double_frees == 0
{}

/// Partial move of a two-field aggregate `(h1, h2)`: dropping only the still-held field (`DK_FIELD`)
/// frees every live field once and never drops the moved-out field.
lemma drop_partial_aggregate_sound(s1: SlotState, s2: SlotState)
    requires !s1.held && s2.held && s2.frees < 0xFFFFFFFFFFFFFFFEu64 && s1.leaks == 0 && s1.double_frees == 0 && s2.leaks == 0 && s2.double_frees == 0
    ensures slot_exit(s1).leaks == 0 && s1.double_frees == 0
    ensures slot_exit(slot_drop_uncond(s2)).leaks == 0 && slot_drop_uncond(s2).double_frees == 0
    ensures slot_drop_uncond(s2).frees == s2.frees + 1
{}

/// The 2-bit flag lattice (`FL_BOT=0, FL_FALSE=1, FL_TRUE=2, FL_TOP=3`) under bitwise `|` is a
/// bounded join-semilattice with bottom `FL_BOT`, top `FL_TOP`, and containment preserved by join.
lemma drop_flag_lattice_laws(a: u8, b: u8, c: u8, v: bool)
    requires a <= FL_TOP && b <= FL_TOP && c <= FL_TOP
    ensures (a | b) == (b | a)
    ensures (a | b | c) == (a | (b | c))
    ensures (a | a) == a
    ensures (a | FL_BOT) == a
    ensures (a | FL_TOP) == FL_TOP
    ensures fl_contains(a, v) ==> fl_contains(a | b, v)
    ensures fl_contains(b, v) ==> fl_contains(a | b, v)
{}

/// Soundness of `refine_guarded_drops`:
/// - `FL_FALSE` proves `s.flag == false` (and thus `!s.held`), so eliminating the guarded drop is
///   semantics-preserving with 0 leaks and 0 double-frees.
/// - `FL_TRUE` proves `s.flag == true` (and thus `s.held`), so promoting the guarded drop to
///   unconditional (`DK_OVER`/`DK_UNCOND`) is semantics-preserving with 0 double-frees and 0 runtime flag.
lemma drop_flag_refinement_sound(s: SlotState)
    requires s.flag == s.held && s.frees < 0xFFFFFFFFFFFFFFFEu64 && s.leaks == 0 && s.double_frees == 0
    ensures fl_contains(FL_FALSE, s.flag) ==> slot_drop_guarded(s) == s && !s.held && slot_assign(s).leaks == 0
    ensures fl_contains(FL_TRUE, s.flag) ==> slot_drop_guarded(s) == slot_drop_uncond(s) && slot_drop_uncond(s).double_frees == 0 && slot_assign(
        slot_drop_uncond(s),
    ).leaks == 0
{}

/// Write `v` to a slot's runtime drop flag without changing `held` or counters.
spec fn slot_set_flag(s: SlotState, v: bool) SlotState {
    return SlotState { held: s.held, flag: v, frees: s.frees, leaks: s.leaks, double_frees: s.double_frees };
}

/// Forward lattice out-state of a block with entry state `in_st` and effective write `wv` (`FW_*`).
spec fn block_flag_out(in_st: u8, wv: u8) u8 {
    return if wv == FW_FALSE {
        FL_FALSE
    } else if wv == FW_TRUE {
        FL_TRUE
    } else {
        in_st
    };
}

/// Soundness of `insert_drops` intra-block coalescing, backward dead-flag-store elimination, and
/// forward redundant-same-value-write elimination:
/// - Consecutive flag writes with no intervening read observe only the final write (`v2`).
/// - Writing `v` when the flag already provably holds `v` is the identity on concrete state AND
///   preserves `block_flag_out` so simultaneous elimination leaves the fixpoint unchanged.
/// - Backward liveness transfer `live_in = (use | live_out) & ~def` is monotone.
lemma drop_flag_dse_and_redundancy_sound(s: SlotState, v1: bool, v2: bool, use_w: u64, def_w: u64, o1: u64, o2: u64)
    requires (o1 & ~o2) == 0u64
    ensures slot_set_flag(slot_set_flag(s, v1), v2) == slot_set_flag(s, v2)
    ensures fl_contains(FL_FALSE, s.flag) ==> slot_set_flag(s, false) == s
    ensures fl_contains(FL_TRUE, s.flag) ==> slot_set_flag(s, true) == s
    ensures block_flag_out(FL_FALSE, FW_FALSE) == block_flag_out(FL_FALSE, FW_NONE)
    ensures block_flag_out(FL_TRUE, FW_TRUE) == block_flag_out(FL_TRUE, FW_NONE)
    ensures block_flag_out(FL_TOP, FW_NONE) == FL_TOP
    ensures ((use_w | o1) & ~def_w & ~((use_w | o2) & ~def_w)) == 0u64
{}

/// `dv_release` clears both `mi` and `di` on mask `m` and sets `mm`: after one drop releases `m`,
/// neither an unguarded nor a guarded drop on `m` can pass `dv_check_drop` (no double-drop).
lemma drop_release_prevents_double_drop(mi: u64, di: u64, mm: u64, m: u64, bit: u64)
    requires bit < 64 && (m >> bit & 1u64) != 0u64
    ensures ((mi & ~m) >> bit & 1u64) == 0u64
    ensures ((di & ~m) >> bit & 1u64) == 0u64
    ensures ((mm | m) >> bit & 1u64) == 1u64
{}

/// Height of a 2-bit flag lattice element (`0 -> 0`, `{1,2} -> 1`, `3 -> 2`).
spec fn fl_rank(s: u8) u8 {
    return if s == FL_BOT {
        0u8
    } else if s == FL_TOP {
        2u8
    } else {
        1u8
    };
}

/// Fixpoint termination measure for the 2-bit flag propagation pass: every lattice state has rank
/// in `0..=2`, joining never decreases rank, and every strict update `(a | b) != a` increases rank
/// by at least 1, so each `(block, flag)` cell can change at most 2 times (`0 -> {1,2} -> 3`).
@prove_exhaustive
lemma drop_flag_fixpoint_bound(a: u8, b: u8)
    requires a <= FL_TOP && b <= FL_TOP
    ensures fl_rank(a) <= 2u8
    ensures fl_rank(a | b) >= fl_rank(a)
    ensures (a | b) != a ==> fl_rank(a | b) >= fl_rank(a) + 1u8
{}
