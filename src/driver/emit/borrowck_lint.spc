// Parallel borrow checking (`borrowck_all`, lazy std closure), unused-item/import/member and
// concurrency/unsafe lint passes, recursion checking, always-panics, and `lint_package`.
import borrowck::borrowck as bck;
import driver::emit::core as *;
import driver::emit::prove as *;
import atomic;
import stdlib;
import graph::items as gitems;
import driver::audit as audit;
import driver::lint_conc as lconc;
import driver::lint_doc as ldoc;
import driver::lint_style as lstyle;
import driver::lint_unsafe as lunsafe;
import lexer::token as tok;
import ast::ast as *;
import ast::facts as facts;
import module::loader as loader;
import typechecker::typechecker as tc;
import typechecker::gen_struct as gs;
import typechecker::render as rnd;
import borrowck::flow_ir as bfi;
import std::parallel::runtime as prt;
import std::parallel::sync as psync;
import std::parallel::atomics as atm;
import ir::core as irc;
import ir::lower as irl;
import prove::prove as prv;
import ir::interp as iri;
import ir::recursion as recur;
import build_system::manifest as bman;
import emit::simd_plan as sp;
import borrowck::facts as bfx;
import utils::errors as diag;
import driver::taskctl as tctl;
import driver::sched as sch;
import driver::ws_image as wsim;
import driver::util as *;
import driver::extc as *;
import driver::test as *;
import utils::diag_codes as dc;
import utils::par as par;
import build_system::ext as ext;

pub(module) fn lint_feature_unsafe(p: &mut loader::Package, only_mod: i32, fixes: *mut Vector<diag::LintFix>) {
    for m in 0..p.modules.len() {
        if !p.modules[m].has_ast || !lint_reported(p, m, only_mod) {
            continue;
        }
        let mut errs = diag::Errors::new();
        feature_lints(p, m, &mut errs);
        lint_flush(p, m, &mut errs, fixes);
    }
}

// Contiguous slice `[lo, hi)` of declarations within module `m` scheduled as one borrowck/const-eval unit.
pub(module) struct BcJob {
    pub(package) m: u32,
    pub(package) lo: u32,
    pub(package) hi: u32,
}

// Per-worker borrow-checker workspace caching ownership/drop/variance queries and lowering kept Core IR bodies.
pub(module) struct BcSlot {
    pub(package) ow: bfx::Owner,
    pub(package) ctx: bfi::BorrowCtx,
    pub(package) type_free_memo: Vector<u64>,
    pub(package) carries_borrow_memo: Vector<u64>,
    pub(package) free_ext_memo: Map<u64, u64>,
    pub(package) free_derive_memo: Map<u64, u64>,
    pub(package) carries_memo: Map<u64, u8>,
    pub(package) variance_of: Map<u64, u64>,
    pub(package) bodies: Vector<irl::Lowerer>,
    pub(package) keep: irl::Keep,
    pub(package) e0507_used: Vector<u64>,
}

unsafe extend BcSlot as Send {}

// Shared driver state for parallel borrow checking and Core IR lowering across `BcJob` slices.
// `mod_left` tracks remaining jobs per module so bodies can be released as soon as a module finishes.
pub(module) struct BcStage {
    pub(package) p: *mut loader::Package,
    pub(package) jobs: *const Vector<BcJob>,
    pub(package) outs: *mut Option<Box<diag::Errors>>,
    pub(package) slots: *const UnsafeCell<Vector<Option<BcSlot>>>,
    pub(package) mod_left: *mut u32,
    pub(package) master: *mut irl::Keep,
    pub(package) nbodies: *const usize,
    pub(package) validate: bool,
    pub(package) stream_release: bool,
    pub(package) memos: *const bfx::SharedMemos,
}

fn bc_slot_new(p: *const loader::Package) BcSlot {
    let mut s = BcSlot { ow: bfx::Owner::new(p), ctx: bfi::BorrowCtx::new(), keep: irl::Keep::new() };
    s.ctx.st = bc_stats_new();
    return s;
}

pub(module) fn bc_job_w(ctx: *mut void, j: u32, wid: usize) {
    let st = unsafe &*(ctx as *const BcStage);
    let p = unsafe &mut *st.p;
    let job = *(unsafe &*st.jobs).at(j as usize);
    let m = job.m as usize;
    let pkg = st.p;
    prt::preempt_mask_enter();
    let slot_cell = unsafe &mut *((*(*st.slots).get()).as_mut_ptr() + wid);
    let mut slot = replace(slot_cell, Option::<BcSlot>::None).unwrap_or(bc_slot_new(st.p));
    let ts = slot.ctx.st.pr.start();
    let mut keep = replace(&mut slot.keep, irl::Keep::new());
    keep.clear();
    {
        let mm = &p.modules[m];
        let mut tck = tc::TypeChecker::new(unsafe &mut *mm.ast.get(), &mm.source, pkg);
        tck.type_free_memo = replace(&mut slot.type_free_memo, Vector::<u64>::new());
        tck.carries_borrow_memo = replace(&mut slot.carries_borrow_memo, Vector::<u64>::new());
        tck.free_ext_memo = replace(&mut slot.free_ext_memo, Map::<u64, u64>::new());
        tck.free_derive_memo = replace(&mut slot.free_derive_memo, Map::<u64, u64>::new());
        tck.carries_memo = replace(&mut slot.carries_memo, Map::<u64, u8>::new());
        tck.variance_of = replace(&mut slot.variance_of, Map::<u64, u64>::new());
        tck.bc_e0507_used = replace(&mut slot.e0507_used, Vector::<u64>::new());
        if st.master != null {
            slot.ctx.keep = if p.jobs == 1 {
                st.master
            } else {
                let chunk_n = (job.hi - job.lo) as usize;
                let res_n = (unsafe st.nbodies[m]).min(chunk_n * 2 + 8);
                keep.enable_batch_spill();
                keep.reserve(res_n);
                &mut keep
            };
        }
        slot.ctx.validate = st.validate;
        slot.ow.shared = st.memos;
        let mut bodies = replace(&mut slot.bodies, Vector::<irl::Lowerer>::new());
        bodies.truncate(0);
        slot.ctx.st.pr.stop(bfi::BP_SETUP, ts);
        for k in job.lo as usize..job.hi as usize {
            let it = p.sched.by_node[k] as usize;
            let meta = *p.idx().items.at(it);
            if meta.owner != loader::ITEM_NONE && p.idx().items.at(meta.owner as usize).kind != loader::ItemKind::IK_EXTEND as u8 {
                continue;
            }
            let kd = meta.kind;
            if kd == loader::ItemKind::IK_EXTEND as u8 {
                tck.bc_check_assoc_lifetimes(meta.node);
                *unsafe &mut *(st.outs + it) = take_errs(&mut tck.errors);
                continue;
            }
            if kd != loader::ItemKind::IK_FUNCTION as u8 && kd != loader::ItemKind::IK_METHOD as u8 && kd != loader::ItemKind::IK_STRUCT as u8 && kd != loader::ItemKind::IK_ENUM as u8 && !bc_iface_item(
                p,
                &meta,
            ) {
                continue;
            }
            tck.bc_item(meta.node, &mut slot.ow, &mut slot.ctx, &mut bodies);
            *unsafe &mut *(st.outs + it) = take_errs(&mut tck.errors);
        }
        slot.type_free_memo = replace(&mut tck.type_free_memo, Vector::<u64>::new());
        slot.carries_borrow_memo = replace(&mut tck.carries_borrow_memo, Vector::<u64>::new());
        slot.free_ext_memo = replace(&mut tck.free_ext_memo, Map::<u64, u64>::new());
        slot.free_derive_memo = replace(&mut tck.free_derive_memo, Map::<u64, u64>::new());
        slot.carries_memo = replace(&mut tck.carries_memo, Map::<u64, u8>::new());
        slot.variance_of = replace(&mut tck.variance_of, Map::<u64, u64>::new());
        slot.e0507_used = replace(&mut tck.bc_e0507_used, Vector::<u64>::new());
        slot.bodies = bodies;
    }
    slot.ctx.keep = null;
    let ce = p.cir as *mut iri::Interp;
    if st.master != null && p.jobs != 1 {
        let tk = slot.ctx.st.pr.start();
        keep.flush_batch_spill(unsafe &mut *st.master);
        if ce != null {
            unsafe (*ce).eng_lock();
        }
        unsafe (&mut *st.master).absorb(&mut keep);
        if ce != null {
            unsafe (*ce).eng_unlock();
        }
        slot.ctx.st.pr.stop(bfi::BP_KEEP, tk);
    }
    keep.clear();
    slot.keep = keep;
    *slot_cell = Some(slot);
    prt::preempt_mask_exit();
    if unsafe atomic::sub_u32(st.mod_left + m, 1, 3) != 1 {
        return;
    }
    p.set_module_states(m, loader::IS_IR_READY);
    let _ = replace(&mut p.modules[m].ast.get_mut().last_use, Vector::<NodeId>::new());
    if st.stream_release && !p.in_std(m) && p.module_can_release_early(m) {
        p.modules[m].ast.get_mut().release_bodies();
    }
}

const BC_CHUNK: u32 = 64;

pub(module) fn bc_jobs(p: &loader::Package, out: &mut Vector<BcJob>) {
    let split = p.jobs != 1;
    for m in 0..p.modules.len() {
        if !p.modules.at(m).has_ast || p.bc_lazy(m) {
            continue;
        }
        let lo0 = p.idx().mod_items[m];
        let hi0 = p.idx().mod_items[m + 1];
        if !split || hi0 - lo0 <= BC_CHUNK + BC_CHUNK / 2 {
            out.push(BcJob { m: m as u32, lo: lo0, hi: hi0 });
            continue;
        }
        let mut lo = lo0;
        while lo < hi0 {
            let hi = (lo + BC_CHUNK).min(hi0);
            out.push(BcJob { m: m as u32, lo: lo, hi: hi });
            lo = hi;
        }
    }
}

// Compute the transitive closure of reachable `std` items referenced from project code (including
// `free` methods and interface conformances) so borrowck lowers only live `std` bodies.
fn bc_std_closure(p: &mut loader::Package, st: &BcStage, testing: bool) {
    let n = p.modules.len();
    let nitems = p.idx().items.len();
    let mut queued = Vector::<bool>::new();
    queued.resize_default(nitems);
    let mut round = Vector::<u32>::new();
    let mut conf_ix = Map::<u64, u64>::new();
    let mut confs = Vector::<Vector<u32>>::new();
    let prove_on = (p.cg & bman::CG_NO_PROVE) == 0;
    let free_key = fnv_cont(FNV_BASIS, "free");
    let mut mod_touched = Vector::<bool>::new();
    mod_touched.resize_default(n);
    let mut mod_frees = Vector::<Vector<u32>>::with_capacity(n);
    let mut mod_specs = Vector::<Vector<u32>>::with_capacity(n);
    for _m in 0..n {
        mod_frees.push(Vector::<u32>::new());
        mod_specs.push(Vector::<u32>::new());
    }
    let mut iface_ix = Map::<u64, u64>::new();
    let mut iface_specs = Vector::<Vector<u32>>::new();
    for m in 0..n {
        if !p.modules.at(m).has_ast || !p.bc_lazy(m) {
            continue;
        }
        let a = p.module_ast_const(m as ModuleId);
        for k in p.idx().mod_items[m]..p.idx().mod_items[m + 1] {
            let it = *p.idx().items.at(k as usize);
            if !bc_body_item(p, &it) {
                continue;
            }
            if reach_root(p, a, m as ModuleId, it.node, testing, false) {
                bc_queue(&mut queued, &mut round, k);
            }
            if it.owner != loader::ITEM_NONE && p.idx().items.at(it.owner as usize).kind == loader::ItemKind::IK_EXTEND as u8 && a.ext(
                p.idx().items.at(it.owner as usize).node,
            ).extend_def.interface_type != NODE_NONE {
                let key = fn_name_key(p, m as ModuleId, it.node);
                if !conf_ix.contains_key(&key) {
                    conf_ix.insert(key, confs.len() as u64);
                    confs.push(Vector::<u32>::new());
                }
                confs.index_mut((*conf_ix.get(&key).unwrap()) as usize).push(k);
                let ext_node = p.idx().items.at(it.owner as usize).node;
                if key == free_key {
                    mod_frees.index_mut(m).push(k);
                    let tdef = a.resolution_def(a.ext(ext_node).extend_def.target_type);
                    if tdef.node != NODE_NONE && tdef.module as usize < n && tdef.module as usize != m {
                        mod_frees.index_mut(tdef.module as usize).push(k);
                    }
                }
                if prove_on && a.at_const(it.node).kind == NodeKind::NODE_FUNCTION && a.ext(it.node).function.is_spec() {
                    mod_specs.index_mut(m).push(k);
                    let idef = a.resolution_def(a.ext(ext_node).extend_def.interface_type);
                    if idef.node != NODE_NONE {
                        let ik = idef.module as u64 << 32 | idef.node as u64;
                        if !iface_ix.contains_key(&ik) {
                            iface_ix.insert(ik, iface_specs.len() as u64);
                            iface_specs.push(Vector::<u32>::new());
                        }
                        iface_specs.index_mut((*iface_ix.get(&ik).unwrap()) as usize).push(k);
                    }
                }
            }
        }
        if prove_on {
            for c in 0..a.contracts.len() {
                let r = *a.contracts.at(c);
                if r.kind != CT_TYPE_INVARIANT || r.binder == NODE_NONE {
                    continue;
                }
                let it = p.item_of(m as ModuleId, r.binder);
                if it != loader::ITEM_NONE && bc_body_item(p, p.idx().items.at(it as usize)) {
                    mod_specs.index_mut(m).push(it);
                }
            }
        }
    }
    let kp = unsafe &mut *st.master;
    let slot_cell = unsafe &mut *(*(*st.slots).get()).as_mut_ptr();
    let mut slot = replace(slot_cell, Option::<BcSlot>::None).unwrap_or(bc_slot_new(st.p));
    slot.ctx.keep = st.master;
    slot.ctx.validate = st.validate;
    slot.ow.shared = st.memos;
    let mut bodies = replace(&mut slot.bodies, Vector::<irl::Lowerer>::new());
    bodies.truncate(0);
    let mut scanned: usize = 0;
    let mut scan_raw = Vector::<u8>::new();
    let mut scan_scratch = irc::CoreBody::new(DefId { module: 0, node: NODE_NONE }, 0);
    let mut bt = BcTouch {
        p: st.p,
        dropped: false,
        seen_ty: Set::<u64>::new(),
        seen_decl: Set::<u64>::new(),
        mod_touched: mod_touched,
        mod_frees: mod_frees,
        mod_specs: mod_specs,
        queued: queued,
        round: round,
    };
    loop {
        for i in scanned..kp.kept.len() {
            let b = kp.body_or_unpack(i, &mut scan_raw, &mut scan_scratch);
            if b.module as usize < n && p.bc_lazy(b.module as usize) {
                bt.touch_mod(b.module as usize);
            }
            let rt = refines_target_of(p, b.owner);
            if rt.node != NODE_NONE && rt.module as usize < n && p.bc_lazy(rt.module as usize) {
                let rit = p.item_of(rt.module, rt.node);
                if rit != loader::ITEM_NONE && bc_body_item(p, p.idx().items.at(rit as usize)) {
                    bc_queue(&mut bt.queued, &mut bt.round, rit);
                }
            }
            for l in 0..b.locals_len() {
                bt.touch_ty(b.module, b.local(l as u32).ty, 0);
            }
            for k in 0..b.blocks_len() {
                let t = &b.block(k as u32).term;
                if t.kind == irc::TM_DROP && !bt.dropped {
                    bt.dropped = true;
                    for tm in 0..n {
                        if bt.mod_touched[tm] {
                            let v = bt.mod_frees.at(tm);
                            for j in 0..v.len() {
                                bc_queue(&mut bt.queued, &mut bt.round, v[j]);
                            }
                        }
                    }
                }
                if t.kind != irc::TM_CALL || t.callee.node == NODE_NONE || t.callee.module as usize >= n {
                    continue;
                }
                let it = p.item_of(t.callee.module, t.callee.node);
                if it != loader::ITEM_NONE {
                    if p.bc_lazy(t.callee.module as usize) && bc_body_item(p, p.idx().items.at(it as usize)) {
                        bc_queue(&mut bt.queued, &mut bt.round, it);
                    }
                } else if p.module_ast_const(t.callee.module).at_const(t.callee.node).kind == NodeKind::NODE_FUNCTION {
                    let ic = p.module_ast_const(t.callee.module).container_of(t.callee.node);
                    let ii = if ic == NODE_NONE {
                        loader::ITEM_NONE
                    } else {
                        p.item_of(t.callee.module, ic)
                    };
                    if ii != loader::ITEM_NONE && p.bc_lazy(t.callee.module as usize) && bc_iface_item(
                        p,
                        p.idx().items.at(ii as usize),
                    ) {
                        bc_queue(&mut bt.queued, &mut bt.round, ii);
                    }
                    if let Some(x) = conf_ix.get(&fn_name_key(p, t.callee.module, t.callee.node)) {
                        let v = confs.at((*x) as usize);
                        for j in 0..v.len() {
                            bc_queue(&mut bt.queued, &mut bt.round, v[j]);
                        }
                    }
                    if prove_on && ic != NODE_NONE {
                        let ik = t.callee.module as u64 << 32 | ic as u64;
                        if let Some(x) = iface_ix.get(&ik) {
                            let v = iface_specs.at((*x) as usize);
                            for j in 0..v.len() {
                                bc_queue(&mut bt.queued, &mut bt.round, v[j]);
                            }
                        }
                    }
                }
            }
            for k in 0..b.consts_len() {
                let c = b.constant(k as u32);
                if c.kind != irc::CK_ITEM || c.item.node == NODE_NONE || c.item.module as usize >= n || !p.bc_lazy(
                    c.item.module as usize,
                ) {
                    continue;
                }
                let it = p.item_of(c.item.module, c.item.node);
                if it != loader::ITEM_NONE && bc_body_item(p, p.idx().items.at(it as usize)) {
                    bc_queue(&mut bt.queued, &mut bt.round, it);
                }
            }
        }
        scanned = kp.kept.len();
        if bt.round.len() == 0 {
            break;
        }
        bt.round.sort();
        let mut i: usize = 0;
        while i < bt.round.len() {
            let m = p.idx().items.at(bt.round[i] as usize).module as usize;
            let mm = &p.modules[m];
            let mut tck = tc::TypeChecker::new(unsafe &mut *mm.ast.get(), &mm.source, st.p);
            tck.type_free_memo = replace(&mut slot.type_free_memo, Vector::<u64>::new());
            tck.carries_borrow_memo = replace(&mut slot.carries_borrow_memo, Vector::<u64>::new());
            tck.free_ext_memo = replace(&mut slot.free_ext_memo, Map::<u64, u64>::new());
            tck.free_derive_memo = replace(&mut slot.free_derive_memo, Map::<u64, u64>::new());
            tck.carries_memo = replace(&mut slot.carries_memo, Map::<u64, u8>::new());
            tck.variance_of = replace(&mut slot.variance_of, Map::<u64, u64>::new());
            tck.bc_e0507_used = replace(&mut slot.e0507_used, Vector::<u64>::new());
            tck.type_free_memo.clear_copy();
            tck.carries_borrow_memo.clear_copy();
            tck.free_ext_memo.clear();
            tck.free_derive_memo.clear();
            tck.carries_memo.clear();
            tck.variance_of.clear();
            while i < bt.round.len() && p.idx().items.at(bt.round[i] as usize).module as usize == m {
                let it = bt.round[i] as usize;
                tck.bc_item(p.idx().items.at(it).node, &mut slot.ow, &mut slot.ctx, &mut bodies);
                *unsafe &mut *(st.outs + it) = take_errs(&mut tck.errors);
                i += 1;
            }
            slot.type_free_memo = replace(&mut tck.type_free_memo, Vector::<u64>::new());
            slot.carries_borrow_memo = replace(&mut tck.carries_borrow_memo, Vector::<u64>::new());
            slot.free_ext_memo = replace(&mut tck.free_ext_memo, Map::<u64, u64>::new());
            slot.free_derive_memo = replace(&mut tck.free_derive_memo, Map::<u64, u64>::new());
            slot.carries_memo = replace(&mut tck.carries_memo, Map::<u64, u8>::new());
            slot.variance_of = replace(&mut tck.variance_of, Map::<u64, u64>::new());
            slot.e0507_used = replace(&mut tck.bc_e0507_used, Vector::<u64>::new());
        }
        bt.round.truncate(0);
    }
    slot.bodies = bodies;
    slot.ctx.keep = null;
    *slot_cell = Some(slot);
}

fn fn_name_key(p: &loader::Package, m: ModuleId, node: NodeId) u64 {
    let a = p.module_ast_const(m);
    let s = a.at_const(a.ext_name(node)).as_data.name.text;
    return fnv_cont(FNV_BASIS, p.modules.at(m as usize).source.as_str().slice(s.start as usize, s.end as usize));
}

fn bc_queue(queued: &mut Vector<bool>, round: &mut Vector<u32>, it: u32) {
    if !queued[it as usize] {
        queued.set(it as usize, true);
        round.push(it);
    }
}

// Transitive reachability cursor used by `bc_std_closure` to mark touched `std` types, `free` impls, and specs.
struct BcTouch {
    p: *const loader::Package,
    dropped: bool,
    seen_ty: Set<u64>,
    seen_decl: Set<u64>,
    mod_touched: Vector<bool>,
    mod_frees: Vector<Vector<u32>>,
    mod_specs: Vector<Vector<u32>>,
    queued: Vector<bool>,
    round: Vector<u32>,
}

extend BcTouch {
    fn touch_mod(self: &mut Self, m: usize) {
        if m < self.mod_touched.len() && !self.mod_touched[m] {
            self.mod_touched.set(m, true);
            let v = self.mod_specs.at(m);
            for j in 0..v.len() {
                bc_queue(&mut self.queued, &mut self.round, v[j]);
            }
            if self.dropped {
                let f = self.mod_frees.at(m);
                for j in 0..f.len() {
                    bc_queue(&mut self.queued, &mut self.round, f[j]);
                }
            }
        }
    }

    fn touch_ty(self: &mut Self, m: ModuleId, ty: TypeId, depth: u32) {
        let p = unsafe &*self.p;
        if depth >= 16 || ty == TYPE_NONE || m as usize >= p.modules.len() || !p.modules.at(m as usize).has_ast {
            return;
        }
        let tk = m as u64 << 32 | ty as u64;
        if self.seen_ty.contains(&tk) {
            return;
        }
        let a = p.module_ast_const(m);
        if !a.type_valid(ty) {
            return;
        }
        if depth + 1 < 16 {
            self.seen_ty.insert(tk);
        }
        let y = *a.type_at(ty);
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            self.touch_decl(y.module, y.as_data.decl, depth);
            return;
        }
        if y.kind == TypeKind::TYPE_INSTANCE || y.kind == TypeKind::TYPE_FUNCTION || y.kind == TypeKind::TYPE_DYN || y.kind == TypeKind::TYPE_ASSOC {
            let r = y.rec();
            if r != NO_REC {
                let ins = *a.instance(r);
                if y.kind == TypeKind::TYPE_INSTANCE {
                    self.touch_decl(ins.module, ins.decl, depth);
                } else if y.kind == TypeKind::TYPE_ASSOC && ins.module as usize < p.modules.len() && p.bc_lazy(
                    ins.module as usize,
                ) {
                    self.touch_mod(ins.module as usize);
                }
                for i in 0..ins.n as usize {
                    self.touch_ty(m, ins.args[i], depth + 1);
                }
            }
            return;
        }
        if y.kind == TypeKind::TYPE_FIELD_PROJECTION {
            self.touch_ty(m, y.as_data.proj.owner, depth + 1);
            return;
        }
        if y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_SLICE {
            self.touch_ty(m, y.as_data.elem, depth + 1);
        } else if y.kind == TypeKind::TYPE_ARRAY {
            self.touch_ty(m, y.as_data.arr.elem, depth + 1);
        }
    }

    fn touch_decl(self: &mut Self, dm: ModuleId, dn: NodeId, depth: u32) {
        let p = unsafe &*self.p;
        if dm as usize >= p.modules.len() || !p.modules.at(dm as usize).has_ast {
            return;
        }
        if p.bc_lazy(dm as usize) {
            self.touch_mod(dm as usize);
        }
        if dn == NODE_NONE || depth + 1 >= 16 {
            return;
        }
        let dk = dm as u64 << 32 | dn as u64;
        if self.seen_decl.contains(&dk) {
            return;
        }
        self.seen_decl.insert(dk);
        let da = p.module_ast_const(dm);
        let nk = da.at_const(dn).kind;
        if nk != NodeKind::NODE_STRUCT && nk != NodeKind::NODE_ENUM {
            return;
        }
        let ag = da.ext_agg(dn);
        let ms = ag.members;
        for i in 0..ms.len {
            let mid = da.list(ms)[i as usize];
            let mk = da.at_const(mid).kind;
            if mk == NodeKind::NODE_FIELD || ag.is_tuple {
                self.touch_ty(dm, da.member_ty(mid), depth + 1);
            } else if mk == NodeKind::NODE_VARIANT {
                let pl = da.at_const(mid).as_data.variant.payload;
                for j in 0..pl.len {
                    self.touch_ty(dm, da.member_ty(da.list(pl)[j as usize]), depth + 1);
                }
            }
        }
        let gs = da.ghosts_of(dn);
        for i in 0..gs.len {
            self.touch_ty(dm, da.member_ty(da.list(gs)[i as usize]), depth + 1);
        }
    }
}

pub(package) const fn bc_body_item(p: &loader::Package, it: &loader::ItemMeta) bool {
    if it.kind != loader::ItemKind::IK_FUNCTION as u8 && it.kind != loader::ItemKind::IK_METHOD as u8 {
        return false;
    }
    return it.owner == loader::ITEM_NONE || p.idx().items.at(it.owner as usize).kind == loader::ItemKind::IK_EXTEND as u8;
}

const fn bc_iface_item(p: &loader::Package, it: &loader::ItemMeta) bool {
    if it.kind != loader::ItemKind::IK_INTERFACE as u8 {
        return false;
    }
    let a = p.module_ast_const(it.module);
    let ms = a.ext(it.node).interface_def.items;
    for j in 0..ms.len {
        let f = a.list(ms)[j as usize];
        if a.at_const(f).kind == NodeKind::NODE_FUNCTION && a.ext(f).function.body != NODE_NONE {
            return true;
        }
    }
    return false;
}

// Parallel pre-scan context computing per-module reference bitrows and body counts for borrowck scheduling.
struct BcPre {
    pub(package) p: *const loader::Package,
    pub(package) cx: *const loader::ReachCtx,
    pub(package) refs: *mut u64,
    pub(package) w: usize,
    pub(package) bodies: *mut usize,
    pub(package) scans: *mut loader::ReachScan,
}

fn bc_pre_job(ctx: *mut void, j: u32) {
    let st = unsafe &*(ctx as *const BcPre);
    let p = unsafe &*st.p;
    let m = j as usize;
    p.mod_refs_row(m, unsafe SliceMut::<u64> { ptr: st.refs + m * st.w, len: st.w });
    *unsafe &mut *(st.bodies + m) = irl::module_bodies(p, m);
    if st.scans != null {
        *unsafe &mut *(st.scans + m) = p.co_scan(m, unsafe &*st.cx);
    }
}

/// Borrow-check every module (in parallel chunks when `p.jobs != 1`), publishing diagnostics
/// and kept Core IR bodies in deterministic module/item order. Under `Package::lazy_std`, lazy
/// std modules lower only reachable items. Returns `false` if any module reported an error.
pub(package) fn borrowck_all(p: &mut loader::Package, keep: *mut irl::Keep, testing: bool, allow_early_release: bool) bool {
    return borrowck_all_co(p, keep, testing, allow_early_release, null);
}

pub(module) fn borrowck_all_co(
    p: &mut loader::Package,
    keep: *mut irl::Keep,
    testing: bool,
    allow_early_release: bool,
    co_out: *mut Vector<wsim::WsCoInfo>,
) bool {
    let mut st0 = bc_stats_new();
    let tp = st0.pr.start();
    publish_checkpoint(p, keep);
    st0.pr.stop(bfi::BP_PUBLISH, tp);
    let n = p.modules.len();
    let tr = st0.pr.start();
    let reach = p.co_state == 0 || p.cancel_state == 0;
    let cx = p.reach_ctx();
    let w = (n + 63) / 64;
    let mut refs = Vector::<u64>::new();
    refs.resize_default(n * w);
    let mut bodies = Vector::<usize>::new();
    bodies.resize_default(n);
    let mut scans = Vector::<loader::ReachScan>::new();
    if reach {
        scans.reserve(n);
        for _ in 0..n {
            scans.push(loader::ReachScan::new());
        }
    }
    let mut pre = BcPre {
        p: p,
        cx: &cx,
        refs: refs.as_mut_ptr(),
        w: w,
        bodies: bodies.as_mut_ptr(),
        scans: if reach {
            scans.as_mut_ptr()
        } else {
            null
        },
    };
    let mut gp = sch::Jobs::independent(n);
    for m in 0..n {
        gp.cost.set(m, p.modules[m].source.len() as u64);
    }
    gp.sort_cost = true;
    sch::run_jobs(&mut gp, p.jobs, bc_pre_job, &mut pre, null);
    p.mod_refs = refs;
    p.mod_refs_w = w;
    p.mod_refs_ready = true;
    if reach {
        p.reach_solve(&scans);
        if co_out != null {
            let out_c = unsafe &mut *co_out;
            out_c.truncate(0);
            out_c.reserve(n);
            for m in 0..n {
                out_c.push(wsim::capture_co_info(p, m, scans.at(m)));
            }
        }
    }
    scans = Vector::<loader::ReachScan>::new();
    st0.pr.stop(bfi::BP_REACH, tr);
    let tk = st0.pr.start();
    if keep != null {
        let mut nb: usize = 0;
        for m in 0..n {
            nb += bodies[m];
        }
        unsafe (&mut *keep).reserve_bodies(nb);
        let cirk = p.cir as *mut iri::Interp;
        if cirk != null {
            unsafe (*cirk).keep_view_set(keep);
        }
    }
    st0.pr.stop(bfi::BP_KEEP, tk);
    let ts = st0.pr.start();
    let par = p.jobs != 1 && n > 1;
    if par {
        set_stage_locks(p, true);
    }
    let mut jobs = Vector::<BcJob>::new();
    bc_jobs(p, &mut jobs);
    let ni = p.idx().items.len();
    let mut outs = Vector::<Option<Box<diag::Errors>>>::with_capacity(ni);
    for _ in 0..ni {
        outs.push(Option::<Box<diag::Errors>>::None);
    }
    let nw_bc = p.jobs.max(1) as usize;
    let mut bc_slots_vec = Vector::<Option<BcSlot>>::with_capacity(nw_bc);
    for _ in 0..nw_bc {
        bc_slots_vec.push(Option::<BcSlot>::None);
    }
    let slots = UnsafeCell::<Vector<Option<BcSlot>>>::new(bc_slots_vec);
    let memos = if par {
        Some(bfx::SharedMemos::new(p))
    } else {
        Option::<bfx::SharedMemos>::None
    };
    let cir_p = p.cir as *const iri::Interp;
    let mut has_pending_eval = false;
    if cir_p != null {
        let c = unsafe &*cir_p;
        for k in 0..c.pending.len() {
            if !p.in_std(c.pending_module(k) as usize) {
                has_pending_eval = true;
                break;
            }
        }
        if !has_pending_eval {
            for k in 0..c.pending_consts.len() {
                if !p.in_std((c.pending_consts[k] >> 32) as usize) {
                    has_pending_eval = true;
                    break;
                }
            }
        }
    }
    let stream_release = allow_early_release && keep != null && !testing && !has_pending_eval && stdlib::getenv(
        "SC_LIR_EVAL",
    ) == null && stdlib::getenv("SC_FACTS_CHECK") == null && p.can_release_bodies_early();
    let mut mod_left = Vector::<u32>::new();
    mod_left.resize_default(n);
    for j in 0..jobs.len() {
        let mj = jobs[j].m as usize;
        mod_left.set(mj, mod_left[mj] + 1);
    }
    let mut st = BcStage {
        p: p,
        jobs: &jobs,
        outs: outs.index_mut(0),
        slots: &slots,
        mod_left: mod_left.as_mut_ptr(),
        master: keep,
        nbodies: bodies.as_ptr(),
        validate: stdlib::getenv("SC_BC_VALIDATE") != null,
        stream_release: stream_release,
        memos: switch &memos {
            Some(x) => x,
            None => null,
        },
    };
    let mut g = sch::Jobs::independent(jobs.len());
    for j in 0..jobs.len() {
        let mj = jobs[j].m as usize;
        let tot_it = (p.idx().mod_items[mj + 1] - p.idx().mod_items[mj]).max(1) as u64;
        let ch_it = (jobs[j].hi - jobs[j].lo).max(1) as u64;
        let share = (p.modules[mj].source.len() as u64 * ch_it + tot_it - 1) / tot_it;
        g.est.set(j, share * 8);
        g.cost.set(j, share);
    }
    g.sort_cost = true;
    let ctl = tctl::Ctl::new(tctl::budget_from_env());
    if p.icost_on {
        let mut s0 = bc_slot_new(p);
        s0.ctx.st.all = true;
        unsafe (*slots.get()).set(0, Some(s0));
    }
    st0.pr.stop(bfi::BP_SETUP, ts);
    sch::run_jobs_workers(&mut g, p.jobs, bc_job_w, &mut st, &ctl);
    let tf = st0.pr.start();
    if par {
        set_stage_locks(p, false);
    }
    if p.lazy_std && keep != null {
        bc_std_closure(p, &st, testing);
    }
    for m in 0..n {
        if !p.modules[m].has_ast {
            p.set_module_states(m, loader::IS_IR_READY);
        } else if p.bc_lazy(m) {
            p.set_module_states(m, loader::IS_IR_READY);
            let _ = replace(&mut p.modules[m].ast.get_mut().last_use, Vector::<NodeId>::new());
        }
    }
    let mut ok = true;
    for m in 0..n {
        let mut errs = diag::Errors::new();
        for it in p.idx().mod_items[m] as usize..p.idx().mod_items[m + 1] as usize {
            append_errs(&mut errs, outs.index_mut(it));
        }
        errs.finalize(&p.modules[m].source, &p.modules[m].file);
        if errs.has_errors() {
            ok = false;
            errs.log();
        }
    }
    st0.pr.stop(bfi::BP_SETUP, tf);
    {
        let all = unsafe &mut *slots.get();
        let mut st9 = st0;
        let mut first: usize = all.len();
        for i in 0..all.len() {
            if let Some(sl) = all.at(i) {
                st9.merge(&sl.ctx.st);
                for k in 0..sl.e0507_used.len() {
                    let ev = sl.e0507_used[k];
                    let em = (ev >> 32) as usize;
                    if em < p.modules.len() && p.modules[em].has_ast {
                        p.modules[em].ast.get_mut().unsafe_e0507_used.push((ev & 0xFFFFFFFFu64) as u32);
                    }
                }
                if first == all.len() {
                    first = i;
                }
            }
        }
        if first < all.len() {
            let c0 = all.index_mut(first).as_mut().unwrap();
            bc_stats_print(&st9, &c0.ctx);
            if p.icost_on {
                p.icost_bc = replace(&mut c0.ctx.st.body_ns, Vector::<u64>::new());
                p.icost_lw = replace(&mut c0.ctx.st.lower_ns, Vector::<u64>::new());
            }
        }
    }
    return ok;
}

fn bc_stats_new() bfi::BcStats {
    return bfi::BcStats::new(stdlib::getenv("SC_BORROW_STATS") != null, stdlib::getenv("SC_BUILD_MEM") != null);
}

fn bc_stats_print(st: &bfi::BcStats, ctx: &bfi::BorrowCtx) {
    if st.pr.on {
        let mut rep = String::new();
        st.report(ctx, &mut rep);
        rep.eprint();
    }
}

// Source-span record of a top-level item inspected by the unused-item lint pass.
struct LintEnt {
    pub(package) start: u32,
    pub(package) end: u32,
    pub(package) node: NodeId,
    pub(package) root: bool,
}

const LINT_NONE: u32 = 0xFFFFFFFF;
const LINT_IFACE: u32 = 0x80000000;

const fn lint_ent_cmp(a: &LintEnt, b: &LintEnt) i32 {
    if a.start < b.start {
        return -1;
    }
    if a.start > b.start {
        return 1;
    }
    return 0;
}

fn lint_flush(p: &mut loader::Package, m: usize, errs: &mut diag::Errors, fixes: *mut Vector<diag::LintFix>) {
    if fixes != null {
        for k in 0..errs.fixes.len() {
            let mut f = errs.fixes[k];
            f.module = m as u32;
            unsafe (*fixes).push(f);
        }
    }
    if errs.has_warnings() {
        p.lint_warnings = p.lint_warnings + errs.warns.len() as u32;
        if fixes == null {
            errs.finalize(&p.modules[m].source, &p.modules[m].file);
            errs.log();
        }
    }
}

const fn lint_owner(ents: &Vector<LintEnt>, pos: u32) i64 {
    let mut lo: usize = 0;
    let mut hi = ents.len();
    while lo < hi {
        let mid = (lo + hi) / 2;
        if ents[mid].start <= pos {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    if lo == 0 {
        return -1;
    }
    let e = ents[lo - 1];
    if pos < e.end {
        return lo as i64 - 1;
    }
    return -1;
}

fn lint_build_entries(p: &loader::Package, m: usize, only_mod: i32, ents: &mut Vector<LintEnt>) {
    let a = p.module_ast_const(m as ModuleId);
    let reported = lint_reported(p, m, only_mod);
    let items = a.at_const(a.root).as_data.program.items;
    for i in 0..items.len {
        let iid = a.list(items)[i as usize];
        let it = a.at_const(iid);
        if it.kind == NodeKind::NODE_IMPORT || p.is_gen_tmpl_ext(m as ModuleId, iid) || p.is_gen_synth(
            m as ModuleId,
            iid,
        ) {
            continue;
        }
        if it.kind == NodeKind::NODE_EXTEND {
            let in_iface = a.ext(iid).extend_def.interface_type != NODE_NONE;
            ents.push(LintEnt { start: it.span.start, end: it.span.start + 1, node: iid, root: in_iface });
            let ms = a.ext(iid).extend_def.items;
            for j in 0..ms.len {
                let mid = a.list(ms)[j as usize];
                let msp = a.at_const(mid).span;
                ents.push(
                    LintEnt {
                        start: msp.start,
                        end: msp.end,
                        node: mid,
                        root: !(reported && lint_item_candidate(a, mid, in_iface, lint_pub_applies(p, m))),
                    },
                );
            }
            continue;
        }
        let mut root = !(reported && lint_item_candidate(a, iid, false, lint_pub_applies(p, m)));
        if !root && it.kind == NodeKind::NODE_FUNCTION && (p.is_entry(m as ModuleId, iid) || a.ext(iid).function.is_lemma()) {
            root = true;
        }
        ents.push(LintEnt { start: it.span.start, end: it.span.end, node: iid, root: root });
    }
    ents.sort_by(lint_ent_cmp);
}

const fn lint_pub_applies(p: &loader::Package, m: usize) bool {
    return p.lint_pub && !p.modules[m].prelude && !in_std_tree(p, m);
}

fn lint_item_candidate(a: &Ast, iid: NodeId, in_iface_extend: bool, pub_too: bool) bool {
    let it = a.at_const(iid);
    if in_iface_extend {
        return false;
    }
    let keep = attr_bit(AttrKind::ATTR_EXPORT) | attr_bit(AttrKind::ATTR_USED);
    if it.kind == NodeKind::NODE_FUNCTION {
        let f = a.ext(iid).function;
        if vis_exported(f.vis) && !pub_too || f.is_extern() || f.body == NODE_NONE {
            return false;
        }
        return !attr_any(
            a,
            iid,
            keep | attr_bit(AttrKind::ATTR_TEST) | attr_bit(AttrKind::ATTR_TEST_INIT) | attr_bit(
                AttrKind::ATTR_TEST_FREE,
            ) | attr_bit(AttrKind::ATTR_BENCH) | attr_bit(AttrKind::ATTR_SIMD_IMPL) | attr_bit(
                AttrKind::ATTR_PROVE_EXHAUSTIVE,
            ),
        );
    }
    if it.kind == NodeKind::NODE_STRUCT || it.kind == NodeKind::NODE_ENUM {
        if a.ext_agg(iid).is_generative {
            return false;
        }
        return !vis_exported(a.ext_agg(iid).vis) && !attr_any(a, iid, keep | attr_bit(AttrKind::ATTR_EMIT_MACRO));
    }
    if it.kind == NodeKind::NODE_INTERFACE {
        return !vis_exported(a.ext(iid).interface_def.vis) && !attr_any(a, iid, keep);
    }
    if it.kind == NodeKind::NODE_TYPE_ALIAS {
        return !vis_exported(it.as_data.type_alias.vis) && !attr_any(a, iid, keep);
    }
    return false;
}

const fn lint_item_name(a: &Ast, iid: NodeId) NodeId {
    let it = a.at_const(iid);
    if it.kind == NodeKind::NODE_FUNCTION || it.kind == NodeKind::NODE_STRUCT || it.kind == NodeKind::NODE_ENUM || it.kind == NodeKind::NODE_INTERFACE {
        return a.ext_name(iid);
    }
    if it.kind == NodeKind::NODE_TYPE_ALIAS {
        return it.as_data.type_alias.name;
    }
    return NODE_NONE;
}

pub(module) fn bc_removed_names(p: &loader::Package) Vector<u64> {
    let mut all = Vector::<u64>::new();
    for m in 0..p.modules.len() {
        let ns = &p.modules[m].ast.get_ref().bc_names;
        for k in 0..ns.len() {
            all.push(ns[k]);
        }
    }
    all.sort();
    all.dedup();
    return all;
}

const fn counter_guard(a: &Ast, src: str, nsp: tok::Span) bool {
    let nm = src.slice(nsp.start as usize, nsp.end as usize);
    let ats = &a.attrs;
    for k in 0..ats.len() {
        let at = ats.at(k);
        if at.kind == AttrKind::ATTR_COUNTER as u8 && src.slice(at.str_span.start as usize, at.str_span.end as usize) == nm {
            return true;
        }
    }
    return false;
}

fn lint_report_item(p: &loader::Package, errs: &mut diag::Errors, a: &Ast, m: ModuleId, iid: NodeId) {
    let it = a.at_const(iid);
    if it.kind == NodeKind::NODE_STRUCT || it.kind == NodeKind::NODE_ENUM {
        let nmet = a.metas.len();
        for k in 0..nmet {
            if a.metas.at(k).owner == iid {
                return;
            }
        }
    }
    let src = p.source_of(m as usize);
    let what = if it.kind == NodeKind::NODE_FUNCTION {
        "function"
    } else if it.kind == NodeKind::NODE_STRUCT && a.ext_agg(iid).is_union {
        "union"
    } else if it.kind == NodeKind::NODE_STRUCT {
        "struct"
    } else if it.kind == NodeKind::NODE_ENUM {
        "enum"
    } else if it.kind == NodeKind::NODE_INTERFACE {
        "interface"
    } else {
        "type alias"
    };
    let nid = lint_item_name(a, iid);
    let nsp = a.at_const(nid).as_data.name.text;
    if it.kind == NodeKind::NODE_FUNCTION && (p.is_entry(m, iid) || counter_guard(a, src, nsp)) {
        return;
    }
    if it.kind == NodeKind::NODE_FUNCTION && vis_exported(a.ext(iid).function.vis) {
        errs.warn_span(
            dc::UNUSED_PUBLIC_FUNCTION_NOTHING_BINARY_REACHES,
            nsp,
            format(
                "unused public function '{}': nothing in this binary reaches it",
                diag::span_str(src, nsp.start, nsp.end),
            ),
        );
        return;
    }
    errs.warn_span(dc::UNUSED, nsp, format("unused {} '{}'", what, diag::span_str(src, nsp.start, nsp.end)));
}

fn lint_entry(a: &Ast, ents: &Vector<LintEnt>, iid: NodeId) usize {
    let start = a.at_const(iid).span.start;
    let mut lo: usize = 0;
    let mut hi = ents.len();
    while lo < hi {
        let mid = (lo + hi) / 2;
        if ents[mid].start < start {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    while ents[lo].node != iid {
        lo += 1;
    }
    return lo;
}

/// Report unreachable non-exported items; writes warnings into `sink[m]` (unfinalized, for LSP)
/// when `sink != null`, else logs directly per module.
pub(package) fn lint_unused_items(p: &mut loader::Package, only_mod: i32, sink: *mut Vector<diag::Errors>) {
    let nm = p.modules.len();
    let mut inc_prelude = false;
    if p.lint_set.len() != 0 {
        for m in 0..nm {
            if p.lint_set[m] && p.modules[m].prelude {
                inc_prelude = true;
            }
        }
    } else {
        inc_prelude = only_mod >= 0 && p.modules[only_mod as usize].prelude;
    }
    let removed = bc_removed_names(p);
    let mut ann_qmods = Vector::<ModuleId>::new();
    let mut ann_qtys = Vector::<TypeId>::new();
    for qm in 0..nm {
        if !p.modules[qm].has_ast {
            continue;
        }
        let qa = p.module_ast_const(qm as ModuleId);
        for qi in 0..qa.annotated_queries.len() {
            let q = *qa.annotated_queries.at(qi);
            if q.attr_ty != TYPE_NONE && qa.type_concrete(q.attr_ty) {
                ann_qmods.push(qm as ModuleId);
                ann_qtys.push(q.attr_ty);
            }
        }
    }
    let mut ents = Vector::<Vector<LintEnt>>::new();
    for m in 0..nm {
        let mut e = Vector::<LintEnt>::new();
        if p.modules[m].has_ast && (!p.modules[m].prelude || inc_prelude) {
            lint_build_entries(p, m, only_mod, &mut e);
            if removed.len() != 0 {
                let a = p.module_ast_const(m as ModuleId);
                let src = p.source_of(m);
                for k in 0..e.len() {
                    let nid = lint_item_name(a, e[k].node);
                    if !e[k].root && nid != NODE_NONE {
                        let nsp = a.at_const(nid).as_data.name.text;
                        if removed.binary_search(&fnv(src.slice(nsp.start as usize, nsp.end as usize))).is_ok() {
                            e.index_mut(k).root = true;
                        }
                    }
                }
            }
            if ann_qtys.len() != 0 {
                let a = p.module_ast_const(m as ModuleId);
                if a.custom_attrs.len() != 0 {
                    for k in 0..e.len() {
                        if e[k].root {
                            continue;
                        }
                        for qi in 0..ann_qtys.len() {
                            if rnd::decl_has_custom_attr(p, m as ModuleId, e[k].node, ann_qmods[qi], ann_qtys[qi]) {
                                e.index_mut(k).root = true;
                                break;
                            }
                        }
                    }
                }
            }
        }
        ents.push(e);
    }
    let mut ebase = Vector::<u32>::with_capacity(nm);
    let mut ne: u32 = 0;
    for m in 0..nm {
        ebase.push(ne);
        ne += ents[m].len() as u32;
    }
    assert(ne < LINT_IFACE, "entry ids leave the interface bit free");
    let mut used = Vector::<bool>::new();
    used.resize_default(ne as usize);
    let mut queue = Vector::<u32>::with_capacity(ne as usize);
    for m in 0..nm {
        for k in 0..ents[m].len() {
            if ents[m][k].root {
                used.set(ebase[m] as usize + k, true);
                queue.push(ebase[m] + k as u32);
            }
        }
    }
    assert(p.sched.final_edges, "the post-typecheck item edges precede the unused-item lint");
    let ni = p.idx().items.len();
    let mut iown = Vector::<u32>::with_capacity(ni);
    for it in 0..ni {
        let tm = p.idx().items.at(it);
        let dm = tm.module as usize;
        let mut o = LINT_NONE;
        if dm < nm && ents[dm].len() != 0 {
            let nd = p.module_ast_const(tm.module).at_const(tm.node);
            let di = lint_owner(ents.at(dm), nd.span.start);
            if di >= 0 {
                o = ebase[dm] + di as u32 | pick(nd.kind == NodeKind::NODE_INTERFACE, LINT_IFACE, 0u32);
            }
        }
        iown.push(o);
    }
    let mut edges = Vector::<u64>::new();
    for m in 0..nm {
        if ents[m].len() == 0 {
            continue;
        }
        let a = p.module_ast_const(m as ModuleId);
        let i0 = p.idx().mod_items[m] as usize;
        let i1 = p.idx().mod_items[m + 1] as usize;
        for it in i0..i1 {
            if iown[it] == LINT_NONE {
                continue;
            }
            let ss = iown[it] & ~LINT_IFACE;
            let header = a.at_const(ents[m][(ss - ebase[m]) as usize].node).kind == NodeKind::NODE_EXTEND;
            for e in p.sched.fin_off[it] as usize..p.sched.fin_off[it + 1] as usize {
                let d = iown[p.sched.fin_edges[e] as usize];
                if d == LINT_NONE || header && (d & LINT_IFACE) == 0 {
                    continue;
                }
                let ds = d & ~LINT_IFACE;
                if ss != ds {
                    edges.push(ss as u64 << 32 | ds as u64);
                }
            }
        }
        let mrefs = a.method_refs_live();
        for i in 0..mrefs.len() {
            let r = *mrefs.at(i);
            let dm = r.callee.module as usize;
            if r.callee.node == NODE_NONE || dm >= nm || ents[dm].len() == 0 {
                continue;
            }
            let ta = p.module_ast_const(r.callee.module);
            let di = lint_owner(ents.at(dm), ta.at_const(r.callee.node).span.start);
            if di < 0 {
                continue;
            }
            let ds = ebase[dm] + di as u32;
            if r.owner == NODE_NONE {
                if !used[ds as usize] {
                    used.set(ds as usize, true);
                    queue.push(ds);
                }
                continue;
            }
            let si2 = lint_owner(ents.at(m), a.at_const(r.owner).span.start);
            if si2 < 0 {
                continue;
            }
            let ss = ebase[m] + si2 as u32;
            if ss != ds {
                edges.push(ss as u64 << 32 | ds as u64);
            }
        }
    }
    let mut off = Vector::<u32>::new();
    off.resize_default(ne as usize + 1);
    for i in 0..edges.len() {
        let s = (edges[i] >> 32) as usize;
        off.set(s, off[s] + 1);
    }
    for s in 1..ne as usize + 1 {
        off.set(s, off[s] + off[s - 1]);
    }
    let mut adj = Vector::<u32>::new();
    adj.resize_default(edges.len());
    for i in 0..edges.len() {
        let s = (edges[i] >> 32) as usize;
        off.set(s, off[s] - 1);
        adj.set(off[s] as usize, edges[i] as u32);
    }
    let mut qi: usize = 0;
    while qi < queue.len() {
        let s = queue[qi] as usize;
        qi = qi + 1;
        for e in off[s] as usize..off[s + 1] as usize {
            let d = adj[e] as usize;
            if !used[d] {
                used.set(d, true);
                queue.push(d as u32);
            }
        }
    }
    for m in 0..p.modules.len() {
        if !p.modules[m].has_ast || !lint_reported(p, m, only_mod) {
            continue;
        }
        let a = p.module_ast_const(m as ModuleId);
        let es = ents.at(m);
        let eb = ebase[m] as usize;
        let pa = lint_pub_applies(p, m);
        let mut errs = diag::Errors::new();
        let items = a.at_const(a.root).as_data.program.items;
        for i in 0..items.len {
            let iid = a.list(items)[i as usize];
            if p.is_gen_tmpl_ext(m as ModuleId, iid) || p.is_gen_synth(m as ModuleId, iid) {
                continue;
            }
            let it = a.at_const(iid);
            if it.kind == NodeKind::NODE_EXTEND {
                let in_iface = a.ext(iid).extend_def.interface_type != NODE_NONE;
                let ms = a.ext(iid).extend_def.items;
                for j in 0..ms.len {
                    let mid = a.list(ms)[j as usize];
                    if lint_item_candidate(a, mid, in_iface, pa) && !used[eb + lint_entry(a, es, mid)] {
                        lint_report_item(p, &mut errs, a, m as ModuleId, mid);
                    }
                }
            } else if lint_item_candidate(a, iid, false, pa) && !used[eb + lint_entry(a, es, iid)] {
                lint_report_item(p, &mut errs, a, m as ModuleId, iid);
            }
        }
        if sink != null {
            unsafe (*sink).index_mut(m).append(&mut errs);
        } else {
            lint_flush(p, m, &mut errs, null);
        }
    }
}

fn ap_check_fn(errs: &mut diag::Errors, a: &Ast, m: usize, fnode: NodeId, cev: &mut iri::Interp) {
    if a.at_const(fnode).kind != NodeKind::NODE_FUNCTION || is_test_item(a, fnode) {
        return;
    }
    let sp = cev.lint_body(m as ModuleId, fnode);
    if sp.end > sp.start {
        if iri::it_trap_is_ub(cev.trap_kind_get()) {
            errs.emit_span(
                dc::STATEMENT_UNDEFINED_BEHAVIOR_WHEN_EXECUTED,
                sp,
                format("this statement is undefined behavior when executed: {}", cev.trap_detail()),
            );
        } else {
            errs.emit_span(
                dc::STATEMENT_ALWAYS_PANICS_RUNTIME,
                sp,
                format("this statement always panics at runtime: {}", cev.trap_detail()),
            );
        }
    }
}

/// Check module `m` for statements provably panicking at runtime through `const fn` frames.
pub(package) fn check_always_panics_module(p: &mut loader::Package, m: usize, errs: &mut diag::Errors) {
    if p.cir == null {
        return;
    }
    ap_check_module_on(p, m, errs, unsafe &mut *(p.cir as *mut iri::Interp));
}

fn ap_check_module_on(p: &mut loader::Package, m: usize, errs: &mut diag::Errors, cev: &mut iri::Interp) {
    if !p.modules[m].has_ast {
        return;
    }
    let a = p.module_ast_const(m as ModuleId);
    let items = a.at_const(a.root).as_data.program.items;
    for i in 0..items.len {
        let iid = a.list(items)[i as usize];
        if p.is_gen_tmpl_ext(m as ModuleId, iid) {
            continue;
        }
        if a.at_const(iid).kind == NodeKind::NODE_EXTEND {
            let ms = a.ext(iid).extend_def.items;
            for j in 0..ms.len {
                ap_check_fn(errs, a, m, a.list(ms)[j as usize], cev);
            }
        } else {
            ap_check_fn(errs, a, m, iid, cev);
        }
    }
}

fn cs_check_fn(p: &loader::Package, errs: &mut diag::Errors, a: &Ast, m: usize, fnode: NodeId, in_iface: bool) {
    if a.at_const(fnode).kind != NodeKind::NODE_FUNCTION || in_iface || is_test_item(a, fnode) || attr_any(
        a,
        fnode,
        attr_bit(AttrKind::ATTR_NO_CONST),
    ) {
        return;
    }
    let f = a.ext(fnode).function;
    if f.is_const() || f.is_extern() || f.is_ghost() || f.body == NODE_NONE || a.build_gated(fnode) || a.bc_cut_at(
        fnode,
        a.at_const(fnode).span,
    ) {
        return;
    }
    let src = p.modules[m].source.as_str();
    let nsp = a.at_const(f.name).as_data.name.text;
    if p.is_entry(m as ModuleId, fnode) {
        return;
    }
    let cev = p.cir as *mut iri::Interp;
    if unsafe (*cev).fn_const_suggest(m as ModuleId, fnode) {
        errs.warn_span(
            dc::FUNCTION_CAN_DECLARED_CONST_FN,
            nsp,
            format("function '{}' can be declared 'const fn'", diag::span_str(src, nsp.start, nsp.end)),
        );
        let mut i = nsp.start as usize;
        while i > 0 && (src[i - 1] == b' ' || src[i - 1] == b'\t' || src[i - 1] == b'\n' || src[i - 1] == b'\r') {
            i = i - 1;
        }
        if i >= 2 && src[i - 2] == b'f' && src[i - 1] == b'n' {
            errs.fix((i - 2) as u32, (i - 2) as u32, 2);
        }
    }
}

fn lint_const_suggest(p: &mut loader::Package, only_mod: i32, fixes: *mut Vector<diag::LintFix>) {
    if p.cir == null {
        return;
    }
    for m in 0..p.modules.len() {
        if !p.modules[m].has_ast || !lint_reported(p, m, only_mod) {
            continue;
        }
        let a = p.module_ast_const(m as ModuleId);
        let mut errs = diag::Errors::new();
        let items = a.at_const(a.root).as_data.program.items;
        for i in 0..items.len {
            let iid = a.list(items)[i as usize];
            if p.is_gen_tmpl_ext(m as ModuleId, iid) || p.is_gen_synth(m as ModuleId, iid) {
                continue;
            }
            if a.at_const(iid).kind == NodeKind::NODE_EXTEND {
                let in_iface = a.ext(iid).extend_def.interface_type != NODE_NONE;
                let ms = a.ext(iid).extend_def.items;
                for j in 0..ms.len {
                    cs_check_fn(p, &mut errs, a, m, a.list(ms)[j as usize], in_iface);
                }
            } else {
                cs_check_fn(p, &mut errs, a, m, iid, false);
            }
        }
        lint_flush(p, m, &mut errs, fixes);
    }
}

const fn module_platform_gated(a: &Ast) bool {
    for i in 0..a.attrs.len() {
        let k = a.attrs.at(i).kind;
        if k == AttrKind::ATTR_PLATFORM as u8 || k == AttrKind::ATTR_ARCH as u8 || k == AttrKind::ATTR_WHEN as u8 {
            return true;
        }
    }
    return false;
}

fn import_side_effects(p: &loader::Package, mid: ModuleId) bool {
    if mid as usize >= p.modules.len() || !p.modules[mid as usize].has_ast {
        return true;
    }
    let a = p.module_ast_const(mid);
    for i in 0..a.attrs.len() {
        let k = a.attrs.at(i).kind;
        if k == AttrKind::ATTR_C_LINK as u8 {
            return true;
        }
    }
    let items = a.at_const(a.root).as_data.program.items;
    for i in 0..items.len {
        let iid = a.list(items)[i as usize];
        if p.is_gen_tmpl_ext(mid, iid) {
            continue;
        }
        if a.at_const(iid).kind == NodeKind::NODE_EXTEND {
            let d = a.resolution_def(a.ext(iid).extend_def.target_type);
            let tt = a.type_of(a.ext(iid).extend_def.target_type);
            if d.node == NODE_NONE || d.module != mid || ext_blanket(a, tt, a, mid, iid) >= 0 {
                return true;
            }
        }
    }
    return false;
}

fn import_removed_use(p: &loader::Package, a: &Ast, src: str, iid: NodeId, mid: ModuleId) bool {
    if a.bc_names.len() == 0 {
        return false;
    }
    let im = a.at_const(iid).as_import();
    if im.glob {
        return true;
    }
    if im.alias != NODE_NONE {
        let asp = a.at_const(im.alias).as_data.name.text;
        if a.bc_removed_name(src.slice(asp.start as usize, asp.end as usize)) {
            return true;
        }
    }
    let path = p.modules[mid as usize].path.as_str();
    let mut st = path.len();
    while st > 0 && path[st - 1] != b':' {
        st -= 1;
    }
    return a.bc_removed_name(path.slice(st, path.len()));
}

fn lint_unused_imports(p: &mut loader::Package, only_mod: i32, fixes: *mut Vector<diag::LintFix>) {
    let nm = p.modules.len();
    p.ensure_index();
    let mut imported = Vector::<bool>::new();
    imported.resize_default(nm);
    for k in 0..p.idx().imports.len() {
        imported.set(p.idx().imports[k] as usize, true);
    }
    for m in 0..nm {
        if !p.modules[m].has_ast || p.modules[m].prelude || !lint_reported(p, m, only_mod) {
            continue;
        }
        let mut errs = diag::Errors::new();
        lint_unused_imports_mod(p, m, &imported, &mut errs);
        lint_flush(p, m, &mut errs, fixes);
    }
}

fn lint_unused_imports_mod(p: &loader::Package, m: usize, imported: &Vector<bool>, errs: &mut diag::Errors) {
    let mut unused = Vector::<NodeId>::new();
    unused_imports_with(p, m, imported, &mut unused);
    let a = p.module_ast_const(m as ModuleId);
    let src = p.modules[m].source.as_str();
    for k in 0..unused.len() {
        let iid = unused[k];
        let path = loader::join_parts(a, src, a.at_const(iid).as_data.import_decl.path, "::");
        let sp = a.at_const(iid).span;
        errs.warn_span(dc::UNUSED_IMPORT, sp, format("unused import '{}'", path.as_str()));
        let mut fe = sp.end;
        if fe as usize < src.len() && src[fe as usize] == b'\n' {
            fe = fe + 1;
        }
        errs.fix(sp.start, fe, 0);
    }
}

/// Append unused import `NodeId`s of module `m` into `out`; skips platform-gated modules and
/// re-exporting glob imports.
pub(package) fn unused_imports(p: &mut loader::Package, m: usize, out: &mut Vector<NodeId>) {
    let nm = p.modules.len();
    p.ensure_index();
    let mut imported = Vector::<bool>::new();
    imported.resize_default(nm);
    for k in 0..p.idx().imports.len() {
        imported.set(p.idx().imports[k] as usize, true);
    }
    unused_imports_with(p, m, &imported, out);
}

fn unused_imports_with(p: &loader::Package, m: usize, imported: &Vector<bool>, out: &mut Vector<NodeId>) {
    let nm = p.modules.len();
    let a = p.module_ast_const(m as ModuleId);
    if module_platform_gated(a) {
        return;
    }
    let mut usedm = Vector::<bool>::new();
    usedm.resize_default(nm);
    for i in 0..a.nnodes() {
        let d = a.resolution_def(a.nth_id(i));
        if d.node != NODE_NONE && d.module as usize < nm && d.module as usize != m {
            usedm.set(d.module as usize, true);
        }
    }
    let src = p.modules[m].source.as_str();
    let items = a.at_const(a.root).as_data.program.items;
    for i in 0..items.len {
        let iid = a.list(items)[i as usize];
        if a.at_const(iid).kind != NodeKind::NODE_IMPORT {
            continue;
        }
        if a.at_const(iid).as_import().glob && imported[m] {
            continue;
        }
        let path = loader::join_parts(a, src, a.at_const(iid).as_data.import_decl.path, "::");
        let mid = p.find_in(m as ModuleId, &path);
        if mid < 0 || mid as usize == m {
            continue;
        }
        let mut used = usedm[mid as usize] || import_side_effects(p, mid as ModuleId) || import_removed_use(
            p,
            a,
            src,
            iid,
            mid as ModuleId,
        );
        if !used {
            let clo = p.import_closure(mid as ModuleId);
            for c in 0..clo.len() {
                let cm = clo[c];
                if cm as usize != m && (usedm[cm as usize] || import_side_effects(p, cm) || import_removed_use(
                    p,
                    a,
                    src,
                    iid,
                    cm,
                )) {
                    used = true;
                    break;
                }
            }
        }
        if !used {
            out.push(iid);
        }
    }
}

fn dp_check_stmt(p: &loader::Package, errs: &mut diag::Errors, a: &Ast, m: usize, sid: NodeId) {
    if a.at_const(sid).kind != NodeKind::NODE_EXPRESSION_STATEMENT {
        return;
    }
    let mut v = a.at_const(sid).as_data.single.value;
    while a.at_const(v).kind == NodeKind::NODE_UNARY && (a.at_const(v).as_unary().op == TokenType::Move || a.at_const(v).as_unary().op == TokenType::Unsafe) {
        v = a.at_const(v).as_unary().operand;
    }
    if a.at_const(v).kind != NodeKind::NODE_CALL {
        return;
    }
    let mut callee = a.at_const(v).as_data.call.callee;
    if a.at_const(callee).kind == NodeKind::NODE_GENERIC_SPECIALIZATION {
        callee = a.at_const(callee).as_data.specialization.expression;
    }
    let ck = a.at_const(callee).kind;
    if ck != NodeKind::NODE_IDENTIFIER && !(ck == NodeKind::NODE_MEMBER && a.at_const(callee).as_member().path) {
        return;
    }
    let mut fd = a.resolution_def(callee);
    if fd.node == NODE_NONE && ck == NodeKind::NODE_MEMBER {
        fd = a.resolution_def(a.at_const(callee).as_data.member.member);
    }
    if fd.node == NODE_NONE && ck == NodeKind::NODE_IDENTIFIER {
        fd = DefId { module: m as ModuleId, node: a.resolution(callee) };
    }
    if fd.node == NODE_NONE || fd.module as usize >= p.modules.len() || !p.modules[fd.module as usize].has_ast {
        return;
    }
    let fa = p.module_ast_const(fd.module);
    if fa.at_const(fd.node).kind != NodeKind::NODE_FUNCTION {
        return;
    }
    let f = fa.ext(fd.node).function;
    if f.is_extern() || f.body == NODE_NONE || f.returns.len == 0 || f.generics.len != 0 {
        return;
    }
    for i in 0..f.params.len {
        let pid = fa.list(f.params)[i as usize];
        if fa.at_const(pid).kind != NodeKind::NODE_PARAMETER {
            return;
        }
        let tk = fa.at_const(fa.at_const(pid).as_data.parameter.ty).kind;
        if tk == NodeKind::NODE_POINTER_TYPE || tk == NodeKind::NODE_REFERENCE_TYPE || tk == NodeKind::NODE_SLICE_TYPE || tk == NodeKind::NODE_DYN_TYPE || tk == NodeKind::NODE_FUNCTION_TYPE {
            return;
        }
    }
    let cev = p.cir as *mut iri::Interp;
    if !unsafe (*cev).fn_const_suggest(fd.module, fd.node) {
        return;
    }
    let csp = a.at_const(callee).span;
    let src = p.modules[m].source.as_str();
    let ssp = a.at_const(sid).span;
    errs.warn_span(
        dc::UNUSED_RESULT_PURE_FUNCTION_CALL_HAS,
        ssp,
        format("unused result of pure function '{}': the call has no effect", diag::span_str(src, csp.start, csp.end)),
    );
}

fn lint_concurrency(p: &mut loader::Package, only_mod: i32) {
    for m in 0..p.modules.len() {
        if !p.modules[m].has_ast || p.modules[m].prelude || !lint_reported(p, m, only_mod) {
            continue;
        }
        let mut errs = diag::Errors::new();
        lconc::check_module(p, m, &mut errs);
        lint_flush(p, m, &mut errs, null);
    }
}

fn lint_unsafe_patterns(p: &mut loader::Package, only_mod: i32) {
    for m in 0..p.modules.len() {
        if !p.modules[m].has_ast || p.modules[m].prelude || !lint_reported(p, m, only_mod) {
            continue;
        }
        let mut errs = diag::Errors::new();
        lunsafe::check_module(p, m, &mut errs);
        lint_flush(p, m, &mut errs, null);
    }
}

fn lint_style_pass(p: &mut loader::Package, only_mod: i32) {
    for m in 0..p.modules.len() {
        if !p.modules[m].has_ast || p.lint_set.len() == 0 && only_mod < 0 && p.modules[m].prelude || !lint_reported(
            p,
            m,
            only_mod,
        ) {
            continue;
        }
        let mut errs = diag::Errors::new();
        lstyle::check_module(p, m, &mut errs);
        lint_flush(p, m, &mut errs, null);
    }
}

fn lint_docs_pass(p: &mut loader::Package, only_mod: i32) {
    for m in 0..p.modules.len() {
        if !p.modules[m].has_ast || p.lint_set.len() == 0 && p.modules[m].prelude || !lint_reported(p, m, only_mod) {
            continue;
        }
        let mut errs = diag::Errors::new();
        ldoc::check_module(p, m, &mut errs, true);
        lint_flush(p, m, &mut errs, null);
    }
}

fn lint_discarded_results(p: &mut loader::Package, only_mod: i32) {
    if p.cir == null {
        return;
    }
    for m in 0..p.modules.len() {
        if !p.modules[m].has_ast || p.modules[m].prelude || !lint_reported(p, m, only_mod) {
            continue;
        }
        let a = p.module_ast_const(m as ModuleId);
        let mut errs = diag::Errors::new();
        let n = a.nnodes();
        for k in 1..n {
            let i = a.nth_id(k);
            if a.at_const(i).kind == NodeKind::NODE_BLOCK {
                let stmts = a.at_const(i).as_data.block.statements;
                if stmts.len > 1 {
                    for j in 0..stmts.len - 1 {
                        dp_check_stmt(p, &mut errs, a, m, a.list(stmts)[j as usize]);
                    }
                }
            }
        }
        lint_flush(p, m, &mut errs, null);
    }
}

pub(module) fn lint_unused_members_mod(
    p: &loader::Package,
    m: usize,
    starts: &Vector<usize>,
    used: &Vector<atm::Atomic<u64>>,
    read: &Vector<atm::Atomic<u64>>,
    removed: &Vector<u64>,
    errs: &mut diag::Errors,
) {
    let a = p.module_ast_const(m as ModuleId);
    if module_platform_gated(a) {
        return;
    }
    let src = p.modules[m].source.as_str();
    let items = a.at_const(a.root).as_data.program.items;
    for i in 0..items.len {
        let iid = a.list(items)[i as usize];
        let it = a.at_const(iid);
        if it.kind != NodeKind::NODE_STRUCT && it.kind != NodeKind::NODE_ENUM {
            continue;
        }
        if vis_exported(a.ext(iid).aggregate.vis) || a.ext_agg(iid).is_union {
            continue;
        }
        let keep = attr_bit(AttrKind::ATTR_EXPORT) | attr_bit(AttrKind::ATTR_USED) | attr_bit(AttrKind::ATTR_EMIT_MACRO);
        if attr_any(a, iid, keep | attr_bit(AttrKind::ATTR_PACKED) | attr_bit(AttrKind::ATTR_ALIGN)) {
            continue;
        }
        if it.kind == NodeKind::NODE_ENUM && !a.enum_has_payload(iid) {
            continue;
        }
        let ms = a.ext(iid).aggregate.members;
        for j in 0..ms.len {
            let mid2 = a.list(ms)[j as usize];
            let mn = a.at_const(mid2);
            let mut nsp = tok::Span::empty();
            if it.kind == NodeKind::NODE_STRUCT {
                if mn.kind != NodeKind::NODE_FIELD || vis_exported(mn.as_data.field.vis) {
                    continue;
                }
                nsp = a.at_const(mn.as_data.field.name).as_data.name.text;
            } else {
                if mn.kind != NodeKind::NODE_VARIANT {
                    continue;
                }
                nsp = a.at_const(mn.as_data.variant.name).as_data.name.text;
            }
            let slot = starts[m] + mid2 as usize;
            let bit = 1u64 << (slot & 63) as u64;
            let hit = if it.kind == NodeKind::NODE_STRUCT {
                (read.at(slot >> 6).load(atm::MemoryOrder::Relaxed) & bit) != 0
            } else {
                (used.at(slot >> 6).load(atm::MemoryOrder::Relaxed) & bit) != 0
            };
            if nsp.end <= nsp.start || src[nsp.start as usize] == b'_' || hit || removed.binary_search(
                &fnv(src.slice(nsp.start as usize, nsp.end as usize)),
            ).is_ok() {
                continue;
            }
            if it.kind == NodeKind::NODE_STRUCT {
                errs.warn_span(
                    dc::FIELD_NEVER_READ,
                    nsp,
                    format("field '{}' is never read", diag::span_str(src, nsp.start, nsp.end)),
                );
            } else {
                errs.warn_span(
                    dc::UNUSED_VARIANT,
                    nsp,
                    format("unused variant '{}'", diag::span_str(src, nsp.start, nsp.end)),
                );
            }
        }
    }
}

pub(module) fn lint_unused_members_scan_mod(
    p: &loader::Package,
    m: usize,
    starts: &Vector<usize>,
    used: &Vector<atm::Atomic<u64>>,
    read: &Vector<atm::Atomic<u64>>,
) {
    let nm = p.modules.len();
    let a = p.module_ast_const(m as ModuleId);
    let an = a.nnodes();
    let mut init_src = Vector::<bool>::new();
    init_src.resize_default(an);
    for k in 1..an {
        let kid = a.nth_id(k);
        if a.at_const(kid).kind == NodeKind::NODE_FIELD_INITIALIZER {
            let fnn = a.at_const(kid).as_data.field_initializer.name;
            if a.valid(fnn) {
                init_src.set(a.dense(fnn), true);
            }
        }
    }
    for k in 0..an {
        let d = a.resolution_def(a.nth_id(k));
        if d.node != NODE_NONE && d.module as usize < nm && p.modules[d.module as usize].has_ast && p.modules[d.module as usize].ast.get_ref().valid(
            d.node,
        ) {
            let slot = starts[d.module as usize] + p.modules[d.module as usize].ast.get_ref().dense(d.node);
            let w = slot >> 6;
            let bit = 1u64 << (slot & 63) as u64;
            if (used.at(w).load(atm::MemoryOrder::Relaxed) & bit) == 0 {
                let _ = used.at(w).fetch_or(bit, atm::MemoryOrder::Relaxed);
            }
            if !init_src[k] && (read.at(w).load(atm::MemoryOrder::Relaxed) & bit) == 0 {
                let _ = read.at(w).fetch_or(bit, atm::MemoryOrder::Relaxed);
            }
        }
    }
}

// Parallel worker context for unused-item/read-bit propagation across project modules (`rmods`).
struct LumCtx {
    p: *const loader::Package,
    rmods: *const Vector<usize>,
    starts: *const Vector<usize>,
    used: *const Vector<atm::Atomic<u64>>,
    read: *const Vector<atm::Atomic<u64>>,
    removed: *const Vector<u64>,
    outs: *mut Option<Box<diag::Errors>>,
    next: *const atm::Atomic<usize>,
    nrm: usize,
}

// Parallel worker context for concurrent concurrency-safety, unsafe, and style lint passes.
struct LcuCtx {
    p: *const loader::Package,
    rmods: *const Vector<usize>,
    conc: *mut Option<Box<diag::Errors>>,
    unsf: *mut Option<Box<diag::Errors>>,
    styl: *mut Option<Box<diag::Errors>>,
    next: *const atm::Atomic<usize>,
    nrm: usize,
}

// Parallel worker context for unused-import and feature-gate lint checks across project modules.
struct LifCtx {
    p: *const loader::Package,
    rmods: *const Vector<usize>,
    imported: *const Vector<bool>,
    imp_outs: *mut Option<Box<diag::Errors>>,
    feat_outs: *mut Option<Box<diag::Errors>>,
    next: *const atm::Atomic<usize>,
    nrm: usize,
}

fn lint_unused_members(p: &mut loader::Package, only_mod: i32) {
    let nm = p.modules.len();
    let removed = bc_removed_names(p);
    let mut starts = Vector::<usize>::new();
    let mut total: usize = 0;
    for m in 0..nm {
        starts.push(total);
        if p.modules[m].has_ast {
            total = total + p.modules[m].ast.get_ref().nnodes();
        }
    }
    let nw_bits = (total + 63) / 64;
    let mut used = Vector::<atm::Atomic<u64>>::with_capacity(nw_bits);
    let mut read = Vector::<atm::Atomic<u64>>::with_capacity(nw_bits);
    for _ in 0..nw_bits {
        used.push(atm::Atomic::<u64>::new(0));
        read.push(atm::Atomic::<u64>::new(0));
    }
    if p.jobs != 1 && nm > 1 {
        let nw = (p.jobs as usize).min(nm);
        let next = atm::Atomic::<usize>::new(0);
        let p_addr = (p as *const loader::Package) as usize;
        let st_addr = ((&starts) as *const Vector<usize>) as usize;
        let u_addr = ((&used) as *const Vector<atm::Atomic<u64>>) as usize;
        let r_addr = ((&read) as *const Vector<atm::Atomic<u64>>) as usize;
        let nx_addr = ((&next) as *const atm::Atomic<usize>) as usize;
        let wg = psync::WaitGroup::new();
        wg.add(nw as i32);
        for _ in 0..nw {
            let wgc = wg.clone();
            launch || {
                let pk = unsafe &*(p_addr as *const loader::Package);
                let sts = unsafe &*(st_addr as *const Vector<usize>);
                let us = unsafe &*(u_addr as *const Vector<atm::Atomic<u64>>);
                let rs = unsafe &*(r_addr as *const Vector<atm::Atomic<u64>>);
                let nx = unsafe &*(nx_addr as *const atm::Atomic<usize>);
                loop {
                    let m = nx.fetch_add(1, atm::MemoryOrder::Relaxed);
                    if m >= nm {
                        break;
                    }
                    if pk.modules[m].has_ast {
                        lint_unused_members_scan_mod(pk, m, sts, us, rs);
                    }
                }
                wgc.done();
            };
        }
        wg.wait_masked();
    } else {
        for m in 0..nm {
            if p.modules[m].has_ast {
                lint_unused_members_scan_mod(p, m, &starts, &used, &read);
            }
        }
    }
    let mut rmods = Vector::<usize>::new();
    for m in 0..nm {
        if p.modules[m].has_ast && !p.modules[m].prelude && lint_reported(p, m, only_mod) {
            rmods.push(m);
        }
    }
    let nrm = rmods.len();
    if p.jobs != 1 && nrm > 1 {
        let mut outs = Vector::<Option<Box<diag::Errors>>>::with_capacity(nrm);
        for _ in 0..nrm {
            outs.push(Option::<Box<diag::Errors>>::None);
        }
        let nw = (p.jobs as usize).min(nrm);
        let next = atm::Atomic::<usize>::new(0);
        let ctx = LumCtx {
            p: p,
            rmods: &rmods,
            starts: &starts,
            used: &used,
            read: &read,
            removed: &removed,
            outs: outs.as_mut_ptr(),
            next: &next,
            nrm: nrm,
        };
        let ctx_addr = ((&ctx) as *const LumCtx) as usize;
        let wg = psync::WaitGroup::new();
        wg.add(nw as i32);
        for _ in 0..nw {
            let wgc = wg.clone();
            launch || {
                let c = unsafe &*(ctx_addr as *const LumCtx);
                let pk = unsafe &*c.p;
                let rms = unsafe &*c.rmods;
                let sts = unsafe &*c.starts;
                let us = unsafe &*c.used;
                let rs = unsafe &*c.read;
                let rem = unsafe &*c.removed;
                let nx = unsafe &*c.next;
                loop {
                    let i = nx.fetch_add(1, atm::MemoryOrder::Relaxed);
                    if i >= c.nrm {
                        break;
                    }
                    let mut errs = diag::Errors::new();
                    lint_unused_members_mod(pk, rms[i], sts, us, rs, rem, &mut errs);
                    if errs.has_warnings() || errs.has_errors() {
                        *unsafe &mut *(c.outs + i) = Some(Box::new(errs));
                    }
                }
                wgc.done();
            };
        }
        wg.wait_masked();
        for i in 0..nrm {
            if let Some(mut e) = replace(outs.index_mut(i), Option::<Box<diag::Errors>>::None) {
                lint_flush(p, rmods[i], e.deref_mut(), null);
            }
        }
        return;
    }
    for i in 0..nrm {
        let m = rmods[i];
        let mut errs = diag::Errors::new();
        lint_unused_members_mod(p, m, &starts, &used, &read, &removed, &mut errs);
        lint_flush(p, m, &mut errs, null);
    }
}

fn lint_conc_and_unsafe_par(p: &mut loader::Package, only_mod: i32) {
    let mut rmods = Vector::<usize>::new();
    for m in 0..p.modules.len() {
        if p.modules[m].has_ast && (p.lint_set.len() != 0 || only_mod >= 0 || !p.modules[m].prelude) && lint_reported(
            p,
            m,
            only_mod,
        ) {
            rmods.push(m);
        }
    }
    let nrm = rmods.len();
    if p.jobs == 1 || nrm <= 1 {
        lint_concurrency(p, only_mod);
        lint_unsafe_patterns(p, only_mod);
        lint_style_pass(p, only_mod);
        return;
    }
    let mut conc_outs = Vector::<Option<Box<diag::Errors>>>::with_capacity(nrm);
    let mut unsf_outs = Vector::<Option<Box<diag::Errors>>>::with_capacity(nrm);
    let mut styl_outs = Vector::<Option<Box<diag::Errors>>>::with_capacity(nrm);
    for _ in 0..nrm {
        conc_outs.push(Option::<Box<diag::Errors>>::None);
        unsf_outs.push(Option::<Box<diag::Errors>>::None);
        styl_outs.push(Option::<Box<diag::Errors>>::None);
    }
    let nw = (p.jobs as usize).min(nrm);
    let next = atm::Atomic::<usize>::new(0);
    let ctx = LcuCtx {
        p: p,
        rmods: &rmods,
        conc: conc_outs.as_mut_ptr(),
        unsf: unsf_outs.as_mut_ptr(),
        styl: styl_outs.as_mut_ptr(),
        next: &next,
        nrm: nrm,
    };
    let ctx_addr = ((&ctx) as *const LcuCtx) as usize;
    let wg = psync::WaitGroup::new();
    wg.add(nw as i32);
    for _ in 0..nw {
        let wgc = wg.clone();
        launch || {
            let c = unsafe &*(ctx_addr as *const LcuCtx);
            let pk = unsafe &*c.p;
            let rms = unsafe &*c.rmods;
            let nx = unsafe &*c.next;
            loop {
                let i = nx.fetch_add(1, atm::MemoryOrder::Relaxed);
                if i >= c.nrm {
                    break;
                }
                let m = rms[i];
                if !pk.modules[m].prelude {
                    let mut ec = diag::Errors::new();
                    lconc::check_module(pk, m, &mut ec);
                    if ec.has_warnings() || ec.has_errors() {
                        *unsafe &mut *(c.conc + i) = Some(Box::new(ec));
                    }
                    let mut eu = diag::Errors::new();
                    lunsafe::check_module(pk, m, &mut eu);
                    if eu.has_warnings() || eu.has_errors() {
                        *unsafe &mut *(c.unsf + i) = Some(Box::new(eu));
                    }
                }
                let mut es = diag::Errors::new();
                lstyle::check_module(pk, m, &mut es);
                if es.has_warnings() || es.has_errors() {
                    *unsafe &mut *(c.styl + i) = Some(Box::new(es));
                }
            }
            wgc.done();
        };
    }
    wg.wait_masked();
    for i in 0..nrm {
        if let Some(mut e) = replace(conc_outs.index_mut(i), Option::<Box<diag::Errors>>::None) {
            lint_flush(p, rmods[i], e.deref_mut(), null);
        }
    }
    for i in 0..nrm {
        if let Some(mut e) = replace(unsf_outs.index_mut(i), Option::<Box<diag::Errors>>::None) {
            lint_flush(p, rmods[i], e.deref_mut(), null);
        }
    }
    for i in 0..nrm {
        if let Some(mut e) = replace(styl_outs.index_mut(i), Option::<Box<diag::Errors>>::None) {
            lint_flush(p, rmods[i], e.deref_mut(), null);
        }
    }
}

fn lint_imports_and_feature_par(p: &mut loader::Package, only_mod: i32, fixes: *mut Vector<diag::LintFix>) {
    let nm = p.modules.len();
    let mut rmods = Vector::<usize>::new();
    for m in 0..nm {
        if p.modules[m].has_ast && lint_reported(p, m, only_mod) {
            rmods.push(m);
        }
    }
    let nrm = rmods.len();
    if p.jobs == 1 || nrm <= 1 {
        lint_unused_imports(p, only_mod, fixes);
        lint_feature_unsafe(p, only_mod, fixes);
        return;
    }
    p.ensure_index();
    let mut imported = Vector::<bool>::new();
    imported.resize_default(nm);
    for k in 0..p.idx().imports.len() {
        imported.set(p.idx().imports[k] as usize, true);
    }
    let mut imp_outs = Vector::<Option<Box<diag::Errors>>>::with_capacity(nrm);
    let mut feat_outs = Vector::<Option<Box<diag::Errors>>>::with_capacity(nrm);
    for _ in 0..nrm {
        imp_outs.push(Option::<Box<diag::Errors>>::None);
        feat_outs.push(Option::<Box<diag::Errors>>::None);
    }
    let nw = (p.jobs as usize).min(nrm);
    let next = atm::Atomic::<usize>::new(0);
    let ctx = LifCtx {
        p: p,
        rmods: &rmods,
        imported: &imported,
        imp_outs: imp_outs.as_mut_ptr(),
        feat_outs: feat_outs.as_mut_ptr(),
        next: &next,
        nrm: nrm,
    };
    let ctx_addr = ((&ctx) as *const LifCtx) as usize;
    let wg = psync::WaitGroup::new();
    wg.add(nw as i32);
    for _ in 0..nw {
        let wgc = wg.clone();
        launch || {
            let c = unsafe &*(ctx_addr as *const LifCtx);
            let pk = unsafe &*c.p;
            let rms = unsafe &*c.rmods;
            let imps = unsafe &*c.imported;
            let nx = unsafe &*c.next;
            loop {
                let i = nx.fetch_add(1, atm::MemoryOrder::Relaxed);
                if i >= c.nrm {
                    break;
                }
                let m = rms[i];
                if !pk.modules[m].prelude {
                    let mut ei = diag::Errors::new();
                    lint_unused_imports_mod(pk, m, imps, &mut ei);
                    if ei.has_warnings() || ei.has_errors() {
                        *unsafe &mut *(c.imp_outs + i) = Some(Box::new(ei));
                    }
                }
                let mut ef = diag::Errors::new();
                feature_lints(pk, m, &mut ef);
                if ef.has_warnings() || ef.has_errors() {
                    *unsafe &mut *(c.feat_outs + i) = Some(Box::new(ef));
                }
            }
            wgc.done();
        };
    }
    wg.wait_masked();
    for i in 0..nrm {
        if let Some(mut e) = replace(imp_outs.index_mut(i), Option::<Box<diag::Errors>>::None) {
            lint_flush(p, rmods[i], e.deref_mut(), fixes);
        }
    }
    for i in 0..nrm {
        if let Some(mut e) = replace(feat_outs.index_mut(i), Option::<Box<diag::Errors>>::None) {
            lint_flush(p, rmods[i], e.deref_mut(), fixes);
        }
    }
}

// Shared worker state for parallel `@assert` / compile-time contract execution using per-worker `Interp` engines.
struct ApStage {
    pub(package) p: *mut loader::Package,
    pub(package) jobs: *const Vector<BcJob>,
    pub(package) outs: *mut Option<Box<diag::Errors>>,
    pub(package) engines: *const UnsafeCell<Vector<Option<Box<iri::Interp>>>>,
    pub(package) ran0: *const Set<u64>,
}

fn ap_engine_new(st: &ApStage) Box<iri::Interp> {
    let mut cev = iri::interp_new(st.p);
    let master = (unsafe (&*st.p).cir) as *mut iri::Interp;
    cev.all_typed = true;
    cev.build_steps = unsafe (&*master).build_steps;
    cev.build_mem = unsafe (&*master).build_mem;
    cev.keep_view = unsafe (&*master).keep_view;
    cev.record_folds = unsafe (&*master).record_folds;
    for k in unsafe (*st.ran0).iter() {
        cev.ran0.insert(*k);
    }
    return Box::new(cev);
}

fn ap_job_w(ctx: *mut void, j: u32, wid: usize) {
    let st = unsafe &*(ctx as *const ApStage);
    let p = unsafe &mut *st.p;
    let job = *(unsafe &*st.jobs).at(j as usize);
    let m = job.m as usize;
    let serial = p.jobs == 1;
    let cev: *mut iri::Interp = if serial {
        p.cir as *mut iri::Interp
    } else {
        let slot = unsafe (*(*st.engines).get()).index_mut(wid);
        if slot.is_none() {
            *slot = Some(ap_engine_new(st));
        }
        switch slot {
            Some(e) => e.deref_mut(),
            None => null,
        }
    };
    for k in job.lo as usize..job.hi as usize {
        let it = p.sched.by_node[k] as usize;
        let meta = *p.idx().items.at(it);
        if meta.kind != loader::ItemKind::IK_FUNCTION as u8 && meta.kind != loader::ItemKind::IK_METHOD as u8 {
            continue;
        }
        let tp9 = if p.icost_on {
            std::parallel::platform::now_ns()
        } else {
            0u64
        };
        let mut errs = diag::Errors::new();
        ap_check_fn(&mut errs, p.module_ast_const(m as ModuleId), m, meta.node, unsafe &mut *cev);
        if p.icost_on {
            gitems::mod_cost(p, m, 1, std::parallel::platform::now_ns() - tp9);
        }
        if errs.errors.len() != 0 {
            *unsafe &mut *(st.outs + it) = Some(Box::new(errs));
        }
    }
    if !serial {
        let e = unsafe &mut *cev;
        if e.bodies.len() > 128 {
            e.clear_body_cache();
        }
    }
}

pub(module) fn check_recursion(p: &loader::Package, keep: &irl::Keep, only_mod: i32, comp: &mut Vector<u32>) bool {
    let mut reported = Vector::<bool>::with_capacity(p.modules.len());
    let mut graph = Vector::<bool>::with_capacity(p.modules.len());
    for m in 0..p.modules.len() {
        reported.push(lint_reported(p, m, only_mod));
        graph.push(
            reported[m] || only_mod < 0 && p.modules.at(m).has_ast && p.module_ast_const(m as ModuleId).contracts.len() != 0,
        );
    }
    return recur::check_kept(p, keep, &reported, &graph, comp);
}

pub(module) fn check_always_panics(p: &mut loader::Package, only_mod: i32) {
    if p.cir == null {
        return;
    }
    let n = p.modules.len();
    let mut jobs = Vector::<BcJob>::new();
    bc_jobs(p, &mut jobs);
    let mut w: usize = 0;
    for j in 0..jobs.len() {
        if lint_reported(p, jobs[j].m as usize, only_mod) {
            jobs.set(w, jobs[j]);
            w += 1;
        }
    }
    jobs.truncate(w);
    let ni = p.idx().items.len();
    let mut outs = Vector::<Option<Box<diag::Errors>>>::with_capacity(ni);
    for _ in 0..ni {
        outs.push(Option::<Box<diag::Errors>>::None);
    }
    let par = p.jobs != 1 && n > 1;
    let cirp = p.cir as *mut iri::Interp;
    if par {
        set_stage_locks(p, true);
    }
    let nw_ap = p.jobs.max(1) as usize;
    let mut eng_vec = Vector::<Option<Box<iri::Interp>>>::with_capacity(nw_ap);
    for _ in 0..nw_ap {
        eng_vec.push(Option::<Box<iri::Interp>>::None);
    }
    let engines = UnsafeCell::<Vector<Option<Box<iri::Interp>>>>::new(eng_vec);
    let mut ran0 = Set::<u64>::new();
    if par {
        for k in unsafe (*cirp).ran0.iter() {
            ran0.insert(*k);
        }
    }
    let mut st = ApStage { p: p, jobs: &jobs, outs: outs.index_mut(0), engines: &engines, ran0: &ran0 };
    let mut marks = Vector::<u64>::with_capacity(n);
    for m in 0..n {
        marks.push(p.modules[m].ast.get_ref().used_mark());
    }
    let mut g = sch::Jobs::independent(jobs.len());
    for j in 0..jobs.len() {
        let mj = jobs[j].m as usize;
        let tot_it = (p.idx().mod_items[mj + 1] - p.idx().mod_items[mj]).max(1) as u64;
        let ch_it = (jobs[j].hi - jobs[j].lo).max(1) as u64;
        g.cost.set(j, (p.modules[mj].source.len() as u64 * ch_it + tot_it - 1) / tot_it);
    }
    g.sort_cost = true;
    sch::run_jobs_workers(&mut g, p.jobs, ap_job_w, &mut st, null);
    if par {
        set_stage_locks(p, false);
    }
    for m in 0..n {
        p.modules[m].ast.get_mut().used_rollback(marks[m]);
    }
    let ev = engines.get_ref();
    for i in 0..ev.len() {
        if let Some(e) = ev.at(i) {
            unsafe (*cirp).st_absorb(e.get());
        }
    }
    for m in 0..n {
        let mut errs = diag::Errors::new();
        for it in p.idx().mod_items[m] as usize..p.idx().mod_items[m + 1] as usize {
            append_errs(&mut errs, outs.index_mut(it));
        }
        if errs.errors.len() != 0 {
            p.ok = false;
            errs.finalize(&p.modules[m].source, &p.modules[m].file);
            errs.log();
        }
    }
}

fn lint_proofs(p: &mut loader::Package, keep: &irl::Keep, comp: &Vector<u32>, only_mod: i32) {
    if !prv::any_contracts(p) {
        return;
    }
    let n = p.modules.len();
    let mut skip = Vector::<bool>::with_capacity(n);
    for m in 0..n {
        skip.push(!p.modules[m].has_ast || !lint_reported(p, m, only_mod));
    }
    let mut held = Vector::<bool>::with_capacity(n);
    held.resize_default(n);
    let mut facts = Vector::<u64>::new();
    let mut walked = Vector::<Vector<u64>>::new();
    let mut no_br = Vector::<Vector<u64>>::new();
    let mut no_bh = Vector::<bool>::new();
    let mut warned: u32 = 0;
    let mut pl = loader::ProofLint { spent: 0, hints: Vector::<loader::ProofHint>::new() };
    let ok = run_prove_kept(
        p,
        keep,
        comp,
        &skip,
        skip.as_slice()[0..0],
        None,
        &mut held,
        &mut facts,
        &mut walked,
        false,
        &mut no_br,
        &mut no_bh,
        &mut warned,
        &mut pl,
    );
    p.ok = ok && p.ok;
    p.lint_warnings = p.lint_warnings + warned;
    p.proof_lint = pl;
}

// Run diagnostic-only lint passes (unused items/members, always-panics, recursion, discarded
// results, concurrency/unsafe, docs, proofs).
fn lint_diag_passes(p: &mut loader::Package, lkeep: &irl::Keep, lint_mod: usize) {
    lint_unused_items(p, lint_mod as i32, null);
    let cirp0 = p.cir as *mut iri::Interp;
    if cirp0 != null {
        unsafe (*cirp0).all_typed = true;
    }
    check_always_panics(p, lint_mod as i32);
    let mut comp = Vector::<u32>::new();
    p.ok = check_recursion(p, lkeep, lint_mod as i32, &mut comp) && p.ok;
    lint_discarded_results(p, lint_mod as i32);
    lint_conc_and_unsafe_par(p, lint_mod as i32);
    lint_unused_members(p, lint_mod as i32);
    if p.lint_docs {
        lint_docs_pass(p, lint_mod as i32);
    }
    if p.lint_proofs && p.ok {
        lint_proofs(p, lkeep, &comp, lint_mod as i32);
    }
}

/// Run semantic/doc/unsafe/unused/import/const lint passes on `p`.
/// Returns 0 when verified clean, 1 when errors or warnings were logged, or 2 when `fixes != null`
/// collected fixes or deferred suppressed warnings for a follow-up non-fix pass.
pub(package) fn lint_package(
    p: &mut loader::Package,
    target: i32,
    lint_mod: usize,
    fixes: *mut Vector<diag::LintFix>,
    ftexts: *mut Vector<String>,
    suggest_const: bool,
) i32 {
    defer {
        if p.jobs != 1 {
            prt::shutdown();
        }
    }
    p.platform_filter(target);
    if p.root_module != 0 {
        p.index_append();
    }
    if !audit::check_no_trusted_code(p) || !audit::check_forbid_capabilities(p) {
        return 1;
    }
    let n = p.modules.len();
    let from = p.root_module as usize;
    let mut want = Vector::<bool>::with_capacity(n);
    for i in 0..n {
        want.push(lint_reported(p, i, lint_mod as i32));
    }
    if fixes == null && p.jobs != 1 && n - from > 1 {
        resolve_lint_par(p, &want);
        if !p.ok {
            return 1;
        }
    } else {
        for i in from..n {
            let sel = want[i];
            let fx = pick(sel, fixes, null);
            let ok = resolve_module(p, i, sel, fx);
            p.ok = ok && p.ok;
        }
        if !p.ok {
            return 1;
        }
        gitems::build_serial(p);
    }
    p.ok = typecheck_stage(p, &want, fixes, ftexts) && p.ok;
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
        return 1;
    }
    let mut wms = Vector::<facts::FactsWatermark>::new();
    facts_snapshot(p, &mut wms);
    let mut lkeep = irl::Keep::new();
    p.ok = borrowck_all(p, &mut lkeep, p.test_build, false) && p.ok;
    Global::trim();
    if !p.ok {
        return 1;
    }
    if facts_verify(p, &wms, "borrowck") != 0 {
        return 1;
    }
    layout_pass(p);
    let cirk = p.cir as *mut iri::Interp;
    if fixes == null {
        lint_diag_passes(p, &lkeep, lint_mod);
    }
    lint_imports_and_feature_par(p, lint_mod as i32, fixes);
    if suggest_const {
        lint_const_suggest(p, lint_mod as i32, fixes);
    }
    let mut need_recheck = false;
    if fixes != null {
        if unsafe (*fixes).len() == 0 && p.lint_warnings == 0 {
            lint_diag_passes(p, &lkeep, lint_mod);
        } else {
            need_recheck = true;
        }
    }
    if cirk != null {
        unsafe (*cirk).keep_view_clear();
    }
    if !p.ok {
        return 1;
    }
    if need_recheck {
        return 2;
    }
    if p.lint_warnings != 0 {
        return 1;
    }
    return 0;
}
