// Core IR lowerer state, scopes, defers, places, and tape builders.
import ir::lower::stmt as *;
import ir::lower::expr as *;
import ir::lower::places_match as *;
import lexer::token as tok;
import lexer::token_type as tt;
import ast::ast as *;
import ast::facts as facts;
import module::loader as loader;
import ir::core as ir;
import ir::pack as irp;
import std::parallel::data as dpar;
import std::mem::ptr;
import ir::layout as lay;
import ir::interp as iri;

// Lexical AST declaration to Core IR `LocalId` mapping pushed on the scope stack.
@derive(Copy)
pub(module) struct Binding {
    pub(package) decl: NodeId,
    pub(package) local: ir::LocalId,
}

// Active loop frame recording `break`/`continue` targets, unwind depths for `defer`/locals, and loop-expression result place.
@derive(Copy)
pub(module) struct LoopCtx {
    pub(package) label: tok::Span,
    pub(package) brk: ir::BlockId,
    pub(package) cont: ir::BlockId,
    pub(package) defer_depth: usize,
    pub(package) brk_defer_depth: usize,
    pub(package) locals_depth: usize,
    pub(package) result: ir::PlaceId, // `IR_NONE` for statement loops
}

// Partial-initialization cleanup descriptor for an array literal whose element constructor may exit early.
@derive(Copy)
pub(module) struct TailDrop {
    pub(package) arr: ir::PlaceId,
    pub(package) idx: ir::PlaceId, // loop cursor of initialized elements
    pub(package) len: ir::PlaceId,
    pub(package) elem: TypeId,
    pub(package) span: tok::Span,
}

pub(module) const DEFER_TAIL: NodeId = 0x80000000u32;

pub(module) const SW_PIECE_MAX: i64 = 256;
pub(module) const SW_CASES_MAX: i64 = 1024;
const WALK_MAX: u32 = 64;
pub(module) const STR_DISPATCH_MIN: usize = 4;

pub(module) const fn span_len(r: (u32, u32)) u32 {
    return r.1 - r.0;
}

/// One generic-parameter substitution binding for instance-aware lowering: `(pm, pnode) -> (am, at)`.
@derive(Copy)
pub(package) struct LSub {
    pub(package) pm: ModuleId,
    pub(package) pnode: NodeId,
    pub(package) am: ModuleId,
    pub(package) at: TypeId,
}

// Active `inline for` reflection-binder frame mapping a binder loop (`fields`, `variants`, `payloads`)
// to its current compile-time index and target place(s).
@derive(Copy)
pub(module) struct ProjFrame {
    pub(package) binder: NodeId,
    pub(package) idx: i64, // current field, variant, or payload index
    pub(package) vidx: i64, // enclosing variant index when `mode == 2` (payload loop)
    pub(package) mode: u8, // 0 = struct fields, 1 = enum variants, 2 = variant payloads
    pub(package) sub0: ir::PlaceId, // primary subject reference place
    pub(package) sub1: ir::PlaceId, // optional paired subject (`other`)
    pub(package) owner_st: TypeId, // concrete aggregate type being reflected
}

// Lazily resolved prelude collection/view declarations used to detect bounds-checked indexing views.
pub(module) struct ViewDecls {
    pub(package) ok: bool,
    pub(package) v_str: DefId,
    pub(package) v_slice: DefId,
    pub(package) v_slice_mut: DefId,
    pub(package) v_vector: DefId,
    pub(package) v_string: DefId,
}

// Temporary lifetime-extension context tracking whether the current expression feeds a tail-value arm or ref binding.
pub(module) struct ExtCx {
    pub(package) arm: NodeId,
    pub(package) val: NodeId,
    pub(package) rf: NodeId,
    pub(package) depth: u32, // `EXT_NONE` outside an extendable arm
}

pub(module) const EXT_NONE: u32 = 0xFFFFFFFFu32;

pub(module) const WROTE: ir::OperandId = 0xFFFFFFFEu32;

pub(module) const fn ext_none() ExtCx {
    return ExtCx { arm: NODE_NONE, val: NODE_NONE, rf: NODE_NONE, depth: EXT_NONE };
}

const fn vd_none() DefId {
    return DefId { module: 0, node: NODE_NONE };
}

pub(module) const fn vd_is(d: DefId, decl: NodeId, m: ModuleId) bool {
    return d.node != NODE_NONE && d.node == decl && d.module == m;
}

pub(module) const ERR_TYPE_SLUG: str<'static> = "error type";
const ERR_UNSEEN: str<'static> = "a declaration the reader does not see checked";

/// `Lowerer.err` sentinel for an unrecognized `@intrinsic`, tolerated only under `--bootstrap-tags`.
pub(package) const UNKNOWN_INTRINSIC_SLUG: str<'static> = "an intrinsic this compiler does not know";

pub(module) const fn member_data(sub: NodeId, index: u32) u32 {
    if sub != NODE_NONE {
        return ir::IR_NONE;
    }
    return index;
}

/// Reusable AST-to-Core-IR lowering driver holding the in-progress `CoreTables`, scope/defer stacks,
/// and optional borrowck replay tape; pool capacities persist across `retarget`/`relower_const` calls.
pub(module) struct CancelLadder {
    pub(module) entry_b: u32,
    pub(module) body_b: u32,
    pub(module) locals: Vector<ir::LocalId>,
    pub(module) defers: Vector<NodeId>,
}

pub(package) struct Lowerer {
    pub(package) f: facts::TypedFacts,
    pub(package) pkg: *const loader::Package,
    pub(package) module: ModuleId,
    pub(package) src: str<'static>,
    pub(package) body: ir::CoreBody,
    pub(module) t: ir::CoreTables,
    pub(package) err: str<'static>,
    pub(package) err_node: NodeId,
    pub(package) user_err: NodeId,
    pub(package) user_msg: str<'static>,
    pub(package) env: Vector<LSub>,
    pub(module) list_node: NodeId,
    pub(module) proj_frames: Vector<ProjFrame>,
    pub(module) binds: Vector<Binding>,
    pub(module) bind_ix: Map<NodeId, ir::LocalId>,
    pub(module) loops: Vector<LoopCtx>,
    pub(module) defers: Vector<NodeId>,
    pub(module) tail_drops: Vector<TailDrop>,
    pub(module) scope_defers: Vector<usize>,
    pub(module) scope_locals: Vector<ir::LocalId>,
    pub(module) scope_local_marks: Vector<usize>,
    pub(module) ext: ExtCx,
    pub(module) moved_binds: Vector<u64>,
    pub(module) item_keys: Vector<u64>,
    pub(module) item_ix: Map<u64, ir::LocalId>,
    pub(package) closures: Vector<NodeId>,
    pub(package) mut_binds: Vector<NodeId>,
    pub(package) unsafe_spans: Vector<u64>,
    pub(package) tape: Vector<u64>,
    pub(module) tape_mute: u32,
    pub(module) in_defer: u32,
    pub(module) free_mask: bool,
    pub(module) contract_fn: NodeId,
    pub(module) ghost_fn: bool,
    pub(module) in_site: bool,
    pub(module) chk_nodes: Vector<NodeId>,
    pub(module) chk_base: usize,
    pub(module) chk_lbase: u32,
    pub(module) chk_lbases: Vector<u32>,
    pub(module) chk_poison: Vector<u32>,
    pub(module) chk_narrow: bool,
    pub(module) chk_mask: u32,
    pub(module) pending_lets: Vector<ir::LocalId>,
    pub(module) known: Map<ir::LocalId, ir::RvalueId>,
    pub(module) known_keys: Vector<ir::LocalId>,
    pub(module) chk_on: u8,
    pub(module) chk_caw_m: ModuleId,
    pub(module) chk_caw_n: NodeId,
    pub(module) cancel_end_b: u32,
    pub(module) cancel_ladders: Vector<CancelLadder>,
    pub(module) u32_pool: Vector<Vector<u32>>,
    pub(module) views: ViewDecls,
    pub(module) lay: lay::Svc,
    pub(module) ev: *const iri::Interp,
    pub(package) need_m: ModuleId,
    pub(package) need_n: NodeId,
    pub(module) cur: ir::BlockId,
    pub(module) run_start: u32,
    pub(package) spill_buf: Vector<u8>,
}

pub(package) const KB_GENERIC: u16 = 1;
pub(package) const KB_INLINE_OK: u16 = 2;
pub(package) const KB_HAS_CONTRACTS: u16 = 4;
pub(package) const KB_HAS_ENTRY_FACTS: u16 = 8;

fn exact_u8(v: &Vector<u8>) Vector<u8> {
    if v.len() == 0 {
        return Vector::<u8>::new();
    }
    let mut out = Vector::<u8>::with_capacity(v.len());
    out.extend_copy(v);
    return out;
}

fn exact_node(v: &Vector<NodeId>) Vector<NodeId> {
    if v.len() == 0 {
        return Vector::<NodeId>::new();
    }
    let mut out = Vector::<NodeId>::with_capacity(v.len());
    out.extend_copy(v);
    return out;
}

const fn body_flags_of(b: &ir::CoreBody) u16 {
    let mut fl: u16 = 0;
    if b.is_generic {
        fl |= KB_GENERIC;
    }
    if b.inline_size_ok {
        fl |= KB_INLINE_OK;
    }
    if b.contracts.len() != 0 {
        fl |= KB_HAS_CONTRACTS;
    }
    if b.entry_ranges.len() != 0 || b.entry_rels.len() != 0 || b.entry_nonnull != 0 || b.entry_field_ranges.len() != 0 || b.entry_field_rels.len() != 0 || b.field_facts.len() != 0 || b.ret_flags != 0 || b.body_flags != 0 {
        fl |= KB_HAS_ENTRY_FACTS;
    }
    return fl;
}

/// Compact finished lowering retained in `Keep`: scalar metadata, packed/spilled `CoreBody`, and queued closure `NodeId`s.
pub(package) struct KeptBody {
    pub(package) owner: DefId,
    pub(package) module: ModuleId,
    pub(package) flags: u16,
    pub(package) nblocks: u32,
    pub(package) spill_len: u32,
    pub(package) spill_off: u64,
    pub(package) closures: Vector<NodeId>,
    pub(package) packed: Vector<u8>,
    pub(package) body_box: Option<Box<ir::CoreBody>>,
}

extend KeptBody {
    pub(package) fn copy(body: &ir::CoreBody, closures: &Vector<NodeId>) KeptBody {
        let mut raw = Vector::<u8>::new();
        irp::pack_body(body, true, &mut raw);
        return KeptBody {
            owner: body.owner,
            module: body.module,
            flags: body_flags_of(body),
            nblocks: body.blocks_len() as u32,
            spill_len: 0,
            spill_off: 0,
            closures: exact_node(closures),
            packed: exact_u8(&raw),
            body_box: None,
        };
    }

    pub(package) fn clone_from(src: &KeptBody, spill: *const irp::SpillFile, raw: &mut Vector<u8>) KeptBody {
        if let Some(bx) = &src.body_box {
            raw.clear_copy();
            irp::pack_body(bx.deref(), false, raw);
            return KeptBody {
                owner: src.owner,
                module: src.module,
                flags: src.flags,
                nblocks: src.nblocks,
                spill_len: 0,
                spill_off: 0,
                closures: exact_node(&src.closures),
                packed: exact_u8(raw),
                body_box: None,
            };
        }
        if src.spill_len != 0 {
            assert(spill != null, "spilled KeptBody requires active SpillFile");
            raw.clear_copy();
            raw.resize_default(src.spill_len as usize);
            let ok = unsafe (*spill).read_at(src.spill_off, src.spill_len as usize, raw.as_mut_ptr());
            assert(ok, "SpillFile::read_at failed");
            return KeptBody {
                owner: src.owner,
                module: src.module,
                flags: src.flags,
                nblocks: src.nblocks,
                spill_len: 0,
                spill_off: 0,
                closures: exact_node(&src.closures),
                packed: exact_u8(raw),
                body_box: None,
            };
        }
        return KeptBody {
            owner: src.owner,
            module: src.module,
            flags: src.flags,
            nblocks: src.nblocks,
            spill_len: 0,
            spill_off: 0,
            closures: exact_node(&src.closures),
            packed: exact_u8(&src.packed),
            body_box: None,
        };
    }

    pub(package) fn from_body(body: ir::CoreBody) KeptBody {
        let mut raw = Vector::<u8>::new();
        irp::pack_body(&body, false, &mut raw);
        return KeptBody {
            owner: body.owner,
            module: body.module,
            flags: body_flags_of(&body),
            nblocks: body.blocks_len() as u32,
            spill_len: 0,
            spill_off: 0,
            closures: Vector::<NodeId>::new(),
            packed: exact_u8(&raw),
            body_box: None,
        };
    }

    pub(package) fn empty(m: ModuleId, owner: NodeId) KeptBody {
        return KeptBody {
            owner: DefId { module: m, node: owner },
            module: m,
            flags: 0,
            nblocks: 0,
            spill_len: 0,
            spill_off: 0,
            closures: Vector::<NodeId>::new(),
            packed: Vector::<u8>::new(),
            body_box: None,
        };
    }

    @always_inline
    pub(package) const fn is_generic(self: &Self) bool {
        return (self.flags & KB_GENERIC) != 0;
    }

    @always_inline
    pub(package) const fn inline_size_ok(self: &Self) bool {
        return (self.flags & KB_INLINE_OK) != 0;
    }

    @always_inline
    pub(package) const fn has_contracts(self: &Self) bool {
        return (self.flags & KB_HAS_CONTRACTS) != 0;
    }

    @always_inline
    pub(package) const fn has_entry_facts(self: &Self) bool {
        return (self.flags & KB_HAS_ENTRY_FACTS) != 0;
    }

    @always_inline
    pub(package) const fn is_unpacked(self: &Self) bool {
        return self.body_box.is_some();
    }

    pub(package) const fn unpacked_ref(self: &Self) &ir::CoreBody {
        return self.body_box.as_ref().unwrap().deref();
    }

    pub(package) const fn retained_bytes(self: &Self) usize {
        let bx = if let Some(b) = &self.body_box {
            sizeof(ir::CoreBody) + b.deref().retained_bytes() as usize
        } else {
            0usize
        };
        return self.closures.capacity() * 4 + self.packed.capacity() + bx;
    }

    pub(package) fn unpack_into(self: &Self, spill: *const irp::SpillFile, raw: &mut Vector<u8>, dst: &mut ir::CoreBody) bool {
        if let Some(bx) = &self.body_box {
            *dst = ir::CoreBody::compact_from(bx.deref());
            return true;
        }
        if self.spill_len != 0 {
            if spill == null {
                return false;
            }
            raw.clear_copy();
            raw.resize_default(self.spill_len as usize);
            if !unsafe (*spill).read_at(self.spill_off, self.spill_len as usize, raw.as_mut_ptr()) {
                return false;
            }
            return irp::unpack_body(raw.as_slice(), dst);
        }
        if self.packed.len() != 0 {
            return irp::unpack_body(&self.packed, dst);
        }
        dst.clear(self.owner, self.module);
        return true;
    }

    pub(package) fn body_or_unpack<'a>(
        self: &'a Self,
        spill: *const irp::SpillFile,
        raw: &mut Vector<u8>,
        scratch: &'a mut ir::CoreBody,
    ) &'a ir::CoreBody {
        if let Some(bx) = &self.body_box {
            return bx.deref();
        }
        let ok = self.unpack_into(spill, raw, scratch);
        assert(ok, "KeptBody::unpack_into failed");
        return scratch;
    }

    pub(package) fn ensure_unpacked(self: &mut Self, spill: *const irp::SpillFile, raw: &mut Vector<u8>) &mut ir::CoreBody {
        if self.body_box.is_none() {
            let mut b = Box::new(ir::CoreBody::new(self.owner, self.module));
            let ok = self.unpack_into(spill, raw, b.deref_mut());
            assert(ok, "KeptBody::ensure_unpacked failed");
            self.body_box = Some(b);
            self.packed = Vector::<u8>::new();
        }
        return self.body_box.as_mut().unwrap().deref_mut();
    }

    pub(package) fn repack_or_spill(self: &mut Self, spill: *mut irp::SpillFile, raw: &mut Vector<u8>) {
        if let Some(bx) = replace(&mut self.body_box, Option::<Box<ir::CoreBody>>::None) {
            let b = bx.deref();
            self.owner = b.owner;
            self.module = b.module;
            self.flags = body_flags_of(b);
            self.nblocks = b.blocks_len() as u32;
            raw.clear_copy();
            irp::pack_body(b, false, raw);
            if spill != null && !b.is_generic && raw.len() >= SPILL_MIN_BYTES && raw.len() <= u32::MAX as usize {
                if let Some(off) = unsafe (*spill).write_chunk(raw.as_slice()) {
                    self.spill_off = off;
                    self.spill_len = raw.len() as u32;
                    self.packed = Vector::<u8>::new();
                    return;
                }
            }
            self.spill_off = 0;
            self.spill_len = 0;
            self.packed = exact_u8(raw);
        }
    }

    pub(package) fn take_into(
        self: &mut Self,
        spill: *const irp::SpillFile,
        raw: &mut Vector<u8>,
        dst_body: &mut ir::CoreBody,
        dst_closures: &mut Vector<NodeId>,
    ) {
        if let Some(mut bx) = replace(&mut self.body_box, Option::<Box<ir::CoreBody>>::None) {
            *dst_body = replace(bx.deref_mut(), ir::CoreBody::new(self.owner, self.module));
        } else {
            let ok = self.unpack_into(spill, raw, dst_body);
            assert(ok, "KeptBody::take_into failed");
        }
        *dst_closures = replace(&mut self.closures, Vector::<NodeId>::new());
        *self = KeptBody::empty(self.owner.module, self.owner.node);
    }
}

pub(package) fn module_bodies(p: &loader::Package, m: usize) usize {
    if !p.modules.at(m).has_ast {
        return 0;
    }
    let a = p.module_ast_const(m as ModuleId);
    let nb9 = a.nodes.len();
    let mut n: usize = 0;
    for i in 0..a.nnodes() {
        let k = a.at_const(Ast::nth_id_n(nb9, i)).kind;
        if k == NodeKind::NODE_FUNCTION || k == NodeKind::NODE_CLOSURE {
            n += 1;
        }
    }
    return n;
}

const SPILL_MIN_BYTES: usize = 4096;

/// Package-lifetime store of borrowck-lowered `KeptBody`s keyed by `skey_mix(0, module << 32 | owner)`.
/// Consumers take bodies out on first demand; `viewers > 0` forbids reallocation while CTFE reads it.
pub(package) struct Keep {
    pub(package) ix: Map<u64, u64>,
    pub(package) kept: Vector<KeptBody>,
    pub(package) viewers: u32,
    pub(package) spill: Option<Box<irp::SpillFile>>,
    spill_buf: Vector<u8>,
    spill_batch: Vector<u32>,
    pack_scratch: Vector<u8>,
    batch_mode: bool,
}

extend Keep {
    pub(package) fn new() Keep {
        return Keep {
            ix: Map::<u64, u64>::new(),
            kept: Vector::<KeptBody>::new(),
            viewers: 0,
            spill: None,
            spill_buf: Vector::<u8>::new(),
            spill_batch: Vector::<u32>::new(),
            pack_scratch: Vector::<u8>::new(),
            batch_mode: false,
        };
    }

    pub(package) fn enable_spill(self: &mut Self) {
        if self.spill.is_none() && !self.batch_mode {
            self.spill = irp::SpillFile::open_temp();
        }
    }

    pub(package) const fn enable_batch_spill(self: &mut Self) {
        self.batch_mode = true;
    }

    @always_inline
    pub(package) const fn spill_ptr(self: &Self) *const irp::SpillFile {
        return switch &self.spill {
            Some(sp) => sp.get(),
            None => null,
        };
    }

    @always_inline
    pub(package) const fn spill_mut_ptr(self: &mut Self) *mut irp::SpillFile {
        return switch &mut self.spill {
            Some(sp) => sp.deref_mut(),
            None => null,
        };
    }

    pub(package) fn body_or_unpack<'a>(self: &'a Self, k: usize, raw: &mut Vector<u8>, scratch: &'a mut ir::CoreBody) &'a ir::CoreBody {
        return self.kept.at(k).body_or_unpack(self.spill_ptr(), raw, scratch);
    }

    pub(package) fn reserve_bodies(self: &mut Self, n: usize) {
        self.kept.reserve(n);
    }

    pub(package) fn reserve(self: &mut Self, n: usize) {
        self.kept.reserve_exact(n);
        self.ix.reserve(n);
    }

    pub(package) const fn retained_bytes(self: &Self) usize {
        let mut b: usize = self.kept.capacity() * sizeof(KeptBody);
        for i in 0..self.kept.len() {
            b += self.kept.at(i).retained_bytes();
        }
        return b;
    }

    pub(package) fn clear(self: &mut Self) {
        self.kept.clear();
        self.ix.clear_keeping(4096);
        self.spill_buf.clear_copy();
        self.spill_batch.clear_copy();
    }

    /// Return the `kept` index of non-generic body `(module, node)`, or `-1` if absent or generic.
    pub(package) fn view(self: &Self, module: ModuleId, node: NodeId) i64 {
        let key = skey_mix(0, module as u64 << 32 | node as u64);
        switch self.ix.get(&key) {
            Some(v) => {
                if self.kept.at((*v) as usize).is_generic() {
                    return -1;
                }
                return (*v) as i64;
            },
            None => {
                return -1;
            },
        }
    }

    /// Rewrite every kept body's `TypeId`s through the package's last publication map, in parallel when `jobs > 1`.
    pub(package) fn remap_types(self: &mut Self, p: &loader::Package) usize {
        let mut n: usize = 0;
        for i in 0..self.kept.len() {
            let m = self.kept.at(i).module as usize;
            if m < p.pub_map.len() && p.pub_map.at(m).len() != 0 {
                n += 1;
            }
        }
        if n == 0 {
            return 0;
        }
        let sp = self.spill_mut_ptr();
        if p.jobs == 1 || self.kept.len() < 2 {
            let mut raw = Vector::<u8>::new();
            for i in 0..self.kept.len() {
                remap_kept(p, self.kept.index_mut(i), sp, &mut raw);
            }
            return n;
        }
        let pa = (p as *const loader::Package) as usize;
        let ka = self.kept.as_mut_ptr() as usize;
        let sa = sp as usize;
        dpar::range(
            0..self.kept.len(),
            |i: usize| {
                // Safety: each worker exclusively mutates `self.kept[i]` while reading immutable `p`
                // and writing atomically to thread-safe `SpillFile`.
                let mut raw = Vector::<u8>::new();
                remap_kept(
                    unsafe &*ptr::from_addr_mut::<loader::Package>(pa),
                    unsafe &mut *(ptr::from_addr_mut::<KeptBody>(ka) + i),
                    ptr::from_addr_mut::<irp::SpillFile>(sa),
                    &mut raw,
                );
            },
        );
        return n;
    }

    pub(package) fn flush_batch_spill(self: &mut Self, master: &mut Keep) {
        if self.spill_batch.len() == 0 {
            return;
        }
        if let Some(sp) = &master.spill {
            if let Some(base_off) = sp.write_chunk(&self.spill_buf) {
                for j in 0..self.spill_batch.len() {
                    let idx = self.spill_batch[j] as usize;
                    self.kept.index_mut(idx).spill_off += base_off;
                }
                self.spill_buf.clear_copy();
                self.spill_batch.clear_copy();
                return;
            }
        }
        for j in 0..self.spill_batch.len() {
            let idx = self.spill_batch[j] as usize;
            let kb = self.kept.index_mut(idx);
            let lo = kb.spill_off as usize;
            let len = kb.spill_len as usize;
            kb.packed = Vector::<u8>::with_capacity(len);
            kb.packed.extend_from_slice(&self.spill_buf[lo..lo + len]);
            kb.spill_off = 0;
            kb.spill_len = 0;
        }
        self.spill_buf.clear_copy();
        self.spill_batch.clear_copy();
    }

    pub(package) fn absorb(self: &mut Self, other: &mut Keep) {
        if self.viewers == 0 {
            self.kept.reserve(other.kept.len());
        } else {
            assert(self.kept.len() + other.kept.len() <= self.kept.capacity(), "a viewed keep never reallocates");
        }
        for i in 0..other.kept.len() {
            let d = other.kept.at(i).owner;
            let key = skey_mix(0, d.module as u64 << 32 | d.node as u64);
            if self.ix.contains_key(&key) {
                continue;
            }
            let moved = replace(other.kept.index_mut(i), KeptBody::empty(d.module, d.node));
            self.ix.insert(key, self.kept.len() as u64);
            self.kept.push(moved);
        }
    }

    pub(package) fn put(self: &mut Self, src: &Lowerer) {
        assert(self.viewers == 0 || self.kept.len() < self.kept.capacity(), "a viewed keep never reallocates");
        let d = src.body.owner;
        let key = skey_mix(0, d.module as u64 << 32 | d.node as u64);
        if self.ix.contains_key(&key) {
            return;
        }
        self.pack_scratch.clear_copy();
        irp::pack_body(&src.body, true, &mut self.pack_scratch);
        let mut kb = KeptBody {
            owner: d,
            module: src.body.module,
            flags: body_flags_of(&src.body),
            nblocks: src.body.blocks_len() as u32,
            spill_len: 0,
            spill_off: 0,
            closures: exact_node(&src.closures),
            packed: Vector::<u8>::new(),
            body_box: None,
        };
        let plen = self.pack_scratch.len();
        if !src.body.is_generic && plen >= SPILL_MIN_BYTES && plen <= u32::MAX as usize {
            if self.batch_mode {
                let rel = self.spill_buf.len() as u64;
                self.spill_buf.extend_copy(&self.pack_scratch);
                kb.spill_off = rel;
                kb.spill_len = plen as u32;
                self.spill_batch.push(self.kept.len() as u32);
            } else if let Some(sp) = &self.spill {
                if let Some(off) = sp.write_chunk(&self.pack_scratch) {
                    kb.spill_off = off;
                    kb.spill_len = plen as u32;
                } else {
                    kb.packed = exact_u8(&self.pack_scratch);
                }
            } else {
                kb.packed = exact_u8(&self.pack_scratch);
            }
        } else {
            kb.packed = exact_u8(&self.pack_scratch);
        }
        self.ix.insert(key, self.kept.len() as u64);
        self.kept.push(kb);
    }

    pub(package) fn insert(self: &mut Self, kb: KeptBody) {
        assert(self.viewers == 0 || self.kept.len() < self.kept.capacity(), "a viewed keep never reallocates");
        let d = kb.owner;
        let key = skey_mix(0, d.module as u64 << 32 | d.node as u64);
        if self.ix.contains_key(&key) {
            return;
        }
        self.ix.insert(key, self.kept.len() as u64);
        self.kept.push(kb);
    }
}

pub(package) const fn ci_module(v: u64) ModuleId {
    return (v >> 40) as ModuleId;
}
pub(package) const fn ci_decl(v: u64) NodeId {
    return (v >> 8 & 0xFFFFFFFFu64) as NodeId;
}

extend Lowerer {
    pub(package) const fn p<'a>(self: &Self) &'a loader::Package {
        return unsafe &*self.pkg;
    }

    pub(package) fn new(pkg: *const loader::Package, module: ModuleId, owner: NodeId) Lowerer {
        let pk = unsafe &*pkg;
        let a = pk.module_ast_const(module);
        let sp = pk.source_of(module as usize);
        return Lowerer {
            f: facts::TypedFacts::of(a),
            pkg: pkg,
            module: module,
            src: sp,
            body: ir::CoreBody::new(DefId { module: module, node: owner }, module),
            t: ir::CoreTables::empty(),
            err_node: NODE_NONE,
            user_err: NODE_NONE,
            list_node: NODE_NONE,
            ext: ext_none(),
            contract_fn: NODE_NONE,
            chk_caw_n: NODE_NONE,
            cancel_end_b: 0xFFFFFFFFu32,
            lay: lay::Svc::new(pkg),
            views: ViewDecls {
                ok: false,
                v_str: vd_none(),
                v_slice: vd_none(),
                v_slice_mut: vd_none(),
                v_vector: vd_none(),
                v_string: vd_none(),
            },
            need_n: NODE_NONE,
        };
    }

    pub(module) fn avget(self: &mut Self) Vector<u32> {
        let v9 = switch self.u32_pool.pop() {
            Some(v) => v,
            None => Vector::<u32>::new(),
        };
        return v9;
    }

    pub(module) fn avput(self: &mut Self, v: Vector<u32>) {
        let mut v9 = v;
        v9.truncate(0);
        self.u32_pool.push(v9);
    }

    pub(package) const fn retained_bytes(self: &Self) u64 {
        return self.body.retained_bytes() + (self.tape.capacity() * 8) as u64;
    }

    /// Retarget a reused `Lowerer` at `module` while retaining pool capacities; clears any staged `env`.
    pub(package) fn retarget(self: &mut Self, module: ModuleId) {
        let p = self.p();
        self.f = facts::TypedFacts::of(p.module_ast_const(module));
        self.module = module;
        let sp = p.source_of(module as usize);
        self.src = sp;
        self.env.truncate(0);
    }

    pub(package) fn take_kept_with_spill(self: &mut Self, slot: &mut KeptBody, spill: *const irp::SpillFile) {
        slot.take_into(spill, &mut self.spill_buf, &mut self.body, &mut self.closures);
        if self.spill_buf.capacity() > 1048576 {
            self.spill_buf = Vector::<u8>::new();
        }
    }

    pub(module) fn begin_body(self: &mut Self, owner: NodeId) {
        if self.t.locals.capacity() == 0 {
            self.t = self.body.unseal();
        }
        self.t.clear();
        self.body.clear(DefId { module: self.module, node: owner }, self.module);
        if owner != NODE_NONE {
            let osp = self.p().module_ast_const(self.module).at_const(owner).span;
            self.body.inst_ticks = self.p().co_inst_on(self.module, osp);
        }
        self.err = "";
        self.err_node = NODE_NONE;
        self.user_err = NODE_NONE;
        self.need_n = NODE_NONE;
        self.list_node = NODE_NONE;
        self.proj_frames.truncate(0);
        for i in 0..self.binds.len() {
            self.bind_ix.remove(&self.binds[i].decl);
        }
        self.binds.truncate(0);
        self.loops.truncate(0);
        self.defers.truncate(0);
        self.tail_drops.truncate(0);
        self.scope_defers.truncate(0);
        self.scope_locals.truncate(0);
        self.scope_local_marks.truncate(0);
        self.moved_binds.truncate(0);
        for i in 0..self.item_keys.len() {
            self.item_ix.remove(&self.item_keys[i]);
        }
        self.item_keys.truncate(0);
        self.closures.truncate(0);
        self.mut_binds.truncate(0);
        self.unsafe_spans.truncate(0);
        self.tape.truncate(0);
        self.lay.reset();
        self.tape_mute = 0;
        self.in_defer = 0;
        self.free_mask = false;
        self.contract_fn = NODE_NONE;
        self.ghost_fn = false;
        self.chk_nodes.truncate(0);
        self.chk_base = 0;
        self.chk_lbase = 0;
        self.chk_lbases.truncate(0);
        self.chk_poison.truncate(0);
        self.chk_narrow = loader::runtime_path(&self.p().modules.at(self.module as usize).path);
        self.chk_mask = 0;
        self.pending_lets.truncate(0);
        self.forget_known(0);
        self.chk_on = 0;
        self.cancel_end_b = 0xFFFFFFFFu32;
        self.cancel_ladders.truncate(0);
        self.cur = 0;
        self.run_start = 0;
    }

    pub(module) fn note_mut_bind(self: &mut Self, expr0: NodeId) {
        let ow = self.body.owner.node;
        if ow == NODE_NONE || self.f.node(ow).kind != NodeKind::NODE_CLOSURE {
            return;
        }
        let mut expr = expr0;
        loop {
            let n = self.f.node(expr);
            if n.kind == NodeKind::NODE_UNARY && (n.as_unary().op == tt::TokenType::Move || n.as_unary().op == tt::TokenType::Unsafe) {
                expr = n.as_data.unary.operand;
            } else if n.kind == NodeKind::NODE_MEMBER && !n.as_member().path {
                expr = n.as_data.member.object;
            } else if n.kind == NodeKind::NODE_INDEX {
                expr = n.as_data.index.object;
            } else {
                break;
            }
        }
        if self.f.node(expr).kind != NodeKind::NODE_IDENTIFIER {
            return;
        }
        let d = self.f.res(expr);
        if d.module == self.module && d.node != NODE_NONE {
            self.mut_binds.push(d.node);
        }
    }

    @always_inline
    pub(module) fn tp(self: &mut Self, k: u8, aux: u32, node: NodeId) {
        if self.tape_mute == 0 {
            self.tape.push(k as u64 << 56 | aux as u64 << 32 | node as u64);
        }
    }

    pub(module) const fn tape_splice(self: &mut Self, at: usize, from: usize) {
        let n = self.tape.len();
        if from <= at || from >= n {
            return;
        }
        self.tape_reverse(at, from);
        self.tape_reverse(from, n);
        self.tape_reverse(at, n);
    }

    const fn tape_reverse(self: &mut Self, lo: usize, hi: usize) {
        let mut i = lo;
        let mut j = hi;
        while i + 1 < j {
            j -= 1;
            self.tape.swap(i, j);
            i += 1;
        }
    }

    pub(module) fn note_unsafe(self: &mut Self, id: NodeId) {
        let sp = self.f.node(id).span;
        self.unsafe_spans.push(sp.start as u64 << 32 | sp.end as u64);
    }

    @always_inline
    pub(module) fn mark_user_move(self: &mut Self, op: ir::OperandId) {
        if op == ir::IR_NONE {
            return;
        }
        let k = self.t.operands.at(op as usize).kind;
        if k != ir::OP_MOVE && k != ir::OP_COPY {
            return;
        }
        let w = (op / 64) as usize;
        while self.body.user_moves.len() <= w {
            self.body.user_moves.push(0u64);
        }
        self.body.user_moves.set(w, self.body.user_moves[w] | 1u64 << (op & 63) as u64);
    }

    pub(package) const fn failed_on_error_type(self: &Self) bool {
        return self.err == ERR_TYPE_SLUG;
    }

    pub(module) const fn fail_at(self: &mut Self, why: str<'static>, node: NodeId) {
        if self.err.len() == 0 {
            self.err = why;
            self.err_node = node;
        }
    }

    /// Bind lowering to CTFE reader `ev`: unseen declaration checks fail lowering so evaluation retries later.
    pub(package) const fn read_for(self: &mut Self, ev: *const iri::Interp) {
        self.ev = ev;
        self.lay.ev = ev;
    }

    pub(module) fn seen_here(self: &Self, m: ModuleId, n: NodeId) bool {
        return self.ev == null || unsafe (&*self.ev).visible_node(m, n);
    }

    pub(module) fn checked_here(self: &mut Self, m: ModuleId, n: NodeId) bool {
        if self.seen_here(m, n) {
            return true;
        }
        self.fail_at(ERR_UNSEEN, NODE_NONE);
        self.need_m = m;
        self.need_n = n;
        return false;
    }

    pub(module) fn open_block(self: &mut Self) ir::BlockId {
        return self.t.add_block();
    }

    pub(module) const fn seal(self: &mut Self, t: ir::Terminator, next: ir::BlockId) {
        let b = self.cur as usize;
        if !self.t.blocks[b].sealed {
            self.t.blocks[b].stmt_start = self.run_start;
            self.t.blocks[b].stmt_len = self.t.statements.len() as u32 - self.run_start;
            self.t.blocks[b].term = t;
            self.t.blocks[b].sealed = true;
        }
        self.cur = next;
        self.run_start = self.t.statements.len() as u32;
    }

    pub(module) const fn seal_dead(self: &mut Self, b: ir::BlockId, sp: tok::Span) {
        if !self.t.blocks[b as usize].sealed {
            self.t.blocks[b as usize].stmt_start = self.t.statements.len() as u32;
            self.t.blocks[b as usize].stmt_len = 0;
            self.t.blocks[b as usize].term = ir::term0(ir::TM_UNREACHABLE, sp);
            self.t.blocks[b as usize].sealed = true;
        }
    }

    pub(module) fn stmt(self: &mut Self, s: ir::Statement) {
        self.t.statements.push(s);
    }

    pub(module) fn assign(self: &mut Self, place: ir::PlaceId, rv: ir::Rvalue, sp: tok::Span) {
        self.t.push_assign(place, rv, sp);
    }

    pub(module) fn temp(self: &mut Self, ty: TypeId, sp: tok::Span) ir::LocalId {
        return self.t.add_local(self.local_decl(ty, ir::LS_TEMP, true, sp, NODE_NONE));
    }

    pub(module) fn rv_temp(self: &mut Self, rv: ir::Rvalue, sp: tok::Span) ir::PlaceId {
        let pl = self.place_of_local(self.temp(rv.target, sp));
        self.assign(pl, rv, sp);
        if rv.kind == ir::RV_AGGREGATE && rv.c != ir::AGG_ARRAY {
            self.note_known(self.t.places.at(pl as usize).base, self.t.rvalues.len() as u32 - 1);
        }
        return pl;
    }

    pub(module) fn rv_out(self: &mut Self, dest: ir::PlaceId, rv: ir::Rvalue, sp: tok::Span) ir::OperandId {
        if dest != ir::IR_NONE && self.t.places.at(dest as usize).ty == rv.target {
            self.assign(dest, rv, sp);
            return WROTE;
        }
        return self.copy_op(self.rv_temp(rv, sp));
    }

    pub(module) fn out_place(self: &mut Self, dest: ir::PlaceId, ty: TypeId, sp: tok::Span) ir::PlaceId {
        if dest != ir::IR_NONE && self.t.places.at(dest as usize).ty == ty {
            return dest;
        }
        return self.place_of_local(self.temp(ty, sp));
    }

    pub(module) fn out_op(self: &mut Self, dest: ir::PlaceId, pl: ir::PlaceId) ir::OperandId {
        if pl == dest {
            return WROTE;
        }
        return self.copy_op(pl);
    }

    pub(module) fn place_of_local(self: &mut Self, l: ir::LocalId) ir::PlaceId {
        let ty = self.t.locals.at(l as usize).ty;
        self.t.places.push(ir::Place { base: l, proj_start: 0, proj_len: 0, ty: ty });
        return self.t.places.len() as u32 - 1;
    }

    pub(module) fn place_project(self: &mut Self, base: ir::PlaceId, pj: ir::Projection) ir::PlaceId {
        let bp = *self.t.places.at(base as usize);
        let start = self.t.projections.len() as u32;
        for i in 0..bp.proj_len {
            let p = *self.t.projections.at((bp.proj_start + i) as usize);
            self.t.projections.push(p);
        }
        self.t.projections.push(pj);
        self.t.places.push(ir::Place { base: bp.base, proj_start: start, proj_len: bp.proj_len + 1, ty: pj.ty });
        return self.t.places.len() as u32 - 1;
    }

    pub(module) fn const_op(self: &mut Self, c: ir::Constant) ir::OperandId {
        self.t.constants.push(c);
        self.t.operands.push(ir::Operand { kind: ir::OP_CONST, data: self.t.constants.len() as u32 - 1, ty: c.ty });
        return self.t.operands.len() as u32 - 1;
    }

    pub(module) fn kop(self: &mut Self, kind: u8, ty: TypeId, val: i64, sp: tok::Span) ir::OperandId {
        return self.const_op(
            ir::Constant { kind: kind, ty: ty, val: val, raw: sp, item: DefId { module: 0, node: NODE_NONE } },
        );
    }

    pub(module) fn unit_op(self: &mut Self, ty: TypeId, sp: tok::Span) ir::OperandId {
        return self.kop(ir::CK_UNIT, ty, 0, sp);
    }

    pub(module) fn copy_op(self: &mut Self, pl: ir::PlaceId) ir::OperandId {
        let ty = self.t.places.at(pl as usize).ty;
        self.t.operands.push(ir::Operand { kind: ir::OP_COPY, data: pl, ty: ty });
        return self.t.operands.len() as u32 - 1;
    }

    pub(module) const fn rv_use(self: &Self, op: ir::OperandId, ty: TypeId) ir::Rvalue {
        return ir::rv(ir::RV_USE, op, 0, 0, ty);
    }

    pub(module) fn pin_read(
        self: &mut Self,
        op: ir::OperandId,
        a: NodeId,
        args: NodeList,
        from: u32,
        target: DefId,
        pi: usize,
    ) ir::OperandId {
        if from >= args.len {
            return op;
        }
        let o = *self.t.operands.at(op as usize);
        if o.kind != ir::OP_COPY && o.kind != ir::OP_MOVE || self.borrowed_arg(target, pi, o.ty) {
            return op;
        }
        let y = *self.f.ty(o.ty);
        if y.kind == TypeKind::TYPE_REFERENCE && y.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 || self.view_kind(
            o.ty,
        ) == 2 {
            return op;
        }
        let pl = *self.t.places.at(o.data as usize);
        if pl.proj_len == 0 && self.t.locals.at(pl.base as usize).storage == ir::LS_TEMP {
            return op;
        }
        let r = self.root_binding(a);
        if r.node == NODE_NONE {
            return op;
        }
        let stat = self.decl_kind(r) == NodeKind::NODE_CONST;
        for j in from..args.len {
            let b = self.f.list(args)[j as usize];
            let w = if stat {
                self.f.node(b).kind != NodeKind::NODE_LITERAL && self.f.node(b).kind != NodeKind::NODE_IDENTIFIER
            } else {
                self.may_write(b, r, 0)
            };
            if w {
                let t = self.copy_op(self.spill(op, self.f.node(a).span));
                self.own_operand(t, a);
                return t;
            }
        }
        return op;
    }

    fn borrowed_arg(self: &mut Self, target: DefId, pi: usize, ty: TypeId) bool {
        if self.decl_kind(target) != NodeKind::NODE_FUNCTION || !self.checked_here(target.module, target.node) {
            return false;
        }
        let fa = self.p().module_ast_const(target.module);
        let ps = fa.ext(target.node).function.params;
        if pi >= ps.len as usize {
            return false;
        }
        let pk = fa.type_at(fa.type_of(fa.list(ps)[pi])).kind;
        let ok = self.f.ty(ty).kind;
        return (pk == TypeKind::TYPE_REFERENCE || pk == TypeKind::TYPE_POINTER) && ok != TypeKind::TYPE_REFERENCE && ok != TypeKind::TYPE_POINTER;
    }

    fn root_binding(self: &Self, e: NodeId) DefId {
        let mut c = e;
        for _i in 0..self.f.a().nnodes() {
            let n = self.f.node(c);
            if n.kind == NodeKind::NODE_IDENTIFIER {
                return self.f.res(c);
            }
            if n.kind == NodeKind::NODE_MEMBER && !n.as_member().path {
                c = n.as_data.member.object;
            } else if n.kind == NodeKind::NODE_UNARY && n.as_unary().op == tt::TokenType::Star {
                c = n.as_data.unary.operand;
            } else if n.kind == NodeKind::NODE_INDEX {
                c = n.as_data.index.object;
            } else {
                break;
            }
        }
        return DefId { module: 0, node: NODE_NONE };
    }

    fn may_write(self: &Self, id: NodeId, r: DefId, depth: u32) bool {
        if depth > WALK_MAX {
            return true;
        }
        let n = self.f.node(id);
        let k = n.kind;
        if k == NodeKind::NODE_LITERAL || k == NodeKind::NODE_IDENTIFIER || k == NodeKind::NODE_SIZEOF || k == NodeKind::NODE_ALIGNOF {
            return false;
        }
        if k == NodeKind::NODE_MEMBER {
            return !n.as_member().path && self.may_write(n.as_data.member.object, r, depth + 1);
        }
        if k == NodeKind::NODE_CAST {
            return self.may_write(n.as_data.cast.expression, r, depth + 1);
        }
        if k == NodeKind::NODE_INDEX {
            return self.may_write(n.as_data.index.object, r, depth + 1) || self.may_write(
                n.as_data.index.index,
                r,
                depth + 1,
            );
        }
        if k == NodeKind::NODE_UNARY {
            let u = n.as_unary();
            if u.op == tt::TokenType::Ampersand && u.qualifier == TypeQualifier::TYPE_QUAL_MUT && self.same_def(
                self.root_binding(u.operand),
                r,
            ) {
                return true;
            }
            return self.may_write(u.operand, r, depth + 1);
        }
        if k == NodeKind::NODE_BINARY {
            return self.may_write(n.as_data.binary.left, r, depth + 1) || self.may_write(
                n.as_data.binary.right,
                r,
                depth + 1,
            );
        }
        if k == NodeKind::NODE_ASSIGNMENT {
            let bd = n.as_binary();
            return self.same_def(self.root_binding(bd.left), r) || self.may_write(bd.left, r, depth + 1) || self.may_write(
                bd.right,
                r,
                depth + 1,
            );
        }
        if k != NodeKind::NODE_CALL {
            return true;
        }
        let cd = n.as_data.call;
        let cn = self.f.node(cd.callee);
        if cn.kind == NodeKind::NODE_MEMBER && !cn.as_member().path {
            let obj = cn.as_data.member.object;
            if self.same_def(self.root_binding(obj), r) && !self.shared_receiver(id) || self.may_write(
                obj,
                r,
                depth + 1,
            ) {
                return true;
            }
        } else if cn.kind != NodeKind::NODE_IDENTIFIER && cn.kind != NodeKind::NODE_MEMBER && cn.kind != NodeKind::NODE_GENERIC_SPECIALIZATION {
            if self.may_write(cd.callee, r, depth + 1) {
                return true;
            }
        }
        for i in 0..cd.args.len {
            let b = self.f.list(cd.args)[i as usize];
            if self.same_def(self.root_binding(b), r) || self.may_write(b, r, depth + 1) {
                return true;
            }
        }
        return false;
    }

    fn shared_receiver(self: &Self, id: NodeId) bool {
        switch self.f.call_info(id) {
            Some(v) => {
                let t = DefId { module: ci_module(v), node: ci_decl(v) };
                if (v & 0xFFu64) == 0 || self.decl_kind(t) != NodeKind::NODE_FUNCTION {
                    return false;
                }
                let fa = self.p().module_ast_const(t.module);
                let ps = fa.ext(t.node).function.params;
                if ps.len == 0 {
                    return false;
                }
                let pt = fa.at_const(fa.list(ps)[0]).as_data.parameter.ty;
                return pt != NODE_NONE && fa.at_const(pt).kind == NodeKind::NODE_REFERENCE_TYPE && fa.at_const(pt).as_indirect_type().qualifier != TypeQualifier::TYPE_QUAL_MUT;
            },
            None => {
                return false;
            },
        }
    }

    const fn same_def(self: &Self, a: DefId, b: DefId) bool {
        return a.node != NODE_NONE && a.node == b.node && a.module == b.module;
    }

    pub(module) fn spill(self: &mut Self, op: ir::OperandId, sp: tok::Span) ir::PlaceId {
        let ty = self.t.operands.at(op as usize).ty;
        return self.rv_temp(self.rv_use(op, ty), sp);
    }

    pub(module) fn own_temp(self: &mut Self, op: ir::OperandId, key: NodeId) bool {
        let o = *self.t.operands.at(op as usize);
        if o.kind != ir::OP_COPY && o.kind != ir::OP_MOVE {
            return false;
        }
        let pl = *self.t.places.at(o.data as usize);
        let mut ld = *self.t.locals.at(pl.base as usize);
        if pl.proj_len != 0 || ld.storage != ir::LS_TEMP || !self.unregistered(&ld) {
            return false;
        }
        ld.decl = key;
        self.t.locals.set(pl.base as usize, ld);
        let d = self.ext.depth as usize;
        if self.ext_on(key) && d < self.scope_local_marks.len() {
            self.scope_locals.insert(self.scope_local_marks[d], pl.base);
            for i in d..self.scope_local_marks.len() {
                self.scope_local_marks.set(i, self.scope_local_marks[i] + 1);
            }
        } else {
            self.scope_locals.push(pl.base);
        }
        return true;
    }

    pub(module) const fn unregistered(self: &Self, ld: &ir::LocalDecl) bool {
        return ld.decl == NODE_NONE || ld.decl == self.body.owner.node;
    }

    pub(module) const fn ext_on(self: &Self, id: NodeId) bool {
        return id != NODE_NONE && (id == self.ext.arm || id == self.ext.val || id == self.ext.rf);
    }

    pub(module) const fn ext_depth_for(self: &Self, id: NodeId) u32 {
        if self.ext_on(id) {
            return self.ext.depth;
        }
        return self.scope_local_marks.len() as u32;
    }

    pub(module) fn own_operand(self: &mut Self, op: ir::OperandId, key: NodeId) {
        let k = self.f.ty(self.t.operands.at(op as usize).ty).kind;
        if k != TypeKind::TYPE_BUILTIN && k != TypeKind::TYPE_POINTER && k != TypeKind::TYPE_REFERENCE {
            let _ = self.own_temp(op, key);
        }
    }

    pub(module) fn scope_enter(self: &mut Self) {
        self.scope_defers.push(self.defers.len());
        self.scope_local_marks.push(self.scope_locals.len());
    }

    pub(module) fn scope_exit(self: &mut Self) {
        let base = self.scope_defers[self.scope_defers.len() - 1];
        let _ = self.scope_defers.pop();
        self.emit_defers_mode(base, 1);
        while self.defers.len() > base {
            let _ = self.defers.pop();
        }
        let lbase = self.scope_local_marks[self.scope_local_marks.len() - 1];
        let _ = self.scope_local_marks.pop();
        self.emit_deads_down_to(lbase);
        while self.scope_locals.len() > lbase {
            let _ = self.scope_locals.pop();
        }
    }

    pub(module) fn user_local_live(self: &mut Self, l: ir::LocalId, sp: tok::Span) {
        self.stmt(ir::Statement { kind: ir::ST_STORAGE_LIVE, place: ir::IR_NONE, rvalue: ir::IR_NONE, a: l, span: sp });
        self.scope_locals.push(l);
    }

    pub(module) fn emit_deads_down_to(self: &mut Self, base: usize) {
        let mut i = self.scope_locals.len();
        while i > base {
            i -= 1;
            let l = self.scope_locals[i];
            let sp = self.t.locals.at(l as usize).span;
            self.stmt(
                ir::Statement { kind: ir::ST_STORAGE_DEAD, place: ir::IR_NONE, rvalue: ir::IR_NONE, a: l, span: sp },
            );
        }
    }

    const fn has_cond_defer(self: &Self, base: usize) bool {
        let mut i = self.defers.len();
        while i > base {
            i -= 1;
            let d = self.defers[i];
            if (d & DEFER_TAIL) == 0 && self.f.node(d).as_data.single.mode != DEFER_ALWAYS {
                return true;
            }
        }
        return false;
    }

    pub(module) fn emit_defers_mode(self: &mut Self, base: usize, exit_kind: u8) {
        let mut i = self.defers.len();
        while i > base {
            i -= 1;
            let d = self.defers[i];
            if (d & DEFER_TAIL) != 0 {
                self.emit_tail_drop(self.tail_drops[(d & ~DEFER_TAIL) as usize]);
                continue;
            }
            let dm = self.f.node(d).as_data.single.mode;
            if exit_kind == 1 && dm == DEFER_ERR {
                continue;
            }
            if exit_kind == 2 && dm == DEFER_OK {
                continue;
            }
            self.tp(ir::TP_MARK_PUSH, 0, d);
            self.in_defer += 1;
            self.lower_stmt(self.f.node(d).as_data.single.value);
            self.in_defer -= 1;
            self.tp(ir::TP_MARK_POP, 0, d);
        }
    }

    pub(module) fn emit_defers_for_return(self: &mut Self, sp: tok::Span) {
        if !self.has_cond_defer(0) || self.body.returns != 1 {
            self.emit_defers_mode(0, 1);
            return;
        }
        let rty = self.t.locals.at(0).ty;
        let mut err_ord: i64 = -1;
        let err_vd = self.carrier_variant(rty, "Err", "None", &mut err_ord);
        if err_vd.node == NODE_NONE {
            self.emit_defers_mode(0, 1);
            return;
        }
        let mut dummy_pl = ir::IR_NONE;
        let is_err = self.variant_test(self.place_of_local(0), err_vd, sp, &mut dummy_pl);
        if is_err == ir::IR_NONE {
            self.emit_defers_mode(0, 1);
            return;
        }
        let err_b = self.open_block();
        let ok_b = self.open_block();
        let done_b = self.open_block();
        self.branch_bool(is_err, err_b, ok_b, sp);
        self.emit_defers_mode(0, 2);
        self.seal(ir::goto_term(done_b, sp), ok_b);
        self.emit_defers_mode(0, 1);
        self.seal(ir::goto_term(done_b, sp), done_b);
    }

    fn emit_tail_drop(self: &mut Self, td: TailDrop) {
        let sp = td.span;
        let ut = Ast::builtin(BuiltinType::BT_USIZE);
        let jpl = self.place_of_local(self.temp(ut, sp));
        let one = self.kop(ir::CK_INT, ut, 1, sp);
        self.assign(jpl, ir::rv(ir::RV_BINARY, self.copy_op(td.idx), one, tt::TokenType::Plus as u8, ut), sp);
        let head = self.open_block();
        let body_b = self.open_block();
        let done = self.open_block();
        self.seal(ir::goto_term(head, sp), head);
        let cop = self.bool_bin(self.copy_op(jpl), self.copy_op(td.len), tt::TokenType::LessThan, sp);
        self.branch_bool(cop, body_b, done, sp);
        let mut tm = ir::term0(ir::TM_DROP, sp);
        tm.a = self.place_project(
            td.arr,
            ir::Projection { kind: ir::PJ_INDEX_OP, data: self.copy_op(jpl), sub: 0, ty: td.elem },
        );
        let cont = self.open_block();
        tm.t0 = cont;
        self.seal(tm, cont);
        let one2 = self.kop(ir::CK_INT, ut, 1, sp);
        self.assign(jpl, ir::rv(ir::RV_BINARY, self.copy_op(jpl), one2, tt::TokenType::Plus as u8, ut), sp);
        self.seal(ir::goto_term(head, sp), done);
    }

    pub(module) const fn local_decl(
        self: &Self,
        ty: TypeId,
        storage: u8,
        is_mutable: bool,
        span: tok::Span,
        decl: NodeId,
    ) ir::LocalDecl {
        let mut name = tok::Span::empty();
        let mut dkind = ir::LK_NONE;
        if decl != NODE_NONE {
            let n = self.f.node(decl);
            name = self.f.a().decl_name_span(decl);
            if n.kind == NodeKind::NODE_LET {
                dkind = ir::LK_LET;
            } else if n.kind == NodeKind::NODE_FOR || n.kind == NodeKind::NODE_INLINE_FOR {
                dkind = ir::LK_FOR;
            } else if n.kind == NodeKind::NODE_PATTERN_NAME {
                dkind = ir::LK_PATTERN;
            }
        }
        let mut off: u16 = 0;
        let mut len: u16 = 0;
        if name.end > name.start && name.start >= span.start && name.start - span.start < 65536 && name.end - name.start < 65536 {
            off = (name.start - span.start) as u16;
            len = (name.end - name.start) as u16;
        }
        return ir::LocalDecl {
            ty: ty,
            storage: storage,
            is_mutable: is_mutable,
            dkind: dkind,
            span: span,
            decl: decl,
            name_off: off,
            name_len: len,
            item: DefId { module: 0, node: NODE_NONE },
        };
    }

    pub(module) fn bind(self: &mut Self, decl: NodeId, l: ir::LocalId) {
        self.binds.push(Binding { decl: decl, local: l });
        self.bind_ix.insert(decl, l);
    }

    pub(module) fn local_of(self: &Self, decl: NodeId) ir::LocalId {
        return switch self.bind_ix.get(&decl) {
            Some(l) => *l,
            None => ir::IR_NONE,
        };
    }

    pub(module) fn item_local(self: &mut Self, d: DefId, ty: TypeId, sp: tok::Span) ir::LocalId {
        let key = d.module as u64 << 32 | d.node as u64;
        let hit = switch self.item_ix.get(&key) {
            Some(l) => *l,
            None => ir::IR_NONE,
        };
        if hit != ir::IR_NONE {
            return hit;
        }
        let mut lty = ty;
        if self.decl_kind(d) == NodeKind::NODE_CONST && ty != TYPE_NONE && self.f.ty(ty).kind != TypeKind::TYPE_ARRAY && self.seen_here(
            d.module,
            d.node,
        ) {
            let dt = self.p().module_ast_const(d.module).type_of(d.node);
            if dt != TYPE_NONE {
                let rt = self.reintern_ty(d.module, dt);
                if self.f.ty(rt).kind == TypeKind::TYPE_ARRAY {
                    lty = rt;
                }
            }
        }
        let mut ld = ir::LocalDecl::anon(lty, ir::LS_STATIC_REF, sp);
        ld.item = d;
        let l = self.t.add_local(ld);
        self.item_keys.push(key);
        self.item_ix.insert(key, l);
        return l;
    }
}

pub(module) const fn compound_base_op(op: tt::TokenType) u32 {
    if op == tt::TokenType::PlusEqual {
        return tt::TokenType::Plus as u32;
    }
    if op == tt::TokenType::MinusEqual {
        return tt::TokenType::Minus as u32;
    }
    if op == tt::TokenType::StarEqual {
        return tt::TokenType::Star as u32;
    }
    if op == tt::TokenType::SlashEqual {
        return tt::TokenType::Slash as u32;
    }
    if op == tt::TokenType::PercentEqual {
        return tt::TokenType::Percent as u32;
    }
    if op == tt::TokenType::AmpersandEqual {
        return tt::TokenType::Ampersand as u32;
    }
    if op == tt::TokenType::PipeEqual {
        return tt::TokenType::Pipe as u32;
    }
    if op == tt::TokenType::CaretEqual {
        return tt::TokenType::Caret as u32;
    }
    if op == tt::TokenType::LeftShiftEqual {
        return tt::TokenType::LeftShift as u32;
    }
    if op == tt::TokenType::RightShiftEqual {
        return tt::TokenType::RightShift as u32;
    }
    return op as u32;
}

pub(module) const fn concrete_kind(k: TypeKind) bool {
    return k != TypeKind::TYPE_GENERIC && k != TypeKind::TYPE_ASSOC && k != TypeKind::TYPE_CONST_EXPR && k != TypeKind::TYPE_FIELD_PROJECTION && k != TypeKind::TYPE_CONST && k != TypeKind::TYPE_ERROR;
}

fn remap_kept(p: &loader::Package, lw: &mut KeptBody, spill: *mut irp::SpillFile, raw: &mut Vector<u8>) {
    let m = lw.module as usize;
    if m < p.pub_map.len() && p.pub_map.at(m).len() != 0 {
        let b = lw.ensure_unpacked(spill, raw);
        b.remap_types(p.pub_map.at(m));
        lw.repack_or_spill(spill, raw);
    }
}
