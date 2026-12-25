// Post-inline Core IR heap-to-stack conversion: promotes non-escaping local fixed-size heap structs
// (`Box<T, Global>`) and proven upper-bounded dynamic containers (`Vector<T, Global>`, `String<Global>`)
// to private stack storage, eliding heap allocation and deallocation for both `--emit-c` and native LIR.
//
// Reuses `ir::facts::Facts` (CFG, dominators, natural loops, interval solver), `CoreBody.ranges` /
// `entry_ranges` / `entry_field_ranges`, `ir::capture::CaptureStore` (`pkg.cap_store`), `ir::layout::Svc`,
// and `borrowck::facts::Owner` (destructibility). Every loop and table is strictly bounded.
import ast::ast as *;
import borrowck::facts as bfx;
import ir::capture as cap;
import ir::core as ir;
import ir::facts as fx;
import ir::layout as lay;
import ir::lower as irl;
import lexer::token as tok;
import lexer::token_type as tt;
import module::loader as loader;

const H2S_CORE_MAX_ONE: u64 = 256;
const H2S_CORE_MAX_TOTAL: u64 = 1024;
const MAX_BLOCKS: usize = 2048;
const MAX_CANDS: usize = 16;
const MAX_LOOPS: usize = 32;
const MAX_DERIVE_ROUNDS: u32 = 4;
const MAX_PUSH_SITES: usize = 64;

const CK_NONE: u8 = 0;
const CK_BOX: u8 = 1;
const CK_VEC: u8 = 2;
const CK_STR: u8 = 3;

const FP_NONE: u8 = 0;
const FP_LEN: u8 = 1;
const FP_CAP: u8 = 2;
const FP_PTR: u8 = 3;
const FP_DEREF_VAL: u8 = 4;

// One candidate local's collected metadata before rewrite.
@derive(Copy)
struct Cand {
    local: u32,
    kind: u8,
    elem_ty: TypeId,
    alloc_ty: TypeId,
    elem_sz: u64,
    max_cap: u64,
    observes_cap: bool,
    ok: bool,
    has_init: bool,
    has_drop: bool,
}

// One recognized constructor site (call or inlined empty aggregate).
@derive(Copy)
struct InitSite {
    blk: u32,
    stmt_idx: u32, // IR_NONE for TM_CALL constructor; statement index in block for inlined empty agg
    has_alloc: bool, // true for *_in constructors
    val_op: u32, // Box::new / Box::new_in value operand
    alloc_op: u32, // *_in allocator operand
}

// One drop or explicit free site.
@derive(Copy)
struct DropSite {
    blk: u32,
    is_call: bool, // true = TM_CALL free(&mut l), false = TM_DROP(l)
}

// One growing container operation (`push`, `push_byte`, `push_char`, `push_str`, `extend_from_slice`, `reserve*`).
@derive(Copy)
struct GrowSite {
    blk: u32,
    delta: u64, // upper bound on elements added per execution (0 for reserve)
    reserve: u64, // upper bound on `additional` for reserve/reserve_exact (0 otherwise)
    len_cap: u64, // dominating `l.len() < C` guard cap (u64::MAX = none)
}

/// Pooled per-worker Core IR heap-to-stack conversion state (lives in `DropCtx`).
pub(package) struct H2s {
    pub(package) fx: fx::Facts,
    pub(package) lay: lay::Svc,
    defs_pkg: *const loader::Package,
    def_box: DefId,
    def_vec: DefId,
    def_str: DefId,
    def_global: DefId,
    def_vec_clear: DefId,
    def_str_large: DefId,
    def_str_repr: DefId,
    box_ptr_fid: NodeId,
    vec_ptr_fid: NodeId,
    vec_len_fid: NodeId,
    vec_cap_fid: NodeId,
    str_repr_fid: NodeId,
    str_large_fid: NodeId,
    str_small_fid: NodeId,
    str_large_ptr_fid: NodeId,
    str_large_len_fid: NodeId,
    str_large_cap_fid: NodeId,
    str_small_len_fid: NodeId,
    // Reused per-body scratch tables.
    loop_hdrs: Vector<u32>,
    loop_trips: Vector<u64>,
    blk_loop_mask: Vector<u32>,
    blk_loop_over: Vector<bool>,
    vis: Vector<bool>,
    work: Vector<u32>,
    role: Vector<u8>, // 0 = unrelated, 1 = self, 2 = &l, 3 = &mut l, 4 = derived ref/ptr/view
    ref_uses: Vector<u32>, // use count for role 3 (`&mut l`) locals
    inits: Vector<InitSite>,
    drops: Vector<DropSite>,
    grows: Vector<GrowSite>,
    resets: Vector<u32>, // blocks containing clear() / truncate(0)
    // Length-getter local bindings: local -> container local (IR_NONE if not `l.len()`),
    // and target block immediately following the `l.len()` call (for freshness verification).
    len_of: Vector<u32>,
    len_blk: Vector<u32>,
}

const fn none_def() DefId {
    return DefId { module: 0, node: NODE_NONE };
}

const fn hit_def(h: loader::LookupHit) DefId {
    return DefId { module: h.mid, node: h.node };
}

const fn same_def(a: DefId, b: DefId) bool {
    return a.node != NODE_NONE && a.node == b.node && a.module == b.module;
}

fn fill_vec<T: Copy>(v: &mut Vector<T>, n: usize, val: T) {
    v.truncate(0);
    v.reserve(n);
    for _ in 0..n {
        v.push(val);
    }
}

const fn cap_safe(pkg: &loader::Package, tm: &ir::Terminator, ai: u32) bool {
    let cs = pkg.cap_store;
    if cs == null {
        return false;
    }
    let st = unsafe &*(cs as *const cap::CaptureStore);
    return st.keeps_none(pkg, tm, ai) && st.returns_none(pkg, tm, ai);
}

extend H2s {
    pub(package) fn new(pkg: *const loader::Package) H2s {
        return H2s {
            fx: fx::Facts::new(false),
            lay: lay::Svc::new(pkg),
            defs_pkg: null,
            def_box: none_def(),
            def_vec: none_def(),
            def_str: none_def(),
            def_global: none_def(),
            def_vec_clear: none_def(),
            def_str_large: none_def(),
            def_str_repr: none_def(),
            box_ptr_fid: NODE_NONE,
            vec_ptr_fid: NODE_NONE,
            vec_len_fid: NODE_NONE,
            vec_cap_fid: NODE_NONE,
            str_repr_fid: NODE_NONE,
            str_large_fid: NODE_NONE,
            str_small_fid: NODE_NONE,
            str_large_ptr_fid: NODE_NONE,
            str_large_len_fid: NODE_NONE,
            str_large_cap_fid: NODE_NONE,
            str_small_len_fid: NODE_NONE,
            loop_hdrs: Vector::<u32>::new(),
            loop_trips: Vector::<u64>::new(),
            blk_loop_mask: Vector::<u32>::new(),
            blk_loop_over: Vector::<bool>::new(),
            vis: Vector::<bool>::new(),
            work: Vector::<u32>::new(),
            role: Vector::<u8>::new(),
            ref_uses: Vector::<u32>::new(),
            inits: Vector::<InitSite>::new(),
            drops: Vector::<DropSite>::new(),
            grows: Vector::<GrowSite>::new(),
            resets: Vector::<u32>::new(),
            len_of: Vector::<u32>::new(),
            len_blk: Vector::<u32>::new(),
        };
    }

    fn init_defs(self: &mut Self, pkg: &loader::Package) {
        let pp = pkg as *const loader::Package;
        if self.defs_pkg == pp {
            return;
        }
        self.defs_pkg = pp;
        self.lay.pkg = pp;
        self.def_box = hit_def(pkg.prelude_lookup("Box", true));
        self.def_vec = hit_def(pkg.prelude_lookup("Vector", true));
        self.def_str = hit_def(pkg.prelude_lookup("String", true));
        self.def_global = hit_def(pkg.prelude_lookup("Global", true));
        self.def_vec_clear = none_def();
        self.def_str_large = none_def();
        self.def_str_repr = none_def();
        self.box_ptr_fid = NODE_NONE;
        self.vec_ptr_fid = NODE_NONE;
        self.vec_len_fid = NODE_NONE;
        self.vec_cap_fid = NODE_NONE;
        self.str_repr_fid = NODE_NONE;
        self.str_large_fid = NODE_NONE;
        self.str_small_fid = NODE_NONE;
        self.str_large_ptr_fid = NODE_NONE;
        self.str_large_len_fid = NODE_NONE;
        self.str_large_cap_fid = NODE_NONE;
        self.str_small_len_fid = NODE_NONE;

        // Locate `Box.ptr` field in `std::box`.
        if self.def_box.node != NODE_NONE {
            let bm = self.def_box.module;
            let ba = pkg.module_ast_const(bm);
            let bsrc = pkg.modules.at(bm as usize).source.as_str();
            let bagg = unsafe ba.ext(self.def_box.node).aggregate;
            for i in 0..bagg.members.len {
                let fid = ba.list(bagg.members)[i as usize];
                if ba.at_const(fid).kind == NodeKind::NODE_FIELD {
                    let ns = ba.at_const(ba.at_const(fid).as_data.field.name).as_data.name.text;
                    if bsrc.slice(ns.start as usize, ns.end as usize) == "ptr" {
                        self.box_ptr_fid = fid;
                        break;
                    }
                }
            }
        }

        // Locate `Vector::clear` and `Vector.{ptr, len, cap}` fields in `std::vector`.
        if self.def_vec.node != NODE_NONE {
            let vm = self.def_vec.module;
            let va = pkg.module_ast_const(vm);
            let vsrc = pkg.modules.at(vm as usize).source.as_str();
            let vagg = unsafe va.ext(self.def_vec.node).aggregate;
            for i in 0..vagg.members.len {
                let fid = va.list(vagg.members)[i as usize];
                if va.at_const(fid).kind == NodeKind::NODE_FIELD {
                    let ns = va.at_const(va.at_const(fid).as_data.field.name).as_data.name.text;
                    let fnm = vsrc.slice(ns.start as usize, ns.end as usize);
                    if fnm == "ptr" {
                        self.vec_ptr_fid = fid;
                    } else if fnm == "len" {
                        self.vec_len_fid = fid;
                    } else if fnm == "cap" {
                        self.vec_cap_fid = fid;
                    }
                }
            }
            let n = va.nodes.len() as u32;
            for nid in 1..n {
                let nd = va.at_const(nid);
                if nd.kind != NodeKind::NODE_FUNCTION {
                    continue;
                }
                let f = va.ext(nid).function;
                if f.params.len != 1 {
                    continue;
                }
                let ns = va.at_const(f.name).as_data.name.text;
                if vsrc.slice(ns.start as usize, ns.end as usize) != "clear" {
                    continue;
                }
                let cont = va.container_of(nid);
                if cont != NODE_NONE && va.at_const(cont).kind == NodeKind::NODE_EXTEND {
                    let ex = unsafe va.ext(cont).extend_def;
                    // Match inherent `extend<T, A: Allocator> Vector<T, A>` (no interface conformance).
                    if ex.interface_type == NODE_NONE && ex.target_type != NODE_NONE {
                        let td = va.resolution_def(ex.target_type);
                        let mut matches = td.node != NODE_NONE && td.module == vm && td.node == self.def_vec.node;
                        if !matches {
                            let tt0 = va.type_of(ex.target_type);
                            if tt0 != TYPE_NONE && va.type_at(tt0).kind == TypeKind::TYPE_INSTANCE {
                                let it = *va.instance(va.type_at(tt0).as_data.inst);
                                matches = it.module == vm && it.decl == self.def_vec.node;
                            }
                        }
                        if matches {
                            self.def_vec_clear = DefId { module: vm, node: nid };
                            break;
                        }
                    }
                }
            }
        }

        // Locate `StringLarge`, `StringRepr`, and their fields in `std::string`.
        if self.def_str.node != NODE_NONE {
            let sm = self.def_str.module;
            let sa = pkg.module_ast_const(sm);
            let ssrc = pkg.modules.at(sm as usize).source.as_str();
            let sagg = unsafe sa.ext(self.def_str.node).aggregate;
            for i in 0..sagg.members.len {
                let fid = sa.list(sagg.members)[i as usize];
                if sa.at_const(fid).kind == NodeKind::NODE_FIELD {
                    let ns = sa.at_const(sa.at_const(fid).as_data.field.name).as_data.name.text;
                    if ssrc.slice(ns.start as usize, ns.end as usize) == "repr" {
                        self.str_repr_fid = fid;
                        break;
                    }
                }
            }
            let n = sa.nodes.len() as u32;
            for nid in 1..n {
                let nd = sa.at_const(nid);
                if nd.kind != NodeKind::NODE_STRUCT {
                    continue;
                }
                let agg = unsafe sa.ext(nid).aggregate;
                let ns = sa.at_const(agg.name).as_data.name.text;
                let nm = ssrc.slice(ns.start as usize, ns.end as usize);
                if nm == "StringLarge" {
                    self.def_str_large = DefId { module: sm, node: nid };
                    for i in 0..agg.members.len {
                        let fid = sa.list(agg.members)[i as usize];
                        if sa.at_const(fid).kind == NodeKind::NODE_FIELD {
                            let fns = sa.at_const(sa.at_const(fid).as_data.field.name).as_data.name.text;
                            let fnm = ssrc.slice(fns.start as usize, fns.end as usize);
                            if fnm == "ptr" {
                                self.str_large_ptr_fid = fid;
                            } else if fnm == "len" {
                                self.str_large_len_fid = fid;
                            } else if fnm == "cap" {
                                self.str_large_cap_fid = fid;
                            }
                        }
                    }
                } else if nm == "StringSmall" {
                    for i in 0..agg.members.len {
                        let fid = sa.list(agg.members)[i as usize];
                        if sa.at_const(fid).kind == NodeKind::NODE_FIELD {
                            let fns = sa.at_const(sa.at_const(fid).as_data.field.name).as_data.name.text;
                            if ssrc.slice(fns.start as usize, fns.end as usize) == "len" {
                                self.str_small_len_fid = fid;
                                break;
                            }
                        }
                    }
                } else if nm == "StringRepr" {
                    self.def_str_repr = DefId { module: sm, node: nid };
                    for i in 0..agg.members.len {
                        let fid = sa.list(agg.members)[i as usize];
                        if sa.at_const(fid).kind == NodeKind::NODE_FIELD {
                            let fns = sa.at_const(sa.at_const(fid).as_data.field.name).as_data.name.text;
                            let fnm = ssrc.slice(fns.start as usize, fns.end as usize);
                            if fnm == "large" {
                                self.str_large_fid = fid;
                            } else if fnm == "small" {
                                self.str_small_fid = fid;
                            }
                        }
                    }
                }
            }
        }
    }

    // Whether `ty` in module `mid` is the `Global` allocator struct.
    fn is_global_ty(self: &Self, pkg: &loader::Package, mid: ModuleId, ty: TypeId) bool {
        if ty == TYPE_NONE || self.def_global.node == NODE_NONE {
            return false;
        }
        let a = pkg.module_ast_const(mid);
        let y = *a.type_at(ty);
        return y.kind == TypeKind::TYPE_STRUCT && y.module == self.def_global.module && y.as_data.decl == self.def_global.node;
    }

    // Classify local type `ty` in `b.module`: returns `(CK_*, elem_ty, alloc_ty)`.
    fn classify_local(self: &Self, pkg: &loader::Package, mid: ModuleId, ty: TypeId) (u8, TypeId, TypeId) {
        if ty == TYPE_NONE {
            return (CK_NONE, TYPE_NONE, TYPE_NONE);
        }
        let a = pkg.module_ast_const(mid);
        let y = *a.type_at(ty);
        if y.kind != TypeKind::TYPE_INSTANCE || !y.concrete {
            return (CK_NONE, TYPE_NONE, TYPE_NONE);
        }
        let it = *a.instance(y.as_data.inst);
        let d = DefId { module: it.module, node: it.decl };
        if same_def(d, self.def_box) && it.n == 2 && self.is_global_ty(pkg, mid, it.args[1]) {
            return (CK_BOX, it.args[0], it.args[1]);
        }
        if same_def(d, self.def_vec) && it.n == 2 && self.is_global_ty(pkg, mid, it.args[1]) {
            return (CK_VEC, it.args[0], it.args[1]);
        }
        if same_def(d, self.def_str) && it.n == 1 && self.is_global_ty(pkg, mid, it.args[0]) {
            return (CK_STR, TYPE_NONE, it.args[0]);
        }
        return (CK_NONE, TYPE_NONE, TYPE_NONE);
    }

    // Name of function `callee`, and whether it belongs to the module of `CK_*`.
    fn callee_method(self: &Self, pkg: &loader::Package, callee: DefId, kind: u8) str<'static> {
        if callee.node == NODE_NONE {
            return "";
        }
        let expect_mod = if kind == CK_BOX {
            self.def_box.module
        } else if kind == CK_VEC {
            self.def_vec.module
        } else if kind == CK_STR {
            self.def_str.module
        } else {
            return "";
        };
        if callee.module != expect_mod {
            return "";
        }
        let a = pkg.module_ast_const(callee.module);
        if a.at_const(callee.node).kind != NodeKind::NODE_FUNCTION {
            return "";
        }
        let cont = a.container_of(callee.node);
        if cont == NODE_NONE || a.at_const(cont).kind != NodeKind::NODE_EXTEND {
            return "";
        }
        let ex = unsafe a.ext(cont).extend_def;
        if ex.target_type == NODE_NONE {
            return "";
        }
        let expect_def = if kind == CK_BOX {
            self.def_box
        } else if kind == CK_VEC {
            self.def_vec
        } else {
            self.def_str
        };
        let td = a.resolution_def(ex.target_type);
        let mut matches = td.node != NODE_NONE && td.module == expect_def.module && td.node == expect_def.node;
        if !matches {
            let tt0 = a.type_of(ex.target_type);
            if tt0 != TYPE_NONE && a.type_at(tt0).kind == TypeKind::TYPE_INSTANCE {
                let it = *a.instance(a.type_at(tt0).as_data.inst);
                matches = it.module == expect_def.module && it.decl == expect_def.node;
            }
        }
        if !matches {
            return "";
        }
        let fn_name = a.ext(callee.node).function.name;
        let ns = a.at_const(fn_name).as_data.name.text;
        let src = pkg.modules.at(callee.module as usize).source.as_str();
        return method_tag(src.slice(ns.start as usize, ns.end as usize));
    }

    // Check if block `a` dominates block `b` using `self.fx` dominator pre/post numbers.
    const fn dominates(self: &Self, a: u32, b: u32) bool {
        if !self.fx.dom_ok || a as usize >= self.fx.dpre.len() || b as usize >= self.fx.dpre.len() {
            return false;
        }
        return self.fx.dpre[a as usize] <= self.fx.dpre[b as usize] && self.fx.dpost[b as usize] <= self.fx.dpost[a as usize];
    }

    // Build natural loop headers, per-block loop masks, and proved max trip counts.
    fn build_loops(self: &mut Self, b: &ir::CoreBody, pkg: &loader::Package) {
        let nb = b.blocks_len();
        self.loop_hdrs.truncate(0);
        self.loop_trips.truncate(0);
        fill_vec(&mut self.blk_loop_mask, nb, 0u32);
        fill_vec(&mut self.blk_loop_over, nb, false);
        if self.fx.backs.len() == 0 {
            return;
        }
        for e in 0..self.fx.backs.len() {
            let hdr = self.fx.backs[e] as u32;
            let mut dup = false;
            for j in 0..self.loop_hdrs.len() {
                if self.loop_hdrs[j] == hdr {
                    dup = true;
                    break;
                }
            }
            if !dup {
                self.loop_hdrs.push(hdr);
            }
        }
        self.loop_hdrs.sort();
        let nl = self.loop_hdrs.len();
        for li in 0..nl {
            let hdr = self.loop_hdrs[li];
            self.fx.loop_scan(hdr);
            for k in 0..self.fx.lblocks.len() {
                let bk = self.fx.lblocks[k] as usize;
                if bk < nb {
                    if li < MAX_LOOPS {
                        self.blk_loop_mask.set(bk, self.blk_loop_mask[bk] | 1u32 << li as u32);
                    } else {
                        self.blk_loop_over.set(bk, true);
                    }
                }
            }
            if li < MAX_LOOPS {
                let tr = self.prove_loop_trips(b, pkg, hdr);
                self.loop_trips.push(tr);
            }
        }
    }

    // Proved non-negative upper bound for integer constant `cid`, or `u64::MAX`.
    fn const_u64(pkg: &loader::Package, b: &ir::CoreBody, cid: u32) u64 {
        let c = b.constant(cid);
        if c.kind != ir::CK_INT {
            return u64::MAX;
        }
        let m = if c.item.node != NODE_NONE {
            c.item.module
        } else {
            b.module
        };
        let mut v: i64 = 0;
        if !c.int_value(&pkg.modules.at(m as usize).source, &mut v) {
            return u64::MAX;
        }
        let a = pkg.module_ast_const(b.module);
        let y = *a.type_at(c.ty);
        if y.kind == TypeKind::TYPE_BUILTIN && !bt_is_unsigned(unsafe y.as_data.builtin) && v < 0 {
            return u64::MAX;
        }
        return v as u64;
    }

    // Proved unsigned upper bound for local `l` from `b.entry_ranges`, or `u64::MAX`.
    const fn entry_range_ub(b: &ir::CoreBody, l: u32) u64 {
        let mut best = u64::MAX;
        let mut k: usize = 0;
        while k + 2 < b.entry_ranges.len() {
            let hdr = b.entry_ranges[k];
            if (hdr >> 1) as u32 == l {
                let sg = (hdr & 1) != 0;
                let lo = b.entry_ranges[k + 1];
                let hi = b.entry_ranges[k + 2];
                if !sg || lo as i64 >= 0 && hi as i64 >= 0 {
                    if hi < best {
                        best = hi;
                    }
                }
            }
            k += 3;
        }
        return best;
    }

    // Proved unsigned upper bound for a place `pl` matching `b.entry_field_ranges`, or `u64::MAX`.
    const fn entry_field_ub(b: &ir::CoreBody, pl: u32) u64 {
        if b.entry_field_ranges.len() == 0 {
            return u64::MAX;
        }
        let p = b.place(pl);
        let mut best = u64::MAX;
        let mut k: usize = 0;
        while k + 2 < b.entry_field_ranges.len() {
            let hdr = b.entry_field_ranges[k];
            let fpl = (hdr >> 1) as u32;
            if fpl < b.places_len() as u32 && same_place_struct(b, pl, fpl) {
                let sg = (hdr & 1) != 0;
                let lo = b.entry_field_ranges[k + 1];
                let hi = b.entry_field_ranges[k + 2];
                if !sg || lo as i64 >= 0 && hi as i64 >= 0 {
                    if hi < best {
                        best = hi;
                    }
                }
            }
            k += 3;
        }
        let _ = p;
        return best;
    }

    // Check dominating `TM_SWITCH` branch guards on local `l` along the dominator chain ending at `at_blk`.
    fn dom_branch_ub(self: &Self, b: &ir::CoreBody, pkg: &loader::Package, l: u32, at_blk: u32) u64 {
        let mut best = u64::MAX;
        let mut cur = at_blk;
        let mut steps: u32 = 0;
        while steps < 64 && cur != ir::IR_NONE && cur as usize < self.fx.idom.len() {
            let id = self.fx.idom[cur as usize];
            if id == ir::IR_NONE || id == cur {
                break;
            }
            let it = b.block(id).term;
            if it.kind == ir::TM_SWITCH && it.sw_len == 1 {
                let pair = b.switch_pair(it.sw_start as usize);
                let cval = (pair >> 32) as u32;
                let ctgt = pair as u32;
                let otgt = it.t0;
                // Check which arm exclusively leads to `cur` (must be single-predecessor target so no
                // alternate fallthrough edge can bypass the branch condition).
                let takes_case = ctgt != otgt && ctgt as usize < self.fx.npred.len() && self.fx.npred[ctgt as usize] == 1 && self.dominates(
                    ctgt,
                    cur,
                );
                let takes_else = ctgt != otgt && otgt as usize < self.fx.npred.len() && self.fx.npred[otgt as usize] == 1 && self.dominates(
                    otgt,
                    cur,
                );
                if takes_case != takes_else {
                    let cond_true = takes_case && cval != 0 || takes_else && cval == 0;
                    let cop = b.operand(it.a);
                    if cop.kind != ir::OP_CONST {
                        let cpl = b.place(cop.data);
                        if cpl.proj_len == 0 {
                            let ub = self.cmp_local_ub(b, pkg, id, cpl.base, l, cond_true);
                            if ub < best {
                                best = ub;
                            }
                        }
                    }
                }
            }
            cur = id;
            steps += 1;
        }
        return best;
    }

    // Decode `cmp_l = (a OP b)` in block `blk` to prove an upper bound on `target_l` when `cond_true`.
    fn cmp_local_ub(
        self: &Self,
        b: &ir::CoreBody,
        pkg: &loader::Package,
        blk: u32,
        cmp_l: u32,
        target_l: u32,
        cond_true: bool,
    ) u64 {
        let bk = b.block(blk);
        // Walk statements backwards to find the last assignment to `cmp_l`.
        let mut s = bk.stmt_len;
        while s > 0 {
            s -= 1;
            let st = b.stmt(bk.stmt_start + s);
            if st.kind != ir::ST_ASSIGN {
                continue;
            }
            let pl = b.place(st.place);
            if pl.proj_len != 0 || pl.base != cmp_l {
                continue;
            }
            let rv = b.rvalue(st.rvalue);
            if rv.kind != ir::RV_BINARY {
                return u64::MAX;
            }
            let op = rv.c as tt::TokenType;
            let oa = b.operand(rv.a);
            let ob = b.operand(rv.b);
            // Match `target_l OP const` or `const OP target_l`.
            let a_is = oa.kind != ir::OP_CONST && b.place(oa.data).proj_len == 0 && b.place(oa.data).base == target_l;
            let b_is = ob.kind != ir::OP_CONST && b.place(ob.data).proj_len == 0 && b.place(ob.data).base == target_l;
            if a_is && ob.kind == ir::OP_CONST {
                let cv = H2s::const_u64(pkg, b, ob.data);
                if cv == u64::MAX {
                    return u64::MAX;
                }
                return cmp_ub_val(op, cv, cond_true, false);
            }
            if b_is && oa.kind == ir::OP_CONST {
                let cv = H2s::const_u64(pkg, b, oa.data);
                if cv == u64::MAX {
                    return u64::MAX;
                }
                return cmp_ub_val(op, cv, cond_true, true);
            }
            return u64::MAX;
        }
        return u64::MAX;
    }

    // Proved unsigned upper bound for operand `opid` at block `at_blk` (after `at_blk`'s statements).
    fn ub_operand(self: &mut Self, b: &ir::CoreBody, pkg: &loader::Package, opid: u32, at_blk: u32) u64 {
        let op = b.operand(opid);
        if op.kind == ir::OP_CONST {
            return H2s::const_u64(pkg, b, op.data);
        }
        return self.ub_place(b, pkg, op.data, at_blk);
    }

    // Proved unsigned upper bound for place `pl` at end of block `at_blk`.
    fn ub_place(self: &mut Self, b: &ir::CoreBody, pkg: &loader::Package, pl: u32, at_blk: u32) u64 {
        return self.ub_place_rec(b, pkg, pl, at_blk, 0);
    }

    fn ub_place_rec(self: &mut Self, b: &ir::CoreBody, pkg: &loader::Package, pl: u32, at_blk: u32, depth: u32) u64 {
        let mut best = H2s::entry_field_ub(b, pl);
        let p = b.place(pl);
        if p.proj_len == 0 {
            let l = p.base;
            let er = H2s::entry_range_ub(b, l);
            if er < best {
                best = er;
            }
            let br = self.dom_branch_ub(b, pkg, l, at_blk);
            if br < best {
                best = br;
            }
            // Query `ir::facts::Facts` abstract-interpretation interval at end of `at_blk`.
            if self.fx.ion && at_blk as usize < self.fx.ent_set.len() && self.fx.ent_set[at_blk as usize] {
                self.fx.ienter(b, at_blk);
                let bk = b.block(at_blk);
                for s in 0..bk.stmt_len {
                    self.fx.istep(b, (bk.stmt_start + s) as usize);
                }
                let f = self.fx.ilocal(l);
                if !f.ln && !f.hn && f.hi < best {
                    best = f.hi;
                }
            }
            if depth >= 3 {
                return best;
            }
            // If `l` was assigned from `RV_LEN(slice_pl)`, `RV_USE(src)`, or a `len()` call in `at_blk`
            // or a dominating preheader (for single-assignment locals like loop end temps), propagate bounds!
            let mut single_def = true;
            let mut def_cnt: u32 = 0;
            for ri in 0..self.fx.rpo.len() {
                let dbi = self.fx.rpo[ri];
                let dbk = b.block(dbi);
                for s in 0..dbk.stmt_len {
                    let st = b.stmt(dbk.stmt_start + s);
                    if st.kind == ir::ST_ASSIGN && b.place(st.place).base == l {
                        def_cnt += 1;
                        if def_cnt > 1 {
                            single_def = false;
                            break;
                        }
                    }
                }
                if !single_def {
                    break;
                }
                let dtm = dbk.term;
                if dtm.kind == ir::TM_CALL {
                    for di in 0..dtm.dests_len {
                        if b.place(b.dest_arg((dtm.dests_start + di) as usize)).base == l {
                            def_cnt += 1;
                            if def_cnt > 1 {
                                single_def = false;
                                break;
                            }
                        }
                    }
                }
                if !single_def {
                    break;
                }
            }
            let max_hops: u32 = if single_def {
                5
            } else {
                1
            };
            let mut cur = at_blk;
            let mut hop: u32 = 0;
            while hop < max_hops && cur != ir::IR_NONE {
                let bk = b.block(cur);
                let mut found = false;
                // Check terminator `TM_CALL` writing `l` when looking at a strict dominator block (`hop > 0`).
                if hop > 0 && bk.term.kind == ir::TM_CALL && bk.term.dests_len == 1 && bk.term.args_len == 1 {
                    let dpl = b.place(b.dest_arg(bk.term.dests_start as usize));
                    if dpl.proj_len == 0 && dpl.base == l && bk.term.callee.node != NODE_NONE {
                        let ca = pkg.module_ast_const(bk.term.callee.module);
                        if ca.at_const(bk.term.callee.node).kind == NodeKind::NODE_FUNCTION {
                            let fn_name = ca.ext(bk.term.callee.node).function.name;
                            let ns = ca.at_const(fn_name).as_data.name.text;
                            let csrc = pkg.modules.at(bk.term.callee.module as usize).source.as_str();
                            if csrc.slice(ns.start as usize, ns.end as usize) == "len" {
                                let a0 = b.operand(b.oper_arg(bk.term.args_start as usize));
                                if a0.kind != ir::OP_CONST {
                                    let lu = self.ub_len_place(b, pkg, a0.data);
                                    if lu < best {
                                        best = lu;
                                    }
                                }
                                found = true;
                            }
                        }
                    }
                }
                let mut s = bk.stmt_len;
                while !found && s > 0 {
                    s -= 1;
                    let st = b.stmt(bk.stmt_start + s);
                    if st.kind == ir::ST_ASSIGN {
                        let spl = b.place(st.place);
                        if spl.proj_len == 0 && spl.base == l {
                            let rv = b.rvalue(st.rvalue);
                            if rv.kind == ir::RV_LEN {
                                let lu = self.ub_len_place(b, pkg, rv.a);
                                if lu < best {
                                    best = lu;
                                }
                            } else if rv.kind == ir::RV_USE {
                                let uo = b.operand(rv.a);
                                if uo.kind == ir::OP_CONST {
                                    let cu = H2s::const_u64(pkg, b, uo.data);
                                    if cu < best {
                                        best = cu;
                                    }
                                } else {
                                    let fu = self.ub_place_rec(b, pkg, uo.data, cur, depth + 1);
                                    if fu < best {
                                        best = fu;
                                    }
                                }
                            }
                            found = true;
                        }
                    }
                }
                if found || cur as usize >= self.fx.idom.len() {
                    break;
                }
                let next = self.fx.idom[cur as usize];
                if next == ir::IR_NONE || next == cur {
                    break;
                }
                cur = next;
                hop += 1;
            }
        }
        return best;
    }

    // Proved upper bound on `.len()` of a slice/array/str place `pl`.
    fn ub_len_place(self: &Self, b: &ir::CoreBody, pkg: &loader::Package, pl: u32) u64 {
        let a = pkg.module_ast_const(b.module);
        let p = b.place(pl);
        let mut ty = p.ty;
        if ty != TYPE_NONE && a.type_at(ty).kind == TypeKind::TYPE_REFERENCE {
            ty = a.type_at(ty).as_data.elem;
        }
        if ty != TYPE_NONE {
            let y = *a.type_at(ty);
            if y.kind == TypeKind::TYPE_ARRAY && !y.arr_sym() {
                return y.as_data.arr.len;
            }
        }
        // Check `entry_field_ranges` for any field named `len` on `pl.base`.
        let mut best = u64::MAX;
        let mut k: usize = 0;
        while k + 2 < b.entry_field_ranges.len() {
            let hdr = b.entry_field_ranges[k];
            let fpl = (hdr >> 1) as u32;
            if fpl < b.places_len() as u32 {
                let fp = b.place(fpl);
                if fp.base == p.base && fp.proj_len == p.proj_len + 1 {
                    let last = b.proj(fp.proj_start + fp.proj_len - 1);
                    if last.kind == ir::PJ_FIELD && last.data != ir::PJ_UNION_FIELD {
                        let vt = if fp.proj_len == 1 {
                            b.local(fp.base).ty
                        } else {
                            b.proj(fp.proj_start + fp.proj_len - 2).ty
                        };
                        if self.fx.is_prelude_field(b, vt, last.sub, "len") {
                            let sg = (hdr & 1) != 0;
                            let lo = b.entry_field_ranges[k + 1];
                            let hi = b.entry_field_ranges[k + 2];
                            if !sg || lo as i64 >= 0 && hi as i64 >= 0 {
                                if hi < best {
                                    best = hi;
                                }
                            }
                        }
                    }
                }
            }
            k += 3;
        }
        return best;
    }

    // Proved upper bound on `arg_op`'s length (for `extend_from_slice` / `push_str`).
    fn ub_view_len(self: &Self, b: &ir::CoreBody, pkg: &loader::Package, arg_op: u32) u64 {
        let op = b.operand(arg_op);
        if op.kind == ir::OP_CONST {
            let c = b.constant(op.data);
            if c.kind == ir::CK_STR {
                // String literal raw span (upper bound on UTF-8 byte length; escapes only shrink).
                if c.raw.end >= c.raw.start {
                    return c.raw.end - c.raw.start;
                }
            } else if c.kind == ir::CK_BYTES {
                return (c.val >> 32) as u64;
            }
            return u64::MAX;
        }
        return self.ub_len_place(b, pkg, op.data);
    }

    // Prove an upper bound on trip count of natural loop with header `hdr`, or `u64::MAX`.
    fn prove_loop_trips(self: &mut Self, b: &ir::CoreBody, pkg: &loader::Package, hdr: u32) u64 {
        // 1. Check `CoreBody.ranges` (`RangeLoop` recorded for `for i in lo..hi`).
        for r in 0..b.ranges.len() {
            let rl = b.ranges.at(r);
            if rl.head != hdr {
                continue;
            }
            // Verify induction variable starts non-negative on entry (unsigned or interval lo >= 0).
            let ind_ty = b.local(rl.ind).ty;
            let a = pkg.module_ast_const(b.module);
            let iy = *a.type_at(ind_ty);
            let mut nonneg = iy.kind == TypeKind::TYPE_BUILTIN && bt_is_unsigned(unsafe iy.as_data.builtin);
            if !nonneg && self.fx.ion && hdr as usize < self.fx.ent_set.len() && self.fx.ent_set[hdr as usize] {
                self.fx.ienter(b, hdr);
                let f = self.fx.ilocal(rl.ind);
                if !f.ln {
                    nonneg = true;
                }
            }
            // Fallback for signed `for i in 0..N`: verify `rl.ind` is initialized to a non-negative constant
            // in the loop preheader (`idom[hdr]`) before entering the range loop.
            if !nonneg && hdr as usize < self.fx.idom.len() {
                let pre = self.fx.idom[hdr as usize];
                if pre != ir::IR_NONE && pre != hdr {
                    let pbk = b.block(pre);
                    let mut ps = pbk.stmt_len;
                    while ps > 0 {
                        ps -= 1;
                        let st = b.stmt(pbk.stmt_start + ps);
                        if st.kind == ir::ST_ASSIGN {
                            let spl = b.place(st.place);
                            if spl.proj_len == 0 && spl.base == rl.ind {
                                let rv = b.rvalue(st.rvalue);
                                if rv.kind == ir::RV_USE {
                                    let op = b.operand(rv.a);
                                    if op.kind == ir::OP_CONST && H2s::const_u64(pkg, b, op.data) != u64::MAX {
                                        nonneg = true;
                                    }
                                }
                                break;
                            }
                        }
                    }
                }
            }
            if !nonneg {
                continue;
            }
            if rl.end_k != ir::IR_NONE {
                let ek = H2s::const_u64(pkg, b, rl.end_k);
                if ek != u64::MAX {
                    return ek;
                }
            }
            if rl.end_pl != ir::IR_NONE {
                let ep = self.ub_place(b, pkg, rl.end_pl, hdr);
                if ep != u64::MAX {
                    return ep;
                }
            }
        }
        return u64::MAX;
    }

    // Whether `lb` reaches `dst` along at most 4 pure `TM_GOTO` single-predecessor edges with no write to `l`.
    const fn is_fresh_len_blk(self: &Self, b: &ir::CoreBody, l: u32, lb: u32, dst: u32) bool {
        if lb == ir::IR_NONE {
            return false;
        }
        let mut cur = lb;
        for _ in 0..4u32 {
            if cur == dst {
                // Verify `dst` itself has no direct write to `l` (no `TM_CALL` runs before its terminator).
                let dbk = b.block(dst);
                for s in 0..dbk.stmt_len {
                    let st = b.stmt(dbk.stmt_start + s);
                    if st.kind == ir::ST_ASSIGN && b.place(st.place).base == l {
                        return false;
                    }
                }
                return true;
            }
            let bk = b.block(cur);
            if bk.term.kind != ir::TM_GOTO {
                return false;
            }
            for s in 0..bk.stmt_len {
                let st = b.stmt(bk.stmt_start + s);
                if st.kind == ir::ST_ASSIGN && b.place(st.place).base == l {
                    return false;
                }
            }
            let nx = bk.term.t0;
            if nx == ir::IR_NONE || nx == cur || nx as usize >= self.fx.npred.len() || self.fx.npred[nx as usize] != 1 {
                return false;
            }
            cur = nx;
        }
        return false;
    }

    // Check whether an immediate dominating `l.len() < C` or `l.len() <= C` branch guard caps `l`'s
    // length at `at_blk` (verifying `ll = l.len()` ran immediately before the branch with no intervening mutation).
    fn dom_len_cap(self: &Self, b: &ir::CoreBody, pkg: &loader::Package, l: u32, at_blk: u32) u64 {
        if at_blk as usize >= self.fx.idom.len() {
            return u64::MAX;
        }
        let id = self.fx.idom[at_blk as usize];
        if id == ir::IR_NONE || id == at_blk {
            return u64::MAX;
        }
        let it = b.block(id).term;
        if it.kind != ir::TM_SWITCH || it.sw_len != 1 {
            return u64::MAX;
        }
        let pair = b.switch_pair(it.sw_start as usize);
        let cval = (pair >> 32) as u32;
        let ctgt = pair as u32;
        let otgt = it.t0;
        let takes_case = ctgt != otgt && ctgt == at_blk && at_blk as usize < self.fx.npred.len() && self.fx.npred[at_blk as usize] == 1;
        let takes_else = ctgt != otgt && otgt == at_blk && at_blk as usize < self.fx.npred.len() && self.fx.npred[at_blk as usize] == 1;
        if takes_case == takes_else {
            return u64::MAX;
        }
        let cond_true = takes_case && cval != 0 || takes_else && cval == 0;
        let cop = b.operand(it.a);
        if cop.kind == ir::OP_CONST {
            return u64::MAX;
        }
        let cpl = b.place(cop.data);
        if cpl.proj_len != 0 {
            return u64::MAX;
        }
        let mut best = u64::MAX;
        let nl = b.locals_len();
        for ll in 0..nl {
            if self.len_of[ll] != l || !self.is_fresh_len_blk(b, l, self.len_blk[ll], id) {
                continue;
            }
            let ub = self.cmp_local_ub(b, pkg, id, cpl.base, ll as u32, cond_true);
            if ub < best {
                best = ub;
            }
        }
        return best;
    }

    // Check whether every path from any constructor block back to any constructor block passes a drop site.
    fn single_live_per_slot(self: &mut Self, b: &ir::CoreBody) bool {
        let nb = b.blocks_len();
        for ci in 0..self.inits.len() {
            let start = self.inits[ci].blk;
            fill_vec(&mut self.vis, nb, false);
            self.work.truncate(0);
            // Push successors of `start`.
            let s0 = self.fx.sstart[start as usize] as usize;
            let sc = self.fx.succ_count(b, start as usize) as usize;
            for e in s0..s0 + sc {
                let nx = self.fx.succs[e];
                if !self.vis[nx as usize] {
                    self.vis.set(nx as usize, true);
                    self.work.push(nx);
                }
            }
            let mut steps: usize = 0;
            while self.work.len() != 0 && steps <= nb {
                steps += 1;
                let k = self.work.pop().unwrap();
                // Did we hit a constructor site before dropping?
                for cj in 0..self.inits.len() {
                    if self.inits[cj].blk == k {
                        return false;
                    }
                }
                // Stop traversal at any drop site (previous instance is freed here).
                let mut dropped = false;
                for di in 0..self.drops.len() {
                    if self.drops[di].blk == k {
                        dropped = true;
                        break;
                    }
                }
                if dropped {
                    continue;
                }
                let e0 = self.fx.sstart[k as usize] as usize;
                let ec = self.fx.succ_count(b, k as usize) as usize;
                for e in e0..e0 + ec {
                    let nx = self.fx.succs[e];
                    if !self.vis[nx as usize] {
                        self.vis.set(nx as usize, true);
                        self.work.push(nx);
                    }
                }
            }
        }
        return true;
    }

    // Whether loop `li` (header `hdr`) resets `l` (`clear`/`truncate(0)`/constructor) dominating `grow_blk`
    // inside loop `li`, so `grow_blk`'s growth does NOT accumulate across iterations of `li`.
    const fn loop_resets_before(self: &Self, li: usize, grow_blk: u32) bool {
        let bit = 1u32 << li as u32;
        for ri in 0..self.resets.len() {
            let rb = self.resets[ri];
            if (self.blk_loop_mask[rb as usize] & bit) != 0 && self.dominates(rb, grow_blk) {
                return true;
            }
        }
        for ii in 0..self.inits.len() {
            let ib = self.inits[ii].blk;
            if (self.blk_loop_mask[ib as usize] & bit) != 0 && self.dominates(ib, grow_blk) {
                return true;
            }
        }
        return false;
    }

    // Analyze one candidate local `c`: populates `self.inits`, `self.drops`, `self.grows`, `self.resets`
    // and sets `c.ok` and `c.max_cap`.
    fn analyze_cand(self: &mut Self, b: &ir::CoreBody, pkg: &loader::Package, c: &mut Cand) {
        let nl = b.locals_len();
        let l = c.local;
        fill_vec(&mut self.role, nl, 0u8);
        fill_vec(&mut self.ref_uses, nl, 0u32);
        fill_vec(&mut self.len_of, nl, ir::IR_NONE);
        fill_vec(&mut self.len_blk, nl, ir::IR_NONE);
        self.inits.truncate(0);
        self.drops.truncate(0);
        self.grows.truncate(0);
        self.resets.truncate(0);
        self.role.set(l as usize, 1u8);

        // Pass 1: classify `&l` (2), `&mut l` (3), and transitively derived refs/views (4).
        for _ in 0..MAX_DERIVE_ROUNDS {
            let mut changed = false;
            for ri in 0..self.fx.rpo.len() {
                let bi = self.fx.rpo[ri];
                let bk = b.block(bi);
                for s in 0..bk.stmt_len {
                    let st = b.stmt(bk.stmt_start + s);
                    if st.kind != ir::ST_ASSIGN {
                        continue;
                    }
                    let dpl = b.place(st.place);
                    if dpl.proj_len != 0 {
                        continue;
                    }
                    let dst = dpl.base;
                    let rv = b.rvalue(st.rvalue);
                    if rv.kind == ir::RV_REF && b.place(rv.a).proj_len == 0 && b.place(rv.a).base == l {
                        let nr = if rv.b == 1 {
                            3u8
                        } else {
                            2u8
                        };
                        if self.role[dst as usize] == 0 {
                            self.role.set(dst as usize, nr);
                            changed = true;
                        } else if self.role[dst as usize] != nr {
                            c.ok = false;
                            return;
                        }
                    } else if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR || rv.kind == ir::RV_SLICE {
                        let sr = self.role[b.place(rv.a).base as usize];
                        // Only element references/slices (`FP_DEREF_VAL`) or further derivations from `role == 4`
                        // become `role == 4`; NEVER downgrade `&mut (&mut l)` (`sr == 3, proj_len == 0`), which
                        // would let an arbitrary callee grow/reallocate `l` through `&mut Container`!
                        if (sr == 4 || sr >= 1 && sr <= 3 && self.field_proj_kind(b, rv.a, c.kind) == FP_DEREF_VAL) && self.role[dst as usize] == 0 {
                            self.role.set(dst as usize, 4u8);
                            changed = true;
                        }
                    } else if rv.kind == ir::RV_USE || rv.kind == ir::RV_CAST {
                        let op = b.operand(rv.a);
                        if op.kind != ir::OP_CONST {
                            let sr = self.role[b.place(op.data).base as usize];
                            if sr == 4 && !b.place_has_deref(op.data) && self.role[dst as usize] == 0 {
                                self.role.set(dst as usize, 4u8);
                                changed = true;
                            } else if sr >= 1 && sr <= 3 {
                                let fp = self.field_proj_kind(b, op.data, c.kind);
                                if fp == FP_PTR && self.role[dst as usize] == 0 {
                                    self.role.set(dst as usize, 4u8);
                                    changed = true;
                                } else if fp == FP_LEN {
                                    if self.len_of[dst as usize] != l || self.len_blk[dst as usize] != bi {
                                        self.len_of.set(dst as usize, l);
                                        self.len_blk.set(dst as usize, bi);
                                        changed = true;
                                    }
                                }
                            } else if rv.kind == ir::RV_USE && b.place(op.data).proj_len == 0 {
                                let sb = b.place(op.data).base as usize;
                                if self.len_of[sb] == l && self.is_fresh_len_blk(b, l, self.len_blk[sb], bi) {
                                    if self.len_of[dst as usize] != l || self.len_blk[dst as usize] != bi {
                                        self.len_of.set(dst as usize, l);
                                        self.len_blk.set(dst as usize, bi);
                                        changed = true;
                                    }
                                }
                            }
                        }
                    } else if rv.kind == ir::RV_AGGREGATE && self.role[dst as usize] == 0 {
                        // Inlined `Slice { ptr: v.ptr, len: v.len }` or `str` view construction.
                        let mut has_ptr = false;
                        for oi in 0..rv.b {
                            let opid = b.oper_arg((rv.a + oi) as usize);
                            if opid == ir::IR_NONE {
                                continue;
                            }
                            let op = b.operand(opid);
                            if op.kind == ir::OP_CONST {
                                continue;
                            }
                            let sr = self.role[b.place(op.data).base as usize];
                            if sr == 4 && !b.place_has_deref(op.data) || sr >= 1 && sr <= 3 && self.field_proj_kind(
                                b,
                                op.data,
                                c.kind,
                            ) == FP_PTR {
                                has_ptr = true;
                                break;
                            }
                        }
                        if has_ptr {
                            self.role.set(dst as usize, 4u8);
                            changed = true;
                        }
                    }
                }
                let tm = bk.term;
                if tm.kind == ir::TM_CALL && tm.dests_len == 1 && tm.args_len >= 1 {
                    let dpl = b.place(b.dest_arg(tm.dests_start as usize));
                    if dpl.proj_len == 0 {
                        let dst = dpl.base;
                        let a0 = b.operand(b.oper_arg(tm.args_start as usize));
                        if a0.kind != ir::OP_CONST {
                            let apl0 = b.place(a0.data);
                            let r0 = self.role[apl0.base as usize];
                            let eff0 = if r0 == 1 && apl0.proj_len == 0 {
                                elided_ref_kind(pkg, &tm, 0)
                            } else {
                                r0
                            };
                            if eff0 == 2 || eff0 == 3 {
                                let mname = self.callee_method(pkg, tm.callee, c.kind);
                                if mname == "len" {
                                    self.len_of.set(dst as usize, l);
                                    self.len_blk.set(dst as usize, tm.t0);
                                } else if is_view_method(c.kind, mname) {
                                    if self.role[dst as usize] == 0 {
                                        self.role.set(dst as usize, 4u8);
                                        changed = true;
                                    }
                                }
                            }
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }

        // Pass 2: verify EVERY statement and terminator in reachable blocks against strict non-escape rules.
        let mut init_cap_ub: u64 = 0;
        let mut all_init_const = true;
        let mut first_const_cap: u64 = u64::MAX;
        for ri in 0..self.fx.rpo.len() {
            let bi = self.fx.rpo[ri];
            let bk = b.block(bi);
            for s in 0..bk.stmt_len {
                let st = b.stmt(bk.stmt_start + s);
                if st.kind != ir::ST_ASSIGN {
                    continue;
                }
                let dpl = b.place(st.place);
                let rv = b.rvalue(st.rvalue);
                // Direct write to `l` or through `&l`/`&mut l` deref (`(*self).field = ...`).
                let d_role = self.role[dpl.base as usize];
                if dpl.base == l || d_role >= 2 && d_role <= 3 && dpl.proj_len != 0 {
                    if dpl.base == l && dpl.proj_len == 0 {
                        // Allow inlined empty `Vector::new()` aggregate (`{ null, 0, 0, Global }`).
                        if c.kind == CK_VEC && is_empty_vec_agg(b, pkg, &rv, self.def_vec) {
                            self.inits.push(
                                InitSite {
                                    blk: bi,
                                    stmt_idx: s,
                                    has_alloc: false,
                                    val_op: ir::IR_NONE,
                                    alloc_op: ir::IR_NONE,
                                },
                            );
                            all_init_const = false;
                            continue;
                        }
                        c.ok = false;
                        return;
                    }
                    let dfp = self.field_proj_kind(b, st.place, c.kind);
                    // Allow inlined `v.clear()` / `v.clear_copy()` (`v.len = 0`) and element writes through `*b.ptr` / `*v.ptr`.
                    if dfp == FP_LEN && rv.kind == ir::RV_USE && b.operand(rv.a).kind == ir::OP_CONST && H2s::const_u64(
                        pkg,
                        b,
                        b.operand(rv.a).data,
                    ) == 0 {
                        self.resets.push(bi);
                        continue;
                    }
                    if dfp == FP_DEREF_VAL && self.check_stmt_reads(b, pkg, &dpl, &rv, c) {
                        continue;
                    }
                    c.ok = false;
                    return;
                }
                // Check if `rv` reads `l`, `&l`, `&mut l`, or derived locals.
                if !self.check_stmt_reads(b, pkg, &dpl, &rv, c) {
                    c.ok = false;
                    return;
                }
            }

            let tm = bk.term;
            if tm.kind == ir::TM_DROP {
                let dpl = b.place(tm.a);
                let dr = self.role[dpl.base as usize];
                if dpl.base == l && dpl.proj_len == 0 {
                    self.drops.push(DropSite { blk: bi, is_call: false });
                } else if dr >= 1 && dr <= 3 && self.field_proj_kind(b, tm.a, c.kind) == FP_DEREF_VAL {
                    // Dropping an element inside the buffer (e.g. inlined `Vector::clear`) never frees the buffer.
                } else if dr >= 1 {
                    // Dropping a ref/view is a no-op; dropping anything owning a derived ptr is rejected.
                    let a = pkg.module_ast_const(b.module);
                    let dt = a.type_at(dpl.ty).kind;
                    if dpl.base == l || dt != TypeKind::TYPE_REFERENCE && dt != TypeKind::TYPE_POINTER && dt != TypeKind::TYPE_SLICE && dt != TypeKind::TYPE_BUILTIN {
                        c.ok = false;
                        return;
                    }
                }
                continue;
            }
            if tm.kind == ir::TM_SWITCH || tm.kind == ir::TM_ASSERT {
                if !self.op_val_safe(b, tm.a, c) {
                    c.ok = false;
                    return;
                }
                continue;
            }
            if tm.kind == ir::TM_CALL {
                // Destination check: constructor writes to `l`.
                let mut writes_l = false;
                for di in 0..tm.dests_len {
                    let dpl = b.place(b.dest_arg((tm.dests_start + di) as usize));
                    if dpl.base == l {
                        if dpl.proj_len != 0 || tm.dests_len != 1 {
                            c.ok = false;
                            return;
                        }
                        writes_l = true;
                    } else if self.role[dpl.base as usize] == 2 || self.role[dpl.base as usize] == 3 {
                        // A ref-to-l local must not be overwritten by a call.
                        c.ok = false;
                        return;
                    }
                }
                if writes_l {
                    let mname = self.callee_method(pkg, tm.callee, c.kind);
                    if c.kind == CK_BOX {
                        if mname == "new" && tm.args_len == 1 {
                            self.inits.push(
                                InitSite {
                                    blk: bi,
                                    stmt_idx: ir::IR_NONE,
                                    has_alloc: false,
                                    val_op: b.oper_arg(tm.args_start as usize),
                                    alloc_op: ir::IR_NONE,
                                },
                            );
                        } else if mname == "new_in" && tm.args_len == 2 {
                            self.inits.push(
                                InitSite {
                                    blk: bi,
                                    stmt_idx: ir::IR_NONE,
                                    has_alloc: true,
                                    val_op: b.oper_arg((tm.args_start + 1) as usize),
                                    alloc_op: b.oper_arg(tm.args_start as usize),
                                },
                            );
                        } else {
                            c.ok = false;
                            return;
                        }
                    } else {
                        // Vector / String constructors.
                        if mname == "new" && tm.args_len == 0 {
                            self.inits.push(
                                InitSite {
                                    blk: bi,
                                    stmt_idx: ir::IR_NONE,
                                    has_alloc: false,
                                    val_op: ir::IR_NONE,
                                    alloc_op: ir::IR_NONE,
                                },
                            );
                            all_init_const = false;
                        } else if mname == "new_in" && tm.args_len == 1 {
                            self.inits.push(
                                InitSite {
                                    blk: bi,
                                    stmt_idx: ir::IR_NONE,
                                    has_alloc: true,
                                    val_op: ir::IR_NONE,
                                    alloc_op: b.oper_arg(tm.args_start as usize),
                                },
                            );
                            all_init_const = false;
                        } else if mname == "with_capacity" && tm.args_len == 1 {
                            let cop = b.oper_arg(tm.args_start as usize);
                            let ub = self.ub_operand(b, pkg, cop, bi);
                            if ub == u64::MAX {
                                c.ok = false;
                                return;
                            }
                            if ub > init_cap_ub {
                                init_cap_ub = ub;
                            }
                            let op_c = b.operand(cop);
                            if op_c.kind == ir::OP_CONST {
                                if first_const_cap == u64::MAX {
                                    first_const_cap = ub;
                                } else if first_const_cap != ub {
                                    all_init_const = false;
                                }
                            } else {
                                all_init_const = false;
                            }
                            self.inits.push(
                                InitSite {
                                    blk: bi,
                                    stmt_idx: ir::IR_NONE,
                                    has_alloc: false,
                                    val_op: ir::IR_NONE,
                                    alloc_op: ir::IR_NONE,
                                },
                            );
                        } else if mname == "with_capacity_in" && tm.args_len == 2 {
                            let cop = b.oper_arg((tm.args_start + 1) as usize);
                            let ub = self.ub_operand(b, pkg, cop, bi);
                            if ub == u64::MAX {
                                c.ok = false;
                                return;
                            }
                            if ub > init_cap_ub {
                                init_cap_ub = ub;
                            }
                            let op_c = b.operand(cop);
                            if op_c.kind == ir::OP_CONST {
                                if first_const_cap == u64::MAX {
                                    first_const_cap = ub;
                                } else if first_const_cap != ub {
                                    all_init_const = false;
                                }
                            } else {
                                all_init_const = false;
                            }
                            self.inits.push(
                                InitSite {
                                    blk: bi,
                                    stmt_idx: ir::IR_NONE,
                                    has_alloc: true,
                                    val_op: ir::IR_NONE,
                                    alloc_op: b.oper_arg(tm.args_start as usize),
                                },
                            );
                        } else {
                            c.ok = false;
                            return;
                        }
                    }
                }
                // Check callee value operand (indirect call).
                if tm.callee.node == NODE_NONE && tm.a != ir::IR_NONE {
                    let fop = b.operand(tm.a);
                    if fop.kind != ir::OP_CONST && self.role[b.place(fop.data).base as usize] != 0 {
                        c.ok = false;
                        return;
                    }
                }
                // Check every argument of the call.
                for ai in 0..tm.args_len {
                    let aop = b.oper_arg((tm.args_start + ai) as usize);
                    let op = b.operand(aop);
                    if op.kind == ir::OP_CONST {
                        continue;
                    }
                    let apl = b.place(op.data);
                    let r = self.role[apl.base as usize];
                    if r == 0 {
                        continue;
                    }
                    // Scalar field read (`v.len`, `v.cap`) or dereferenced element read (`*b.ptr`) never escapes!
                    if r >= 1 && r <= 3 && apl.proj_len != 0 {
                        let fp = self.field_proj_kind(b, op.data, c.kind);
                        if fp == FP_LEN || fp == FP_DEREF_VAL {
                            continue;
                        }
                        if fp == FP_CAP {
                            c.observes_cap = true;
                            continue;
                        }
                        if fp == FP_PTR {
                            if tm.intr == ir::CI_MEMCPY || tm.intr == ir::CI_MEMMOVE || tm.intr == ir::CI_MEMSET {
                                continue;
                            }
                            c.ok = false;
                            return;
                        }
                    }
                    if r == 4 && b.place_has_deref(op.data) {
                        continue;
                    }
                    // Handle elided automatic `&self` / `&mut self` borrows where Core IR passes `l` directly.
                    let mut eff_r = r;
                    if eff_r == 1 && apl.proj_len == 0 {
                        let er = elided_ref_kind(pkg, &tm, ai);
                        if er != 0 {
                            eff_r = er;
                        }
                    }
                    if eff_r == 1 {
                        // Direct pass of `l` by value -> escapes!
                        c.ok = false;
                        return;
                    }
                    if eff_r == 3 {
                        // `&mut l`: must be arg 0 of a known safe method on this container!
                        if ai != 0 || apl.proj_len != 0 {
                            c.ok = false;
                            return;
                        }
                        if r == 3 {
                            self.ref_uses.set(apl.base as usize, self.ref_uses[apl.base as usize] + 1);
                        }
                        let mname = self.callee_method(pkg, tm.callee, c.kind);
                        if !self.check_mut_method(b, pkg, c, &tm, bi, mname) {
                            c.ok = false;
                            return;
                        }
                        continue;
                    }
                    if eff_r == 2 {
                        // `&l`: known shared method OR non-escaping callee via CaptureStore!
                        if ai == 0 && apl.proj_len == 0 {
                            let mname = self.callee_method(pkg, tm.callee, c.kind);
                            if mname.len() != 0 {
                                if !check_shared_method(c, mname) {
                                    c.ok = false;
                                    return;
                                }
                                continue;
                            }
                        }
                        if tm.callee.node == NODE_NONE || !cap_safe(pkg, &tm, ai) {
                            c.ok = false;
                            return;
                        }
                        // An arbitrary callee receiving `&Vector` / `&String` may read `.capacity()`.
                        c.observes_cap = true;
                        continue;
                    }
                    // r == 4 (derived ref/ptr/view): allow verified memory intrinsics or non-escaping callees.
                    if tm.intr == ir::CI_MEMCPY || tm.intr == ir::CI_MEMMOVE || tm.intr == ir::CI_MEMSET {
                        continue;
                    }
                    if tm.callee.node == NODE_NONE || !cap_safe(pkg, &tm, ai) {
                        c.ok = false;
                        return;
                    }
                }
            }
        }

        // Must have at least one constructor and every `&mut l` temp used at most once.
        if self.inits.len() == 0 {
            c.ok = false;
            return;
        }
        c.has_init = true;
        c.has_drop = self.drops.len() != 0;
        for u in 0..nl {
            if self.role[u] == 3 && self.ref_uses[u] > 1 {
                c.ok = false;
                return;
            }
        }
        // Verify single live instance per slot across loops / re-initializations.
        if !self.single_live_per_slot(b) {
            c.ok = false;
            return;
        }

        if c.kind == CK_BOX {
            c.max_cap = 1;
            c.ok = true;
            return;
        }

        // Compute proved upper bound on container capacity (`Vector` / `String`), order-independent.
        let mut max_capped: u64 = 0;
        let mut unguarded_ub: u64 = 0;
        let mut max_reserve: u64 = 0;
        for gi in 0..self.grows.len() {
            let g = self.grows[gi];
            if g.reserve != 0 {
                if g.reserve > max_reserve {
                    max_reserve = g.reserve;
                }
                continue;
            }
            // Direct `l.len() < C` guard caps the length produced by this site at `C + delta - 1`.
            if g.len_cap != u64::MAX {
                let capped = sat_add(g.len_cap, g.delta);
                if capped > max_capped {
                    max_capped = capped;
                }
                continue;
            }
            if self.blk_loop_over[g.blk as usize] {
                c.ok = false;
                return;
            }
            let mask = self.blk_loop_mask[g.blk as usize];
            let mut mult: u64 = 1;
            for li in 0..self.loop_trips.len() {
                if (mask >> li as u32 & 1) == 0 {
                    continue;
                }
                if self.loop_resets_before(li, g.blk) {
                    continue;
                }
                let tr = self.loop_trips[li];
                if tr == u64::MAX || tr > H2S_CORE_MAX_ONE {
                    c.ok = false;
                    return;
                }
                mult = sat_mul(mult, tr);
                if mult > H2S_CORE_MAX_ONE {
                    c.ok = false;
                    return;
                }
            }
            unguarded_ub = sat_add(unguarded_ub, sat_mul(g.delta, mult));
            if unguarded_ub > H2S_CORE_MAX_ONE {
                c.ok = false;
                return;
            }
        }

        let push_ub = sat_add(max_capped, unguarded_ub);
        let need = sat_add(push_ub, max_reserve);
        let mut k = if init_cap_ub > need {
            init_cap_ub
        } else {
            need
        };
        if k == 0 {
            // Empty non-growing container: 1-element stack buffer (or skip `String` which is already SSO).
            k = 1;
        }
        // If user code observes `v.capacity()`, only promote when capacity matches exact constant `with_capacity(K)`.
        if c.observes_cap {
            if !all_init_const || first_const_cap == u64::MAX || first_const_cap != k {
                c.ok = false;
                return;
            }
        }
        // Check byte budget (`K * elem_sz <= H2S_CORE_MAX_ONE`).
        let bytes = sat_mul(k, c.elem_sz);
        if bytes == 0 || bytes > H2S_CORE_MAX_ONE {
            c.ok = false;
            return;
        }
        // `String<Global>` already stores `<= SSO_CAP` bytes inline with zero heap allocation.
        if c.kind == CK_STR {
            let pw = lay::target_for(pkg.arch).ptr;
            let sso_cap = pw * 3 - 1;
            if k <= sso_cap {
                c.ok = false;
                return;
            }
        }
        c.max_cap = k;
        c.ok = true;
    }

    // Check `&mut self` method call on `c` in block `bi`.
    fn check_mut_method(
        self: &mut Self,
        b: &ir::CoreBody,
        pkg: &loader::Package,
        c: &mut Cand,
        tm: &ir::Terminator,
        bi: u32,
        mname: str,
    ) bool {
        if mname.len() == 0 {
            return false;
        }
        if mname == "free" {
            self.drops.push(DropSite { blk: bi, is_call: true });
            return true;
        }
        if c.kind == CK_BOX {
            return mname == "deref_mut" || mname == "set" || mname == "replace";
        }
        if c.kind == CK_VEC {
            if mname == "clear" || mname == "clear_copy" {
                self.resets.push(bi);
                return true;
            }
            if (mname == "truncate" || mname == "truncate_copy") && tm.args_len == 2 {
                let n = self.ub_operand(b, pkg, b.oper_arg((tm.args_start + 1) as usize), bi);
                if n == 0 {
                    self.resets.push(bi);
                }
                return true;
            }
            if mname == "pop" || mname == "set" || mname == "swap" || mname == "swap_remove" || mname == "remove" || mname == "reverse" || mname == "at_mut" || mname == "as_mut_slice" {
                return true;
            }
            if mname == "push" && tm.args_len == 2 {
                if self.grows.len() >= MAX_PUSH_SITES {
                    return false;
                }
                let lc = self.dom_len_cap(b, pkg, c.local, bi);
                self.grows.push(GrowSite { blk: bi, delta: 1, reserve: 0, len_cap: lc });
                return true;
            }
            if mname == "extend_from_slice" && tm.args_len == 2 {
                if self.grows.len() >= MAX_PUSH_SITES {
                    return false;
                }
                let dl = self.ub_view_len(b, pkg, b.oper_arg((tm.args_start + 1) as usize));
                if dl == u64::MAX {
                    return false;
                }
                self.grows.push(GrowSite { blk: bi, delta: dl, reserve: 0, len_cap: u64::MAX });
                return true;
            }
            if (mname == "reserve" || mname == "reserve_exact") && tm.args_len == 2 {
                if self.grows.len() >= MAX_PUSH_SITES {
                    return false;
                }
                let add = self.ub_operand(b, pkg, b.oper_arg((tm.args_start + 1) as usize), bi);
                if add == u64::MAX {
                    return false;
                }
                self.grows.push(GrowSite { blk: bi, delta: 0, reserve: add, len_cap: u64::MAX });
                return true;
            }
            return false;
        }
        // CK_STR
        if mname == "clear" {
            self.resets.push(bi);
            return true;
        }
        if mname == "truncate" && tm.args_len == 2 {
            let n = self.ub_operand(b, pkg, b.oper_arg((tm.args_start + 1) as usize), bi);
            if n == 0 {
                self.resets.push(bi);
            }
            return true;
        }
        if mname == "push_byte" && tm.args_len == 2 {
            if self.grows.len() >= MAX_PUSH_SITES {
                return false;
            }
            let lc = self.dom_len_cap(b, pkg, c.local, bi);
            self.grows.push(GrowSite { blk: bi, delta: 1, reserve: 0, len_cap: lc });
            return true;
        }
        if mname == "push_char" && tm.args_len == 2 {
            if self.grows.len() >= MAX_PUSH_SITES {
                return false;
            }
            self.grows.push(GrowSite { blk: bi, delta: 4, reserve: 0, len_cap: u64::MAX });
            return true;
        }
        if (mname == "push_u64" || mname == "push_i64") && tm.args_len == 2 {
            if self.grows.len() >= MAX_PUSH_SITES {
                return false;
            }
            self.grows.push(GrowSite { blk: bi, delta: 20, reserve: 0, len_cap: u64::MAX });
            return true;
        }
        if mname == "push_str" && tm.args_len == 2 {
            if self.grows.len() >= MAX_PUSH_SITES {
                return false;
            }
            let dl = self.ub_view_len(b, pkg, b.oper_arg((tm.args_start + 1) as usize));
            if dl == u64::MAX {
                return false;
            }
            self.grows.push(GrowSite { blk: bi, delta: dl, reserve: 0, len_cap: u64::MAX });
            return true;
        }
        if (mname == "reserve" || mname == "reserve_exact") && tm.args_len == 2 {
            if self.grows.len() >= MAX_PUSH_SITES {
                return false;
            }
            let add = self.ub_operand(b, pkg, b.oper_arg((tm.args_start + 1) as usize), bi);
            if add == u64::MAX {
                return false;
            }
            self.grows.push(GrowSite { blk: bi, delta: 0, reserve: add, len_cap: u64::MAX });
            return true;
        }
        return false;
    }

    // Classify a field projection on `l` (role 1) or `&l` / `&mut l` (role 2/3) into `FP_*`.
    const fn field_proj_kind(self: &Self, b: &ir::CoreBody, pl_id: u32, kind: u8) u8 {
        let p = b.place(pl_id);
        let r = self.role[p.base as usize];
        if r < 1 || r > 3 || p.proj_len == 0 {
            return FP_NONE;
        }
        let mut idx: u32 = 0;
        if r >= 2 {
            let p0 = b.proj(p.proj_start);
            if p0.kind != ir::PJ_DEREF {
                return FP_NONE;
            }
            idx = 1;
            if idx >= p.proj_len {
                return FP_NONE;
            }
        }
        let f0 = b.proj(p.proj_start + idx);
        if f0.kind != ir::PJ_FIELD {
            return FP_NONE;
        }
        let rem = p.proj_len - (idx + 1);
        if kind == CK_BOX {
            if f0.sub == self.box_ptr_fid && self.box_ptr_fid != NODE_NONE {
                if rem == 0 {
                    return FP_PTR;
                }
                let nk = b.proj(p.proj_start + idx + 1).kind;
                if nk == ir::PJ_DEREF || nk == ir::PJ_INDEX_CONST || nk == ir::PJ_INDEX_OP {
                    return FP_DEREF_VAL;
                }
            }
            return FP_NONE;
        }
        if kind == CK_VEC {
            if f0.sub == self.vec_len_fid && self.vec_len_fid != NODE_NONE && rem == 0 {
                return FP_LEN;
            }
            if f0.sub == self.vec_cap_fid && self.vec_cap_fid != NODE_NONE && rem == 0 {
                return FP_CAP;
            }
            if f0.sub == self.vec_ptr_fid && self.vec_ptr_fid != NODE_NONE {
                if rem == 0 {
                    return FP_PTR;
                }
                let nk = b.proj(p.proj_start + idx + 1).kind;
                if nk == ir::PJ_DEREF || nk == ir::PJ_INDEX_CONST || nk == ir::PJ_INDEX_OP {
                    return FP_DEREF_VAL;
                }
            }
            return FP_NONE;
        }
        // CK_STR: `s.repr.{large.{ptr, len, cap} | small.len}`.
        if f0.sub == self.str_repr_fid && self.str_repr_fid != NODE_NONE && rem >= 2 {
            let f1 = b.proj(p.proj_start + idx + 1);
            let f2 = b.proj(p.proj_start + idx + 2);
            if f1.kind == ir::PJ_FIELD && f2.kind == ir::PJ_FIELD {
                let rem2 = rem - 2;
                if f1.sub == self.str_large_fid && self.str_large_fid != NODE_NONE {
                    if f2.sub == self.str_large_len_fid && rem2 == 0 {
                        return FP_LEN;
                    }
                    if f2.sub == self.str_large_cap_fid && rem2 == 0 {
                        return FP_CAP;
                    }
                    if f2.sub == self.str_large_ptr_fid {
                        if rem2 == 0 {
                            return FP_PTR;
                        }
                        let nk = b.proj(p.proj_start + idx + 3).kind;
                        if nk == ir::PJ_DEREF || nk == ir::PJ_INDEX_CONST || nk == ir::PJ_INDEX_OP {
                            return FP_DEREF_VAL;
                        }
                    }
                } else if f1.sub == self.str_small_fid && self.str_small_fid != NODE_NONE && f2.sub == self.str_small_len_fid && rem2 == 0 {
                    return FP_LEN;
                }
            }
        }
        return FP_NONE;
    }

    // Verify that `st`'s rvalue `rv` does not escape `l`, `&l`, `&mut l`, or any derived local.
    fn check_stmt_reads(
        self: &Self,
        b: &ir::CoreBody,
        pkg: &loader::Package,
        dpl: &ir::Place,
        rv: &ir::Rvalue,
        c: &mut Cand,
    ) bool {
        let dst_role = if dpl.proj_len == 0 && dpl.base >= b.returns {
            self.role[dpl.base as usize]
        } else {
            0u8
        };
        let dst_ok_derived = dst_role == 4;

        if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR || rv.kind == ir::RV_SLICE {
            let spl = b.place(rv.a);
            let sr = self.role[spl.base as usize];
            if sr == 1 {
                if rv.kind == ir::RV_REF && spl.proj_len == 0 && (dst_role == 2 && rv.b == 0 || dst_role == 3 && rv.b == 1) {
                    return true;
                }
                if self.field_proj_kind(b, rv.a, c.kind) == FP_DEREF_VAL && dst_ok_derived {
                    return true;
                }
                return false;
            }
            if sr >= 2 {
                // Derived ref/addr/slice must land in a tracked derived local.
                return dst_ok_derived;
            }
            if rv.kind == ir::RV_SLICE {
                if rv.b != ir::IR_NONE && !self.op_val_safe(b, rv.b, c) {
                    return false;
                }
                if rv.item.node != ir::IR_NONE && !self.op_val_safe(b, rv.item.node, c) {
                    return false;
                }
            }
            return true;
        }
        if rv.kind == ir::RV_LEN || rv.kind == ir::RV_DISCRIMINANT {
            let sr = self.role[b.place(rv.a).base as usize];
            // Reading `.len()` or discriminant of a derived slice/view never escapes the pointer.
            return sr != 1;
        }
        if rv.kind == ir::RV_USE {
            let op = b.operand(rv.a);
            if op.kind == ir::OP_CONST {
                return true;
            }
            let spl = b.place(op.data);
            let sr = self.role[spl.base as usize];
            if sr == 0 {
                return true;
            }
            if sr >= 1 && sr <= 3 {
                let fp = self.field_proj_kind(b, op.data, c.kind);
                if fp == FP_LEN || fp == FP_DEREF_VAL {
                    return true;
                }
                if fp == FP_CAP {
                    c.observes_cap = true;
                    return true;
                }
                if fp == FP_PTR {
                    return dst_ok_derived;
                }
                return false;
            }
            // sr == 4: either loading a value THROUGH deref (`*p` / `s[i]`), or copying derived ref/view to another derived local.
            if b.place_has_deref(op.data) {
                return true;
            }
            return dst_ok_derived;
        }
        if rv.kind == ir::RV_CAST {
            let op = b.operand(rv.a);
            if op.kind == ir::OP_CONST {
                return true;
            }
            let spl = b.place(op.data);
            let sr = self.role[spl.base as usize];
            if sr == 0 {
                return true;
            }
            if sr >= 1 && sr <= 3 {
                let fp = self.field_proj_kind(b, op.data, c.kind);
                if fp == FP_LEN || fp == FP_DEREF_VAL {
                    return true;
                }
                if fp == FP_CAP {
                    c.observes_cap = true;
                    return true;
                }
            }
            if sr == 4 && b.place_has_deref(op.data) {
                return true;
            }
            // Allow ptr/slice casts only if target stays pointer/ref/slice and destination is tracked derived.
            if sr == 4 && dst_ok_derived && rv.target != TYPE_NONE {
                let tk = pkg.module_ast_const(b.module).type_at(rv.target).kind;
                if tk == TypeKind::TYPE_POINTER || tk == TypeKind::TYPE_REFERENCE || tk == TypeKind::TYPE_SLICE {
                    return true;
                }
            }
            return false;
        }
        if rv.kind == ir::RV_UNARY {
            return self.op_val_safe(b, rv.a, c);
        }
        if rv.kind == ir::RV_BINARY || rv.kind == ir::RV_REPEAT {
            return self.op_val_safe(b, rv.a, c) && self.op_val_safe(b, rv.b, c);
        }
        if rv.kind == ir::RV_CLOSURE {
            for i in 0..rv.b {
                let oi = b.oper_arg((rv.a + i) as usize);
                if oi != ir::IR_NONE && !self.op_unrelated(b, oi) {
                    return false;
                }
            }
            return true;
        }
        if ir::has_op_range(rv) {
            for i in 0..rv.b {
                let oi = b.oper_arg((rv.a + i) as usize);
                if oi == ir::IR_NONE {
                    continue;
                }
                if self.op_val_safe(b, oi, c) {
                    continue;
                }
                // Allow building a derived `Slice`/`SliceMut`/`str` view in a tracked role-4 local.
                if rv.kind == ir::RV_AGGREGATE && dst_ok_derived {
                    let op = b.operand(oi);
                    if op.kind != ir::OP_CONST {
                        let sr = self.role[b.place(op.data).base as usize];
                        if sr == 4 || sr >= 1 && sr <= 3 && self.field_proj_kind(b, op.data, c.kind) == FP_PTR {
                            continue;
                        }
                    }
                }
                return false;
            }
            return true;
        }
        if rv.kind == ir::RV_DYN {
            return self.op_unrelated(b, rv.a);
        }
        return true;
    }

    // Operand does not reference `l` or any tracked ref/derived local at all.
    const fn op_unrelated(self: &Self, b: &ir::CoreBody, oi: u32) bool {
        let op = b.operand(oi);
        if op.kind == ir::OP_CONST {
            return true;
        }
        return self.role[b.place(op.data).base as usize] == 0;
    }

    // Operand is safe as a non-escaping value input (unrelated, scalar `.len`/`.cap`, or dereferenced read).
    const fn op_val_safe(self: &Self, b: &ir::CoreBody, oi: u32, c: &mut Cand) bool {
        let op = b.operand(oi);
        if op.kind == ir::OP_CONST {
            return true;
        }
        let r = self.role[b.place(op.data).base as usize];
        if r == 0 || r == 4 && b.place_has_deref(op.data) {
            return true;
        }
        if r >= 1 && r <= 3 {
            let fp = self.field_proj_kind(b, op.data, c.kind);
            if fp == FP_LEN || fp == FP_DEREF_VAL {
                return true;
            }
            if fp == FP_CAP {
                c.observes_cap = true;
                return true;
            }
        }
        return false;
    }

    // Rewrite one promoted `Box<T, Global>` local into a stack `slot: T`.
    fn rewrite_box(self: &Self, lw: &mut irl::Lowerer, pkg: &loader::Package, c: &Cand) {
        let da = unsafe &mut *pkg.module_ast_ptr(lw.body.module);
        let ptr_ty = da.intern_type(
            Ty { kind: TYPE_POINTER, qualifier: TypeQualifier::TYPE_QUAL_MUT as u8, as_data: TyAs { elem: c.elem_ty } },
        );
        let b = &mut lw.body;
        let sp = b.local(c.local).span;
        let box_ty = b.local(c.local).ty;
        let mut bt = b.unseal();
        let slot = bt.add_local(ir::LocalDecl::anon(c.elem_ty, ir::LS_TEMP, sp));
        let p_tmp = bt.add_local(ir::LocalDecl::anon(ptr_ty, ir::LS_TEMP, sp));
        let g_tmp = bt.add_local(ir::LocalDecl::anon(c.alloc_ty, ir::LS_TEMP, sp));

        let slot_pl = bt.places.len() as u32;
        bt.places.push(ir::Place { base: slot, proj_start: 0, proj_len: 0, ty: c.elem_ty });
        let p_pl = bt.places.len() as u32;
        bt.places.push(ir::Place { base: p_tmp, proj_start: 0, proj_len: 0, ty: ptr_ty });
        let g_pl = bt.places.len() as u32;
        bt.places.push(ir::Place { base: g_tmp, proj_start: 0, proj_len: 0, ty: c.alloc_ty });
        let box_pl = bt.places.len() as u32;
        bt.places.push(ir::Place { base: c.local, proj_start: 0, proj_len: 0, ty: box_ty });

        let p_op = bt.operands.len() as u32;
        bt.operands.push(ir::Operand { kind: ir::OP_COPY, data: p_pl, ty: ptr_ty });
        let g_op = bt.operands.len() as u32;
        bt.operands.push(ir::Operand { kind: ir::OP_COPY, data: g_pl, ty: c.alloc_ty });

        // Rewrite constructor blocks: `bi` -> `nb` -> `old_t0`.
        for ii in 0..self.inits.len() {
            let ins = self.inits[ii];
            let old_t0 = bt.blocks[ins.blk as usize].term.t0;
            let tsp = bt.blocks[ins.blk as usize].term.span;
            let nb = bt.add_block();
            let s0 = bt.statements.len() as u32;
            bt.push_assign(slot_pl, ir::rv(ir::RV_USE, ins.val_op, 0, 0, c.elem_ty), tsp);
            bt.push_assign(p_pl, ir::rv(ir::RV_ADDR, slot_pl, 1, 0, ptr_ty), tsp);
            let alloc_op = if ins.has_alloc {
                ins.alloc_op
            } else {
                let mut grv = ir::rv(ir::RV_AGGREGATE, bt.oper_pool.len() as u32, 0, ir::AGG_STRUCT, c.alloc_ty);
                grv.item = self.def_global;
                bt.push_assign(g_pl, grv, tsp);
                g_op
            };
            let op_start = bt.oper_pool.len() as u32;
            bt.oper_pool.push(p_op);
            bt.oper_pool.push(alloc_op);
            let mut brv = ir::rv(ir::RV_AGGREGATE, op_start, 2, ir::AGG_STRUCT, box_ty);
            brv.item = self.def_box;
            bt.push_assign(box_pl, brv, tsp);
            let nstmts = bt.statements.len() as u32 - s0;
            bt.blocks.set(
                nb as usize,
                ir::BasicBlock { stmt_start: s0, stmt_len: nstmts, term: ir::goto_term(old_t0, tsp), sealed: true },
            );
            let mut obk = bt.blocks[ins.blk as usize];
            obk.term = ir::goto_term(nb, tsp);
            bt.blocks.set(ins.blk as usize, obk);
        }

        // Rewrite drop and explicit free blocks to drop `slot` directly (no `Global::dealloc`).
        for di in 0..self.drops.len() {
            let ds = self.drops[di];
            let mut bk = bt.blocks[ds.blk as usize];
            if !ds.is_call {
                bk.term.a = slot_pl;
            } else {
                let old_t0 = bk.term.t0;
                let tsp = bk.term.span;
                let mut dt = ir::term0(ir::TM_DROP, tsp);
                dt.a = slot_pl;
                dt.t0 = old_t0;
                bk.term = dt;
            }
            bt.blocks.set(ds.blk as usize, bk);
        }
        b.seal(bt);
    }

    // Rewrite one promoted `Vector<T, Global>` local to stack `[T; K]` backing storage.
    fn rewrite_vec(self: &Self, lw: &mut irl::Lowerer, pkg: &loader::Package, ow: &mut bfx::Owner, c: &Cand) {
        let needs_drop = ow.owns(lw.body.owner, lw.body.module, c.elem_ty);
        if needs_drop && self.def_vec_clear.node == NODE_NONE {
            return;
        }
        let vec_ty = lw.body.local(c.local).ty;
        let sp = lw.body.local(c.local).span;
        let da = unsafe &mut *pkg.module_ast_ptr(lw.body.module);
        let usize_ty = Ast::builtin(BuiltinType::BT_USIZE);
        let len_ty = da.const_value(c.max_cap as i64, BuiltinType::BT_USIZE);
        let arr_ty = da.intern_array(TypeKind::TYPE_ARRAY, c.elem_ty, len_ty);
        let ptr_ty = da.intern_type(
            Ty { kind: TYPE_POINTER, qualifier: TypeQualifier::TYPE_QUAL_MUT as u8, as_data: TyAs { elem: c.elem_ty } },
        );
        let ref_mut_vec_ty = da.intern_type(
            Ty { kind: TYPE_REFERENCE, qualifier: TypeQualifier::TYPE_QUAL_MUT as u8, as_data: TyAs { elem: vec_ty } },
        );
        let b = &mut lw.body;

        // Pre-populate `targ_pool` for `Vector::clear` if `T` needs drop.
        let clr_targs_start = b.targ_pool.len() as u32;
        if needs_drop {
            b.targ_pool.push(c.elem_ty);
            b.targ_pool.push(c.alloc_ty);
        }

        let mut bt = b.unseal();
        let buf = bt.add_local(ir::LocalDecl::anon(arr_ty, ir::LS_TEMP, sp));
        let p_tmp = bt.add_local(ir::LocalDecl::anon(ptr_ty, ir::LS_TEMP, sp));
        let g_tmp = bt.add_local(ir::LocalDecl::anon(c.alloc_ty, ir::LS_TEMP, sp));

        let pj0 = bt.projections.len() as u32;
        bt.projections.push(ir::Projection { kind: ir::PJ_INDEX_CONST, data: 0, sub: NODE_NONE, ty: c.elem_ty });
        let buf0_pl = bt.places.len() as u32;
        bt.places.push(ir::Place { base: buf, proj_start: pj0, proj_len: 1, ty: c.elem_ty });
        let p_pl = bt.places.len() as u32;
        bt.places.push(ir::Place { base: p_tmp, proj_start: 0, proj_len: 0, ty: ptr_ty });
        let g_pl = bt.places.len() as u32;
        bt.places.push(ir::Place { base: g_tmp, proj_start: 0, proj_len: 0, ty: c.alloc_ty });
        let vec_pl = bt.places.len() as u32;
        bt.places.push(ir::Place { base: c.local, proj_start: 0, proj_len: 0, ty: vec_ty });

        let p_op = bt.operands.len() as u32;
        bt.operands.push(ir::Operand { kind: ir::OP_COPY, data: p_pl, ty: ptr_ty });
        let g_op = bt.operands.len() as u32;
        bt.operands.push(ir::Operand { kind: ir::OP_COPY, data: g_pl, ty: c.alloc_ty });

        let c0_id = bt.constants.len() as u32;
        bt.constants.push(
            ir::Constant { kind: ir::CK_INT, ty: usize_ty, val: 0, raw: tok::Span::empty(), item: none_def() },
        );
        let c0_op = bt.operands.len() as u32;
        bt.operands.push(ir::Operand { kind: ir::OP_CONST, data: c0_id, ty: usize_ty });

        let ck_id = bt.constants.len() as u32;
        bt.constants.push(
            ir::Constant {
                kind: ir::CK_INT,
                ty: usize_ty,
                val: c.max_cap as i64,
                raw: tok::Span::empty(),
                item: none_def(),
            },
        );
        let ck_op = bt.operands.len() as u32;
        bt.operands.push(ir::Operand { kind: ir::OP_CONST, data: ck_id, ty: usize_ty });

        // Rewrite constructor sites.
        for ii in 0..self.inits.len() {
            let ins = self.inits[ii];
            if ins.stmt_idx == ir::IR_NONE {
                // TM_CALL constructor -> fresh init block `nb` -> `old_t0`.
                let old_t0 = bt.blocks[ins.blk as usize].term.t0;
                let tsp = bt.blocks[ins.blk as usize].term.span;
                let nb = bt.add_block();
                let s0 = bt.statements.len() as u32;
                bt.push_assign(p_pl, ir::rv(ir::RV_ADDR, buf0_pl, 1, 0, ptr_ty), tsp);
                let alloc_op = if ins.has_alloc {
                    ins.alloc_op
                } else {
                    let mut grv = ir::rv(ir::RV_AGGREGATE, bt.oper_pool.len() as u32, 0, ir::AGG_STRUCT, c.alloc_ty);
                    grv.item = self.def_global;
                    bt.push_assign(g_pl, grv, tsp);
                    g_op
                };
                let op_start = bt.oper_pool.len() as u32;
                bt.oper_pool.push(p_op);
                bt.oper_pool.push(c0_op);
                bt.oper_pool.push(ck_op);
                bt.oper_pool.push(alloc_op);
                let mut vrv = ir::rv(ir::RV_AGGREGATE, op_start, 4, ir::AGG_STRUCT, vec_ty);
                vrv.item = self.def_vec;
                bt.push_assign(vec_pl, vrv, tsp);
                let nstmts = bt.statements.len() as u32 - s0;
                bt.blocks.set(
                    nb as usize,
                    ir::BasicBlock { stmt_start: s0, stmt_len: nstmts, term: ir::goto_term(old_t0, tsp), sealed: true },
                );
                let mut obk = bt.blocks[ins.blk as usize];
                obk.term = ir::goto_term(nb, tsp);
                bt.blocks.set(ins.blk as usize, obk);
            } else {
                // Inlined empty `Vector { null, 0, 0, Global }` statement: copy block statements,
                // prepend `p_tmp = &mut buf[0]`, and update the aggregate operands in place.
                let obk = bt.blocks[ins.blk as usize];
                let new_start = bt.statements.len() as u32;
                for s in 0..obk.stmt_len {
                    let st = bt.statements[(obk.stmt_start + s) as usize];
                    if s == ins.stmt_idx {
                        bt.push_assign(p_pl, ir::rv(ir::RV_ADDR, buf0_pl, 1, 0, ptr_ty), st.span);
                        let mut grv = ir::rv(ir::RV_AGGREGATE, bt.oper_pool.len() as u32, 0, ir::AGG_STRUCT, c.alloc_ty);
                        grv.item = self.def_global;
                        bt.push_assign(g_pl, grv, st.span);
                        let op_start = bt.oper_pool.len() as u32;
                        bt.oper_pool.push(p_op);
                        bt.oper_pool.push(c0_op);
                        bt.oper_pool.push(ck_op);
                        bt.oper_pool.push(g_op);
                        let mut vrv = ir::rv(ir::RV_AGGREGATE, op_start, 4, ir::AGG_STRUCT, vec_ty);
                        vrv.item = self.def_vec;
                        bt.push_assign(st.place, vrv, st.span);
                    } else {
                        bt.statements.push(st);
                    }
                }
                let new_len = bt.statements.len() as u32 - new_start;
                let mut nbk = obk;
                nbk.stmt_start = new_start;
                nbk.stmt_len = new_len;
                bt.blocks.set(ins.blk as usize, nbk);
            }
        }

        // Rewrite drop and explicit free sites.
        for di in 0..self.drops.len() {
            let ds = self.drops[di];
            let mut bk = bt.blocks[ds.blk as usize];
            let old_t0 = bk.term.t0;
            let tsp = bk.term.span;
            if !needs_drop {
                if !ds.is_call {
                    bk.term = ir::goto_term(old_t0, tsp);
                } else if self.vec_len_fid != NODE_NONE {
                    // Explicit `v.free()` on POD vector: reset `v.len = 0` without dealloc.
                    let nb = bt.add_block();
                    let s0 = bt.statements.len() as u32;
                    let lpj = bt.projections.len() as u32;
                    bt.projections.push(
                        ir::Projection { kind: ir::PJ_FIELD, data: ir::IR_NONE, sub: self.vec_len_fid, ty: usize_ty },
                    );
                    let len_pl = bt.places.len() as u32;
                    bt.places.push(ir::Place { base: c.local, proj_start: lpj, proj_len: 1, ty: usize_ty });
                    bt.push_assign(len_pl, ir::rv(ir::RV_USE, c0_op, 0, 0, usize_ty), tsp);
                    bt.blocks.set(
                        nb as usize,
                        ir::BasicBlock { stmt_start: s0, stmt_len: 1, term: ir::goto_term(old_t0, tsp), sealed: true },
                    );
                    bk.term = ir::goto_term(nb, tsp);
                } else {
                    bk.term = ir::goto_term(old_t0, tsp);
                }
                bt.blocks.set(ds.blk as usize, bk);
            } else if ds.is_call {
                // Explicit `v.free()` on destructible vector -> `v.clear()` (keeps same `&mut v` arg & targs).
                bk.term.callee = self.def_vec_clear;
                bt.blocks.set(ds.blk as usize, bk);
            } else {
                // `TM_DROP(v)` on destructible vector -> call `Vector::clear(&mut v)` (guarded if drop flag present).
                let ref_l = bt.add_local(ir::LocalDecl::anon(ref_mut_vec_ty, ir::LS_TEMP, tsp));
                let ref_pl = bt.places.len() as u32;
                bt.places.push(ir::Place { base: ref_l, proj_start: 0, proj_len: 0, ty: ref_mut_vec_ty });
                let ref_op = bt.operands.len() as u32;
                bt.operands.push(ir::Operand { kind: ir::OP_COPY, data: ref_pl, ty: ref_mut_vec_ty });
                let cb = bt.add_block();
                let s0 = bt.statements.len() as u32;
                bt.push_assign(ref_pl, ir::rv(ir::RV_REF, vec_pl, 1, 0, ref_mut_vec_ty), tsp);
                let ca_start = bt.oper_pool.len() as u32;
                bt.oper_pool.push(ref_op);
                let mut ct = ir::term0(ir::TM_CALL, tsp);
                ct.callee = self.def_vec_clear;
                ct.args_start = ca_start;
                ct.args_len = 1;
                ct.targs_start = clr_targs_start;
                ct.targs_len = 2;
                ct.t0 = old_t0;
                bt.blocks.set(cb as usize, ir::BasicBlock { stmt_start: s0, stmt_len: 1, term: ct, sealed: true });
                if bk.term.args_len == 1 {
                    let fl = bk.term.args_start;
                    let fl_ty = bt.locals[fl as usize].ty;
                    let fl_pl = bt.places.len() as u32;
                    bt.places.push(ir::Place { base: fl, proj_start: 0, proj_len: 0, ty: fl_ty });
                    let fl_op = bt.operands.len() as u32;
                    bt.operands.push(ir::Operand { kind: ir::OP_COPY, data: fl_pl, ty: fl_ty });
                    let sw_start = bt.switch_pool.len() as u32;
                    bt.switch_pool.push(1u64 << 32 | cb as u64);
                    let mut st = ir::term0(ir::TM_SWITCH, tsp);
                    st.a = fl_op;
                    st.sw_start = sw_start;
                    st.sw_len = 1;
                    st.t0 = old_t0;
                    bk.term = st;
                } else {
                    bk.term = ir::goto_term(cb, tsp);
                }
                bt.blocks.set(ds.blk as usize, bk);
            }
        }
        b.seal(bt);
    }

    // Rewrite one promoted `String<Global>` local to stack `[u8; K]` backing storage (large repr, no dealloc).
    fn rewrite_str(self: &Self, lw: &mut irl::Lowerer, pkg: &loader::Package, c: &Cand) {
        if self.def_str_large.node == NODE_NONE || self.def_str_repr.node == NODE_NONE {
            return;
        }
        let pw = lay::target_for(pkg.arch).ptr;
        let large_bit = 1u64 << pw * 8 - 1;
        let str_ty = lw.body.local(c.local).ty;
        let sp = lw.body.local(c.local).span;
        let da = unsafe &mut *pkg.module_ast_ptr(lw.body.module);
        let u8_ty = Ast::builtin(BuiltinType::BT_U8);
        let usize_ty = Ast::builtin(BuiltinType::BT_USIZE);
        let len_ty = da.const_value(c.max_cap as i64, BuiltinType::BT_USIZE);
        let arr_ty = da.intern_array(TypeKind::TYPE_ARRAY, u8_ty, len_ty);
        let ptr_ty = da.intern_type(
            Ty { kind: TYPE_POINTER, qualifier: TypeQualifier::TYPE_QUAL_MUT as u8, as_data: TyAs { elem: u8_ty } },
        );
        let lg_ty = da.intern_type(
            Ty { kind: TYPE_STRUCT, module: self.def_str_large.module, as_data: TyAs { decl: self.def_str_large.node } },
        );
        let rp_ty = da.intern_type(
            Ty { kind: TYPE_STRUCT, module: self.def_str_repr.module, as_data: TyAs { decl: self.def_str_repr.node } },
        );
        let b = &mut lw.body;

        let mut bt = b.unseal();
        let buf = bt.add_local(ir::LocalDecl::anon(arr_ty, ir::LS_TEMP, sp));
        let p_tmp = bt.add_local(ir::LocalDecl::anon(ptr_ty, ir::LS_TEMP, sp));
        let lg_tmp = bt.add_local(ir::LocalDecl::anon(lg_ty, ir::LS_TEMP, sp));
        let rp_tmp = bt.add_local(ir::LocalDecl::anon(rp_ty, ir::LS_TEMP, sp));
        let g_tmp = bt.add_local(ir::LocalDecl::anon(c.alloc_ty, ir::LS_TEMP, sp));

        let pj0 = bt.projections.len() as u32;
        bt.projections.push(ir::Projection { kind: ir::PJ_INDEX_CONST, data: 0, sub: NODE_NONE, ty: u8_ty });
        let buf0_pl = bt.places.len() as u32;
        bt.places.push(ir::Place { base: buf, proj_start: pj0, proj_len: 1, ty: u8_ty });
        let p_pl = bt.places.len() as u32;
        bt.places.push(ir::Place { base: p_tmp, proj_start: 0, proj_len: 0, ty: ptr_ty });
        let lg_pl = bt.places.len() as u32;
        bt.places.push(ir::Place { base: lg_tmp, proj_start: 0, proj_len: 0, ty: lg_ty });
        let rp_pl = bt.places.len() as u32;
        bt.places.push(ir::Place { base: rp_tmp, proj_start: 0, proj_len: 0, ty: rp_ty });
        let g_pl = bt.places.len() as u32;
        bt.places.push(ir::Place { base: g_tmp, proj_start: 0, proj_len: 0, ty: c.alloc_ty });
        let str_pl = bt.places.len() as u32;
        bt.places.push(ir::Place { base: c.local, proj_start: 0, proj_len: 0, ty: str_ty });

        let p_op = bt.operands.len() as u32;
        bt.operands.push(ir::Operand { kind: ir::OP_COPY, data: p_pl, ty: ptr_ty });
        let lg_op = bt.operands.len() as u32;
        bt.operands.push(ir::Operand { kind: ir::OP_COPY, data: lg_pl, ty: lg_ty });
        let rp_op = bt.operands.len() as u32;
        bt.operands.push(ir::Operand { kind: ir::OP_COPY, data: rp_pl, ty: rp_ty });
        let g_op = bt.operands.len() as u32;
        bt.operands.push(ir::Operand { kind: ir::OP_COPY, data: g_pl, ty: c.alloc_ty });

        let c0_id = bt.constants.len() as u32;
        bt.constants.push(
            ir::Constant { kind: ir::CK_INT, ty: usize_ty, val: 0, raw: tok::Span::empty(), item: none_def() },
        );
        let c0_op = bt.operands.len() as u32;
        bt.operands.push(ir::Operand { kind: ir::OP_CONST, data: c0_id, ty: usize_ty });

        let cap_bits = (c.max_cap | large_bit) as i64;
        let ck_id = bt.constants.len() as u32;
        bt.constants.push(
            ir::Constant { kind: ir::CK_INT, ty: usize_ty, val: cap_bits, raw: tok::Span::empty(), item: none_def() },
        );
        let ck_op = bt.operands.len() as u32;
        bt.operands.push(ir::Operand { kind: ir::OP_CONST, data: ck_id, ty: usize_ty });

        for ii in 0..self.inits.len() {
            let ins = self.inits[ii];
            let old_t0 = bt.blocks[ins.blk as usize].term.t0;
            let tsp = bt.blocks[ins.blk as usize].term.span;
            let nb = bt.add_block();
            let s0 = bt.statements.len() as u32;
            bt.push_assign(p_pl, ir::rv(ir::RV_ADDR, buf0_pl, 1, 0, ptr_ty), tsp);
            let lg_ops = bt.oper_pool.len() as u32;
            bt.oper_pool.push(p_op);
            bt.oper_pool.push(c0_op);
            bt.oper_pool.push(ck_op);
            let mut lrv = ir::rv(ir::RV_AGGREGATE, lg_ops, 3, ir::AGG_STRUCT, lg_ty);
            lrv.item = self.def_str_large;
            bt.push_assign(lg_pl, lrv, tsp);
            // `StringRepr { large: lg_tmp }` (union field 0 = `large`, field 1 omitted).
            let rp_ops = bt.oper_pool.len() as u32;
            bt.oper_pool.push(lg_op);
            bt.oper_pool.push(ir::IR_NONE);
            let mut rrv = ir::rv(ir::RV_AGGREGATE, rp_ops, 2, ir::AGG_STRUCT, rp_ty);
            rrv.item = self.def_str_repr;
            bt.push_assign(rp_pl, rrv, tsp);
            let alloc_op = if ins.has_alloc {
                ins.alloc_op
            } else {
                let mut grv = ir::rv(ir::RV_AGGREGATE, bt.oper_pool.len() as u32, 0, ir::AGG_STRUCT, c.alloc_ty);
                grv.item = self.def_global;
                bt.push_assign(g_pl, grv, tsp);
                g_op
            };
            let s_ops = bt.oper_pool.len() as u32;
            bt.oper_pool.push(rp_op);
            bt.oper_pool.push(alloc_op);
            let mut srv = ir::rv(ir::RV_AGGREGATE, s_ops, 2, ir::AGG_STRUCT, str_ty);
            srv.item = self.def_str;
            bt.push_assign(str_pl, srv, tsp);
            let nstmts = bt.statements.len() as u32 - s0;
            bt.blocks.set(
                nb as usize,
                ir::BasicBlock { stmt_start: s0, stmt_len: nstmts, term: ir::goto_term(old_t0, tsp), sealed: true },
            );
            let mut obk = bt.blocks[ins.blk as usize];
            obk.term = ir::goto_term(nb, tsp);
            bt.blocks.set(ins.blk as usize, obk);
        }

        // Rewrite drop / explicit free blocks (no heap dealloc; explicit free resets `large.len = 0`).
        for di in 0..self.drops.len() {
            let ds = self.drops[di];
            let mut bk = bt.blocks[ds.blk as usize];
            let old_t0 = bk.term.t0;
            let tsp = bk.term.span;
            if ds.is_call && self.str_repr_fid != NODE_NONE && self.str_large_fid != NODE_NONE && self.str_large_len_fid != NODE_NONE {
                let nb = bt.add_block();
                let s0 = bt.statements.len() as u32;
                let pj_start = bt.projections.len() as u32;
                bt.projections.push(
                    ir::Projection { kind: ir::PJ_FIELD, data: ir::IR_NONE, sub: self.str_repr_fid, ty: rp_ty },
                );
                bt.projections.push(
                    ir::Projection { kind: ir::PJ_FIELD, data: ir::PJ_UNION_FIELD, sub: self.str_large_fid, ty: lg_ty },
                );
                bt.projections.push(
                    ir::Projection { kind: ir::PJ_FIELD, data: ir::IR_NONE, sub: self.str_large_len_fid, ty: usize_ty },
                );
                let len_pl = bt.places.len() as u32;
                bt.places.push(ir::Place { base: c.local, proj_start: pj_start, proj_len: 3, ty: usize_ty });
                bt.push_assign(len_pl, ir::rv(ir::RV_USE, c0_op, 0, 0, usize_ty), tsp);
                bt.blocks.set(
                    nb as usize,
                    ir::BasicBlock { stmt_start: s0, stmt_len: 1, term: ir::goto_term(old_t0, tsp), sealed: true },
                );
                bk.term = ir::goto_term(nb, tsp);
            } else {
                bk.term = ir::goto_term(old_t0, tsp);
            }
            bt.blocks.set(ds.blk as usize, bk);
        }
        b.seal(bt);
    }
}

// Returns 3 when callee param `i` is an elided `&mut` borrow, 2 for `&`, 0 otherwise.
const fn elided_ref_kind(pkg: &loader::Package, tm: &ir::Terminator, i: u32) u8 {
    if tm.callee.node == NODE_NONE || Ast::in_body(tm.callee.node) {
        return 0;
    }
    let a = pkg.module_ast_const(tm.callee.module);
    if a.at_const(tm.callee.node).kind != NodeKind::NODE_FUNCTION {
        return 0;
    }
    let ps = a.ext(tm.callee.node).function.params;
    if i >= ps.len {
        return 0;
    }
    let pt = a.type_of(a.list(ps)[i as usize]);
    if pt == TYPE_NONE {
        return 0;
    }
    let py = a.type_at(pt);
    if py.kind != TypeKind::TYPE_REFERENCE {
        return 0;
    }
    return if py.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 {
        3u8
    } else {
        2u8
    };
}

// Saturating u64 addition/multiplication for capacity bounds.
const fn sat_add(a: u64, b: u64) u64 {
    return if a >= u64::MAX - b {
        u64::MAX
    } else {
        a + b
    };
}

const fn sat_mul(a: u64, b: u64) u64 {
    if a == 0 || b == 0 {
        return 0;
    }
    return if a > u64::MAX / b {
        u64::MAX
    } else {
        a * b
    };
}

// Normalize method name to a static tag string (avoids borrowing module source across mutations).
const fn method_tag(s: str) str<'static> {
    return switch s {
        "new" => "new",
        "new_in" => "new_in",
        "with_capacity" => "with_capacity",
        "with_capacity_in" => "with_capacity_in",
        "get" => "get",
        "set" => "set",
        "replace" => "replace",
        "deref" => "deref",
        "deref_mut" => "deref_mut",
        "as_ptr" => "as_ptr",
        "as_mut_ptr" => "as_mut_ptr",
        "free" => "free",
        "push" => "push",
        "pop" => "pop",
        "len" => "len",
        "is_empty" => "is_empty",
        "capacity" => "capacity",
        "clear" => "clear",
        "clear_copy" => "clear_copy",
        "truncate" => "truncate",
        "truncate_copy" => "truncate_copy",
        "reserve" => "reserve",
        "reserve_exact" => "reserve_exact",
        "extend_from_slice" => "extend_from_slice",
        "at" => "at",
        "at_mut" => "at_mut",
        "first" => "first",
        "last" => "last",
        "as_slice" => "as_slice",
        "as_mut_slice" => "as_mut_slice",
        "swap" => "swap",
        "swap_remove" => "swap_remove",
        "remove" => "remove",
        "reverse" => "reverse",
        "contains" => "contains",
        "eq" => "eq",
        "hash_into" => "hash_into",
        "map" => "map",
        "clone" => "clone",
        "push_byte" => "push_byte",
        "push_char" => "push_char",
        "push_str" => "push_str",
        "push_u64" => "push_u64",
        "push_i64" => "push_i64",
        "byte_at" => "byte_at",
        "as_str" => "as_str",
        "as_bytes" => "as_bytes",
        "equals" => "equals",
        "starts_with" => "starts_with",
        "ends_with" => "ends_with",
        _ => "",
    };
}

// Whether a method returns a reference/pointer/view into the container's backing storage.
const fn is_view_method(kind: u8, mname: str) bool {
    if kind == CK_BOX {
        return mname == "get" || mname == "deref" || mname == "deref_mut" || mname == "as_ptr";
    }
    if kind == CK_VEC {
        return mname == "at" || mname == "at_mut" || mname == "first" || mname == "last" || mname == "get" || mname == "as_slice" || mname == "as_mut_slice" || mname == "as_ptr" || mname == "as_mut_ptr";
    }
    return mname == "as_str" || mname == "as_bytes" || mname == "as_ptr" || mname == "as_mut_ptr";
}

// Whether a `&self` method is safe for stack promotion (tracks `observes_cap`).
const fn check_shared_method(c: &mut Cand, mname: str) bool {
    if c.kind == CK_BOX {
        return mname == "get" || mname == "deref" || mname == "as_ptr" || mname == "eq" || mname == "hash_into" || mname == "map" || mname == "clone";
    }
    if mname == "capacity" {
        c.observes_cap = true;
        return true;
    }
    if mname == "as_ptr" {
        // Conservatively reject raw pointer inspection on empty-possible dynamic containers.
        return false;
    }
    if c.kind == CK_VEC {
        return mname == "len" || mname == "is_empty" || mname == "at" || mname == "get" || mname == "first" || mname == "last" || mname == "as_slice" || mname == "contains" || mname == "eq" || mname == "hash_into" || mname == "clone";
    }
    return mname == "len" || mname == "is_empty" || mname == "byte_at" || mname == "as_str" || mname == "as_bytes" || mname == "equals" || mname == "starts_with" || mname == "ends_with" || mname == "contains" || mname == "eq" || mname == "hash_into" || mname == "clone";
}

// Structural equality of two places (same base local and matching field/const-index projections).
const fn same_place_struct(b: &ir::CoreBody, a: u32, c: u32) bool {
    let pa = b.place(a);
    let pc = b.place(c);
    if pa.base != pc.base || pa.proj_len != pc.proj_len {
        return false;
    }
    for i in 0..pa.proj_len {
        let ja = b.proj(pa.proj_start + i);
        let jc = b.proj(pc.proj_start + i);
        if ja.kind != jc.kind {
            return false;
        }
        if ja.kind == ir::PJ_FIELD {
            if ir::fields_differ(&ja, &jc) {
                return false;
            }
        } else if ja.kind == ir::PJ_INDEX_CONST || ja.kind == ir::PJ_DOWNCAST {
            if ja.data != jc.data {
                return false;
            }
        } else if ja.kind != ir::PJ_DEREF {
            return false;
        }
    }
    return true;
}

// Convert `(x OP cv)` (or `(cv OP x)` when `swapped`) with `cond_true` into an upper bound on `x`.
const fn cmp_ub_val(op: tt::TokenType, cv: u64, cond_true: bool, swapped: bool) u64 {
    // Normalize `cv OP x` to `x OP' cv`.
    let norm = if !swapped {
        op
    } else {
        switch op {
            tt::TokenType::LessThan => tt::TokenType::GreaterThan,
            tt::TokenType::LessThanEqual => tt::TokenType::GreaterThanEqual,
            tt::TokenType::GreaterThan => tt::TokenType::LessThan,
            tt::TokenType::GreaterThanEqual => tt::TokenType::LessThanEqual,
            _ => op,
        }
    };
    let eff = if cond_true {
        norm
    } else {
        switch norm {
            tt::TokenType::LessThan => tt::TokenType::GreaterThanEqual,
            tt::TokenType::LessThanEqual => tt::TokenType::GreaterThan,
            tt::TokenType::GreaterThan => tt::TokenType::LessThanEqual,
            tt::TokenType::GreaterThanEqual => tt::TokenType::LessThan,
            tt::TokenType::EqualEqual => tt::TokenType::BangEqual,
            tt::TokenType::BangEqual => tt::TokenType::EqualEqual,
            _ => norm,
        }
    };
    if eff == tt::TokenType::LessThanEqual || eff == tt::TokenType::EqualEqual {
        return cv;
    }
    if eff == tt::TokenType::LessThan && cv > 0 {
        return cv - 1;
    }
    return u64::MAX;
}

// Whether `rv` is an inlined `Vector::new()` aggregate `{ ptr: null, len: 0, cap: 0, alloc: Global }`.
fn is_empty_vec_agg(b: &ir::CoreBody, pkg: &loader::Package, rv: &ir::Rvalue, def_vec: DefId) bool {
    if rv.kind != ir::RV_AGGREGATE || rv.c != ir::AGG_STRUCT || rv.b != 4 || !same_def(rv.item, def_vec) {
        return false;
    }
    for i in 0..3u32 {
        let oi = b.oper_arg((rv.a + i) as usize);
        if oi == ir::IR_NONE {
            continue;
        }
        let op = b.operand(oi);
        if op.kind != ir::OP_CONST {
            return false;
        }
        if H2s::const_u64(pkg, b, op.data) != 0 {
            return false;
        }
    }
    return true;
}

/// Run post-inline Core IR heap-to-stack conversion on `lw.body`. Returns the number of promoted locals.
pub(package) fn run(lw: &mut irl::Lowerer, ow: &mut bfx::Owner, z: &mut H2s) u32 {
    let pkg = lw.p();
    if lw.body.is_generic || lw.body.blocks_len() == 0 || lw.body.blocks_len() > MAX_BLOCKS || lw.body.locals_len() == 0 {
        return 0;
    }
    let owner = lw.body.owner;
    if owner.node != NODE_NONE && !Ast::in_body(owner.node) {
        let oa = pkg.module_ast_const(owner.module);
        if oa.attr_ref(owner.node, AttrKind::ATTR_CONSTANT_TIME).is_some() {
            return 0;
        }
    }
    z.init_defs(pkg);
    if z.def_box.node == NODE_NONE && z.def_vec.node == NODE_NONE && z.def_str.node == NODE_NONE {
        return 0;
    }
    // Never rewrite the container implementations themselves (`std::box`, `std::vector`, `std::string`).
    let bm = lw.body.module;
    if z.def_box.node != NODE_NONE && bm == z.def_box.module || z.def_vec.node != NODE_NONE && bm == z.def_vec.module || z.def_str.node != NODE_NONE && bm == z.def_str.module {
        return 0;
    }

    // Fast pre-scan: find candidate locals (`Box<T, Global>`, `Vector<T, Global>`, `String<Global>`).
    let nl = lw.body.locals_len();
    let start_l = (lw.body.returns + lw.body.args) as usize;
    let mut cands: [Cand; MAX_CANDS] = [Cand {
        local: 0,
        kind: CK_NONE,
        elem_ty: TYPE_NONE,
        alloc_ty: TYPE_NONE,
        elem_sz: 0,
        max_cap: 0,
        observes_cap: false,
        ok: false,
        has_init: false,
        has_drop: false,
    }; MAX_CANDS];
    let mut ncands: usize = 0;
    let mid = lw.body.module;
    for l in start_l..nl {
        if ncands >= MAX_CANDS {
            break;
        }
        let ty = lw.body.local(l as u32).ty;
        let (k, et, at) = z.classify_local(pkg, mid, ty);
        if k == CK_NONE {
            continue;
        }
        let mut esz: u64 = 1;
        if k == CK_BOX || k == CK_VEC {
            let lyt = z.lay.layout_of(mid, et, null, 0);
            if !lyt.ok || lyt.size == 0 || lyt.size > H2S_CORE_MAX_ONE || lyt.align == 0 || lyt.align > 64 {
                continue;
            }
            esz = lyt.size;
        }
        cands[ncands] = Cand {
            local: l as u32,
            kind: k,
            elem_ty: et,
            alloc_ty: at,
            elem_sz: esz,
            max_cap: 0,
            observes_cap: false,
            ok: false,
            has_init: false,
            has_drop: false,
        };
        ncands += 1;
    }
    if ncands == 0 {
        return 0;
    }

    // Skip directly self-recursive functions to keep stack frame growth strictly bounded.
    if owner.node != NODE_NONE {
        for bi in 0..lw.body.blocks_len() {
            let tm = lw.body.block(bi as u32).term;
            if tm.kind == ir::TM_CALL && same_def(tm.callee, owner) {
                return 0;
            }
        }
    }

    // Build shared CFG, dominators, interval facts, and natural loops once for the body.
    z.fx.begin(&lw.body, pkg);
    z.fx.build_doms(&lw.body);
    if !z.fx.dom_ok {
        return 0;
    }
    z.fx.solve(&lw.body);
    z.build_loops(&lw.body, pkg);

    let mut total_bytes: u64 = 0;
    let mut promoted: u32 = 0;
    for ci in 0..ncands {
        let mut c = cands[ci];
        z.analyze_cand(&lw.body, pkg, &mut c);
        if !c.ok {
            continue;
        }
        let bytes = sat_mul(c.max_cap, c.elem_sz);
        if total_bytes + bytes > H2S_CORE_MAX_TOTAL {
            continue;
        }
        total_bytes += bytes;
        if c.kind == CK_BOX {
            z.rewrite_box(lw, pkg, &c);
            promoted += 1;
        } else if c.kind == CK_VEC {
            z.rewrite_vec(lw, pkg, ow, &c);
            promoted += 1;
        } else if c.kind == CK_STR {
            z.rewrite_str(lw, pkg, &c);
            promoted += 1;
        }
        // Re-sync CFG facts if more candidates remain in the same body (rewrite adds init/drop blocks).
        if ci + 1 < ncands {
            z.fx.begin(&lw.body, pkg);
            z.fx.build_doms(&lw.body);
            if !z.fx.dom_ok {
                break;
            }
            z.fx.solve(&lw.body);
            z.build_loops(&lw.body, pkg);
        }
    }
    return promoted;
}
