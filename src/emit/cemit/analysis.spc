// Pre-emit Core IR analyses: local naming and coalescing, address/read folding, single-use
// expression inlining, write-index/loop-inline/fusion/call-forwarding, and untyped return packing.
import emit::cemit::core as *;
import emit::cemit::dyn_glue as *;
import emit::cemit::symbols as *;
import emit::cemit::simd as *;
import ast::ast as *;
import emit::cflow as cfl;
import ir::core as ir;
import lexer::token_type as tt;
import emit::simd_plan as sp;
import ir::cpu_features as cf;
import build_system::ext as ext;

extend CEmit {
    const fn generated_spelling(s: str) bool {
        if s.len() > 1 && s.byte_at(0) == 95 && (s.byte_at(1) == 95 || s.byte_at(1) >= 65 && s.byte_at(1) <= 90) {
            return true;
        }
        if s.contains("__") {
            return true;
        }
        return s == "str" || s.ends_with("_t") && (s.starts_with("int") || s.starts_with("uint") || s == "size_t" || s == "ptrdiff_t");
    }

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

    const fn pure_rvalue(k: u8) bool {
        return k == ir::RV_USE || k == ir::RV_UNARY || k == ir::RV_BINARY || k == ir::RV_REF || k == ir::RV_ADDR || k == ir::RV_LEN || k == ir::RV_DISCRIMINANT || k == ir::RV_REPEAT || k == ir::RV_AGGREGATE;
    }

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
                    reads.set(t.args_start as usize, *reads.at(t.args_start as usize) + 1);
                }
            } else if t.kind == ir::TM_GOTO && t.a != ir::IR_NONE && b.operand(t.a).kind != ir::OP_CONST {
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

    // Initialize per-body local emission tables (`sx_coal`, `sx_inline`, `sx_drop`, `sx_zst`) and
    // run local coalescing + single-use expression inlining (`compute_inline`) before body layout.
    pub(module) fn setup_locals(self: &mut Self, b: &ir::CoreBody) {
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
            if self.cap_on && ss == ir::LS_ARG && sp.base >= self.cap_base {
                continue;
            }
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

        self.sx_used.clear();
        for l in 0..n {
            self.sx_used.push(*reads.at(l) != 0 || *hardw.at(l));
        }
        self.sx_addr.clear();
        self.sx_addr.resize_default(n);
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

    fn name_locals(self: &mut Self, b: &ir::CoreBody) {
        let n = b.locals_len();
        self.sx_reserved.clear();
        {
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
        let calls = self.render_all || self.renders(b.module);
        for bi in 0..b.blocks_len() {
            let t = b.block(bi as u32).term;
            if calls && t.kind == ir::TM_CALL && t.callee.node != NODE_NONE {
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
                                self.sx_nm_pool.truncate(start);
                                self.sx_nm_pool.push_str("_");
                                self.sx_nm_pool.push_u64(l as u64);
                            } else if CEmit::templike(nm0) || ident_in(nm0, &self.sx_reserved) || self.sx_assigned.contains_key(
                                &fnv(nm0),
                            ) {
                                self.sx_nm_pool.push_str("_");
                                self.sx_nm_pool.push_u64(l as u64);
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

    pub(module) const fn is_coalesced_store(self: &Self, b: &ir::CoreBody, s: &ir::Statement) bool {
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

    pub(module) const fn is_dead_store(self: &Self, b: &ir::CoreBody, s: &ir::Statement) bool {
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
            return false;
        }
        return !*self.sx_used.at(pl.base as usize);
    }

    pub(module) const fn places_equal(self: &Self, b: &ir::CoreBody, a: u32, c: u32) bool {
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

    pub(module) const fn is_inlined_store(self: &Self, b: &ir::CoreBody, s: &ir::Statement) bool {
        if s.kind != ir::ST_ASSIGN {
            return false;
        }
        let pl = b.place(s.place);
        return pl.proj_len == 0 && *self.sx_inline.at(pl.base as usize) != ir::IR_NONE;
    }

    pub(module) fn is_scalar(self: &Self, b: &ir::CoreBody, t: TypeId) bool {
        if t == TYPE_NONE {
            return false;
        }
        let y = self.rty_y(b, t);
        if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE {
            return true;
        }
        return y.kind == TypeKind::TYPE_BUILTIN && y.builtin() != BuiltinType::BT_VOID;
    }

    const fn inlinable_def_kind(k: u8) bool {
        return k == ir::RV_USE || k == ir::RV_UNARY || k == ir::RV_BINARY || k == ir::RV_CAST || k == ir::RV_REF || k == ir::RV_ADDR || k == ir::RV_LEN || k == ir::RV_DISCRIMINANT;
    }

    const fn is_likely(rv: &ir::Rvalue) bool {
        return rv.kind == ir::RV_INTRINSIC && (rv.c == ir::IN_LIKELY || rv.c == ir::IN_UNLIKELY);
    }

    fn fold_addresses(self: &mut Self, b: &ir::CoreBody) {
        let n = b.locals_len();
        let mut writes = self.uget();
        let mut defrv = self.uget();
        let mut defl = self.uget();
        let mut bad = self.bget();
        let mut bare = self.uget();
        let mut merged = self.uget();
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
                        writes.set(r, writes[r] + 2);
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
            if self.ref_cast_needed(b, rv.target, rv.a) {
                continue;
            }
            let ap = b.place(rv.a);
            let ab = (*self.sx_coal.at(ap.base as usize)) as usize;
            let mut stays = ab != l && *self.sx_inline.at(ab) == ir::IR_NONE;
            let mut prev = b.local(ap.base).ty;
            for i in 0..ap.proj_len {
                let pj = b.proj(ap.proj_start + i);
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

    const fn addr_use(self: &Self, b: &ir::CoreBody, p: u32, bad: &mut Vector<bool>) {
        let pl = b.place(p);
        if pl.proj_len == 0 || b.proj(pl.proj_start).kind != ir::PJ_DEREF {
            bad.set((*self.sx_coal.at(pl.base as usize)) as usize, true);
        }
    }

    const fn is_size_query(rv: &ir::Rvalue) bool {
        return rv.kind == ir::RV_INTRINSIC && (rv.c == ir::IN_SIZEOF || rv.c == ir::IN_ALIGNOF);
    }

    pub(module) const fn op_is_bare_local(self: &Self, b: &ir::CoreBody, opid: u32, l: u32) bool {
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
            return false;
        }
        let pl = b.place(s.place);
        if rall || rset[pl.base as usize] == stamp {
            return false;
        }
        if pl.proj_len != 0 && reads_mem {
            return false;
        }
        return !traps || !self.rv_traps(b, s.rvalue);
    }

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

    fn one_panic_per_reader(self: &mut Self, b: &ir::CoreBody, def_idx: &Vector<u32>, rd: &Vector<u32>, all: bool) {
        let n = b.locals_len();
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

    // Identify single-definition, single-use SSA-like locals whose rvalue can be inlined directly
    // into their use site without violating evaluation order, aliasing, or trap ordering (`sx_rtrap`).
    // Populates `self.sx_inline` (local -> inlined `RvalueId`, or `IR_NONE`) and `self.sx_faddr`.
    fn compute_inline(self: &mut Self, b: &ir::CoreBody, coal_root: &Vector<bool>) {
        let n = b.locals_len();
        self.sx_rtrap.clear();
        self.sx_rtrap.resize_default(b.rvalues_len());
        self.sx_inline.assign_fill(n, ir::IR_NONE);
        // Count definitions and uses per local across all statements and terminators.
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
        for l in 0..n {
            blocked.set(l, self.sx_uses[l] != self.sx_bare[l]);
        }
        let mut vecs = false;
        for bi in 0..b.blocks_len() {
            let blk = b.block(bi as u32);
            for si in 0..blk.stmt_len {
                let s = b.stmt(blk.stmt_start + si);
                if s.kind == ir::ST_ASSIGN {
                    let pl = b.place(s.place);
                    let rv = b.rvalue(s.rvalue);
                    let vcast = rv.kind == ir::RV_CAST && rv.b == ir::CAST_SIMD_ARRAY;
                    vecs = vecs || vcast;
                    if pl.proj_len == 0 {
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
        let mut mem_taint = self.bget();
        let mut any = false;
        for l in 0..n {
            let single = !*blocked.at(l) && *ndef.at(l) == 1 && *def_rv.at(l) != ir::IR_NONE;
            let t = single && self.rvalue_reads_mem(b, *def_rv.at(l));
            any = any || t;
            mem_taint.push(t);
        }
        {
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
                for l in 0..n {
                    if !*blocked.at(l) && *ndef.at(l) == 1 && *def_rv.at(l) != ir::IR_NONE {
                        mem_taint.set(l, true);
                    }
                }
            }
        }
        let mut rd = self.uget();
        rd.resize_default(b.stmts_len() + b.blocks_len());
        let mut multi = false;
        let mut rset = self.uget();
        rset.resize_default(n);
        // Walk each candidate's defining block from def to use to verify no intervening memory/trap hazard.
        for l in 0..n {
            let ls = b.local(l as u32).storage;
            let pattern = b.local(l as u32).dkind == ir::LK_PATTERN;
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
            if self.cap_on && l as u32 >= self.cap_base && l as u32 < b.returns + b.args {
                continue;
            }
            let scalar = self.is_scalar(b, b.local(l as u32).ty);
            let bd = *def_blk.at(l);
            let di = *def_idx.at(l);
            let blk = b.block(bd);
            let drv = *def_rv.at(l);
            let reads_mem = *mem_taint.at(l);
            let mut traps = false;
            let mut rall = false;
            let mut rs_on = false;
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
                    if (scalar || b.rvalue(s2.rvalue).kind == ir::RV_USE && self.arr_n(b, b.local(l as u32).ty) < 0) && (rd[rs] & RD_NEW) == 0 {
                        self.sx_inline.set(l, drv);
                        multi = multi || rd[rs] != 0;
                        rd.set(rs, rd[rs] + 1);
                    }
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
        if b.returns > 1 {
            for l in 0..b.returns as usize {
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
        // Detect multi-return, vector-lane, and folded-address (`&x.f`) candidates safe to inline.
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
            self.vec_literals(b);
            self.vec_fusion(b);
        }
        if multi || vecs || b.returns > 1 {
            self.one_panic_per_reader(b, &def_idx, &rd, vecs);
        }
        self.uput(rd);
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

    pub(module) fn wx_build(self: &mut Self, b: &ir::CoreBody) {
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

    pub(module) fn compute_loop_inline(self: &mut Self, b: &ir::CoreBody, cf: &cfl::CFlow) {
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
            let o = b.operand(rv.a);
            return o.kind == ir::OP_CONST || b.place(o.data).base != dst;
        }
        if !found || !self.vec_rv(b, &rv) && !(rv.kind == ir::RV_CAST && rv.b == ir::CAST_SIMD_ARRAY) {
            return false;
        }
        if rv.kind != ir::RV_SIMD {
            return true;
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

    pub(module) fn fusable_init_rvalue(self: &Self, b: &ir::CoreBody, rv: &ir::Rvalue) bool {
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
        if k == ir::RV_INTRINSIC && (ir::is_check(rv.c) || rv.c == ir::IN_SIZEOF || rv.c == ir::IN_ALIGNOF) {
            return true;
        }
        if k == ir::RV_CLOSURE {
            return !self.closure_has_array_cap(b, rv);
        }
        return false;
    }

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

    const fn index_read_past_outer_loop(b: &ir::CoreBody, cf: &cfl::CFlow, init: u32) bool {
        let t = b.block(init).term;
        let mut h = init;
        let mut outer = *cf.loop_of.at(init as usize);
        if t.kind == ir::TM_GOTO && *cf.is_header.at((*cf.thread.at(t.t0 as usize)) as usize) {
            h = *cf.thread.at(t.t0 as usize);
            outer = *cf.loop_parent.at(h as usize);
        }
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

    // Identify locals initialized once at block entry that can fuse their C declaration with their
    // first assignment (`T _l = expr;` instead of hoisting an uninitialized declaration at function top).
    pub(module) fn compute_fusion(self: &mut Self, b: &ir::CoreBody, cf: &cfl::CFlow) {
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
                        src = b.operand(rv0.a).data;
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

    pub(module) fn stmt_emits(self: &mut Self, b: &ir::CoreBody, s: &ir::Statement) bool {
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

    pub(module) fn compute_call_fwd(self: &mut Self, b: &ir::CoreBody, cf: &cfl::CFlow) {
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
        let mut esc = self.bget();
        bad.resize_default(n);
        ncall.resize_default(n);
        esc.resize_default(n);
        for l in 0..n {
            bad.set(l, self.sx_uses[l] != self.sx_bare[l] + self.sx_deref[l]);
        }
        for si in 0..b.stmts_len() {
            let s = b.stmt(si as u32);
            if s.kind == ir::ST_ASSIGN {
                if !self.is_coalesced_store(b, &s) {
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
            {
                if self.arr_n(b, b.local(root).ty) > 0 {
                    continue;
                }
            }
            let scalar = self.is_scalar(b, b.local(root).ty);
            let mut before = false;
            let mut used = false;
            for si in 0..cblk.stmt_len {
                let s = b.stmt(cblk.stmt_start + si);
                if s.kind == ir::ST_ASSIGN && self.rvalue_reads_call_use(b, s.rvalue, root) {
                    if b.rvalue(s.rvalue).kind == ir::RV_REPEAT {
                        before = true;
                        break;
                    }
                    if !self.stmt_emits(b, &s) {
                        if assert_use && scalar && self.is_inlined_store(b, &s) {
                            used = true;
                        } else {
                            before = true;
                        }
                        break;
                    }
                    used = (scalar || b.rvalue(s.rvalue).kind == ir::RV_USE) && self.fwd_keeps(b, &s, root, &esc);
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

    pub(module) fn untyped_ret_struct(self: &mut Self, b: &ir::CoreBody, l: u32, sym: &mut String) bool {
        return !self.pack_void(b, l) && self.untyped_ret_struct_d(b, l, sym, 0);
    }

    pub(module) fn pack_void(self: &mut Self, b: &ir::CoreBody, l: u32) bool {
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
            let mut dm0 = b.module;
            let mut dt0 = TYPE_NONE;
            let mut st0: u32 = 0;
            if self.dyn_recv_of(b, &tm, &mut dm0, &mut dt0, &mut st0) != ir::IR_NONE {
                let mut gdt0 = dt0;
                if !self.mg.ground(dm0, dt0, dm0, &mut gdt0) {
                    return false;
                }
                let mut it = TyInstance { decl: NODE_NONE };
                if !self.dyn_iface_inst(dm0, gdt0, tm.callee, &mut it) {
                    return false;
                }
                let ifn = self.p().module_ast_const(it.module).ext(it.decl).interface_def;
                let mut nb = self.mg.push_generics(it.module, ifn.generics, dm0, &it);
                let fg = ca.ext(tm.callee.node).function.generics;
                let own = fg.len;
                let tn = pick(own < tm.targs_len, own, tm.targs_len);
                for k in 0..tn {
                    let at = b.targ_pool[(tm.targs_start + tm.targs_len - tn + k) as usize];
                    self.mg.push_sub(tm.callee.module, ca.list(fg)[(own - tn + k) as usize], b.module, at);
                }
                nb += tn as usize;
                let mut tys = Vector::<TypeId>::new();
                let mut raw_rtys = Vector::<TypeId>::new();
                let mut rtys = Vector::<TypeId>::new();
                let ok = self.slot_types(
                    tm.callee.module,
                    ca.ext(tm.callee.node).function.params,
                    ca.ext(tm.callee.node).function.returns,
                    1,
                    &mut tys,
                    &mut raw_rtys,
                ) && self.dyn_erase_rtys(
                    tm.callee.module,
                    &raw_rtys,
                    DefId { module: it.module, node: it.decl },
                    dm0,
                    gdt0,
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

    pub(module) fn untyped_local_ty(self: &Self, b: &ir::CoreBody, l: u32) TypeId {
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
}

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
