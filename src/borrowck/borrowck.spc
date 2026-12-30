// Borrow-checker pipeline stage extending `TypeChecker`, run after whole-package typing. Owns
// declaration-level lifetime checks (elision, aggregate field lifetimes, modular return lifetimes)
// and per-body flow analysis (`bc_fn`), which lowers each body to Core IR, replays its event tape,
// and dispatches Core IR loan/move analysis (`borrowck::flow_ir`). Reads callee resolutions from
// the typechecker's `call_info` side table without re-deriving them.
import lexer::token as tok;
import ast::ast as *;
import typechecker::typechecker as tc;
import typechecker::typechecker as *;
import borrowck::facts as bfx;
import borrowck::flow_ir as bfi;
import ir::lower as irl;
import ir::core as ir;
import utils::errors as diag;
import utils::diag_codes as dc;

const BC_MOVED_CAP: u32 = 1024;
const BC_TABLE_CAP: u32 = 256;

@always_inline
const fn rep_bm(st: &mut bfi::RepSt) u32 {
    return st.bms.pop().unwrap_or(0);
}

fn rep_flow_push(t: &mut tc::TypeChecker, st: &mut bfi::RepSt) {
    let d = st.fdepth;
    if st.pre.len() <= d {
        st.pre.push(
            FlowState {
                moved: Vector::<NodeId>::new(),
                late: Vector::<NodeId>::new(),
                borrows: Vector::<Borrow>::new(),
            },
        );
        st.acc.push(
            FlowState {
                moved: Vector::<NodeId>::new(),
                late: Vector::<NodeId>::new(),
                borrows: Vector::<Borrow>::new(),
            },
        );
    }
    t.tc_flow_save(st.pre.index_mut(d));
    t.tc_flow_clear(st.acc.index_mut(d));
    st.fdepth = d + 1;
}

extend tc::TypeChecker {
    pub(package) fn borrowck_solo(self: &mut Self) {
        let mut ow = bfx::Owner::new(self.package);
        let mut ctx = bfi::BorrowCtx::new();
        self.borrowck(&mut ow, &mut ctx);
    }

    /// Run borrow checking over the current module's items using shared `ow` and `ctx` pools.
    pub(package) fn borrowck(self: &mut Self, ow: &mut bfx::Owner, ctx: &mut bfi::BorrowCtx) {
        let tp = ctx.st.pr.start();
        if self.pkg().co_state == 0 || self.pkg().cancel_state == 0 {
            // Safety: `borrowck` holds exclusive pipeline access to `self.package` before any parallel body work.
            unsafe (&mut *self.package).reach_compute();
        }
        ctx.st.pr.stop(bfi::BP_REACH, tp);
        let items = self.ast_ref().at_const(self.ast_ref().root).as_data.program.items;
        let mut bodies = Vector::<irl::Lowerer>::new();
        for i in 0..items.len {
            let id = self.ast_ref().list(items)[i as usize];
            self.bc_item(id, ow, ctx, &mut bodies);
        }
        let mut file: str = "";
        if self.cur_module() as usize < self.pkg_count() {
            file = self.pkg().modules[self.cur_module() as usize].file.as_str();
        }
        let ts = ctx.st.pr.start();
        self.errors.finalize(self.source, file);
        ctx.st.pr.stop(bfi::BP_SETUP, ts);
    }

    pub(package) fn bc_item(
        self: &mut Self,
        id: NodeId,
        ow: &mut bfx::Owner,
        ctx: &mut bfi::BorrowCtx,
        bodies: &mut Vector<irl::Lowerer>,
    ) {
        let nk = self.ast_ref().at_const(id).kind;
        switch nk {
            NODE_FUNCTION => {
                if self.pkg().has_gen_syntax {
                    let ext = self.ast_ref().container_of(id);
                    if ext != NODE_NONE && self.pkg().is_gen_tmpl_ext(self.cur_module(), ext) {
                        return;
                    }
                }
                let err_before = self.errors.errors.len();
                self.bc_fn(id, ow, ctx, bodies);
                let mut ret_local = false;
                for ei in err_before..self.errors.errors.len() {
                    let d = self.errors.errors.at(ei);
                    if d.code == dc::RETURNING_POINTER_REFERENCE_WHICH_DOES_NOT || d.code == dc::ESCAPING_BORROW && d.msg.contains(
                        "which does not outlive the call",
                    ) {
                        ret_local = true;
                        break;
                    }
                }
                if !ret_local {
                    let td = ctx.st.pr.start();
                    self.tc_check_elision(id);
                    ctx.st.pr.stop(bfi::BP_DECL, td);
                }
            },
            NODE_STRUCT | NODE_ENUM => {
                let td = ctx.st.pr.start();
                let agg = self.ast_ref().ext_agg(id);
                if agg.is_generative {
                    ctx.st.pr.stop(bfi::BP_DECL, td);
                    return;
                }
                self.tc_check_field_lifetimes(id, agg.members);
                if agg.generics.len == 0 {
                    let _ = self.tc_size_limit(self.named_type_of(self.cur_module(), id), self.name_span(agg.name));
                }
                ctx.st.pr.stop(bfi::BP_DECL, td);
            },
            NODE_EXTEND => {
                if self.pkg().is_gen_tmpl_ext(self.cur_module(), id) {
                    return;
                }
                self.bc_check_assoc_lifetimes(id);
                let ms = self.ast_ref().ext(id).extend_def.items;
                for j in 0..ms.len {
                    self.bc_item(self.ast_ref().list(ms)[j as usize], ow, ctx, bodies);
                }
            },
            NODE_INTERFACE => {
                let ms = self.ast_ref().ext(id).interface_def.items;
                for j in 0..ms.len {
                    let f = self.ast_ref().list(ms)[j as usize];
                    if self.ast_ref().at_const(f).kind == NodeKind::NODE_FUNCTION && self.ast_ref().ext(f).function.body != NODE_NONE {
                        self.bc_fn(f, ow, ctx, bodies);
                    }
                }
            },
            _ => {},
        }
    }

    pub(package) fn bc_check_assoc_lifetimes(self: &mut Self, id: NodeId) {
        let ed = self.ast_ref().ext_extend(id);
        if ed.interface_type == NODE_NONE {
            return;
        }
        let m = self.cur_module();
        let lts = self.ast_ref().lifetimes_of(id);
        for k in 0..lts.len {
            let nm = self.tc_lt_name_in(m, self.ast_ref().list(lts)[k as usize]);
            if nm.end <= nm.start || self.bc_names_lt(m, ed.target_type, nm, 0) || self.bc_names_lt(
                m,
                ed.interface_type,
                nm,
                0,
            ) {
                continue;
            }
            for j in 0..ed.items.len {
                let it = self.ast_ref().at_const(self.ast_ref().list(ed.items)[j as usize]);
                if it.kind == NodeKind::NODE_TYPE_ALIAS && self.bc_names_lt(m, it.as_data.type_alias.ty, nm, 0) {
                    self.errors.emit_span(
                        dc::LIFETIME_EXTEND_NAMED_ASSOCIATED_TYPE_BUT,
                        nm,
                        format(
                            "the lifetime {} of this extend is named by an associated type but appears neither in its target nor in its interface's arguments",
                            diag::span_str(self.source, nm.start, nm.end),
                        ),
                    );
                    break;
                }
            }
        }
    }

    pub(package) fn tc_check_elision(self: &mut Self, fnid: NodeId) {
        let fnd = self.ast_ref().ext(fnid).function;
        if fnd.returns.len == 0 || self.tc_elision_source(fnid) >= 0 {
            return;
        }
        for i in 0..fnd.returns.len {
            let r = self.ast_ref().list(fnd.returns)[i as usize];
            let rt = self.ast_ref().slot_type_node(r);
            if !self.tc_has_elided_lt(self.cur_module(), rt, 0) {
                continue;
            }
            let sp = self.ast_ref().at_const(rt).span;
            self.errors.emit_span(
                dc::MISSING_LIFETIME_SPECIFIER_RETURN_TYPE_BORROWS,
                sp,
                format(
                    "missing lifetime specifier: this return type borrows, but which input it borrows from cannot be inferred",
                ),
            );
            self.errors.note(
                format(
                    "name it, e.g. `fn f<'a>(x: &'a T, y: &U) &'a T`; elision only applies with a `self` receiver or exactly one borrowing input",
                ),
            );
        }
    }

    pub(package) fn tc_elision_source(self: &mut Self, fnid: NodeId) i32 {
        let params = self.ast_ref().ext(fnid).function.params;
        let mut inputs: i32 = 0;
        let mut src: i32 = -1;
        for i in 0..params.len {
            let pid = self.ast_ref().list(params)[i as usize];
            let c = self.tc_count_lt_positions(self.cur_module(), self.ast_ref().at_const(pid).as_data.parameter.ty, 0);
            if i == 0 && c != 0 && span_is(
                self.source,
                self.name_span(self.ast_ref().at_const(pid).as_data.parameter.name),
                "self",
            ) {
                return 0;
            }
            if c != 0 {
                src = i as i32;
            }
            inputs = inputs + c;
        }
        return pick(inputs == 1, src, -1);
    }

    pub(package) fn tc_count_lt_positions(self: &mut Self, m: ModuleId, tyn: NodeId, depth: i32) i32 {
        if tyn == NODE_NONE || depth > 6 {
            return 0;
        }
        let n = self.mod_ast_ref(m).at_const(tyn);
        if n.has_lt_slot() {
            return 1 + self.tc_count_lt_positions(m, n.as_data.indirect_type.ty, depth + 1);
        }
        if n.kind == NodeKind::NODE_ARRAY_TYPE {
            return self.tc_count_lt_positions(m, n.as_data.array_type.element, depth + 1);
        }
        if n.kind == NodeKind::NODE_TUPLE_TYPE {
            let mut c: i32 = 0;
            let es = n.as_data.array_literal.elements;
            for i in 0..es.len {
                c = c + self.tc_count_lt_positions(m, self.mod_ast_ref(m).list(es)[i as usize], depth + 1);
            }
            return c;
        }
        if n.kind != NodeKind::NODE_TYPE_PATH {
            return 0;
        }
        let mut c: i32 = 0;
        let dd = self.mod_ast_ref(m).resolution_def(tyn);
        if dd.node != NODE_NONE {
            c = self.mod_ast_ref(dd.module).lifetimes_of(dd.node).len as i32;
        }
        let args = self.mod_ast_ref(m).at_const(tyn).as_data.type_path.args;
        for i in 0..args.len {
            let aid = self.mod_ast_ref(m).list(args)[i as usize];
            if self.mod_ast_ref(m).at_const(aid).kind != NodeKind::NODE_LIFETIME {
                c = c + self.tc_count_lt_positions(m, aid, depth + 1);
            }
        }
        return c;
    }

    pub(package) fn tc_has_elided_lt(self: &mut Self, m: ModuleId, tyn: NodeId, depth: i32) bool {
        if tyn == NODE_NONE || depth > 6 {
            return false;
        }
        let n = self.mod_ast_ref(m).at_const(tyn);
        if n.has_lt_slot() {
            if self.tc_span_empty(self.tc_lt_name_in(m, n.as_data.indirect_type.lifetime)) {
                return true;
            }
            return self.tc_has_elided_lt(m, n.as_data.indirect_type.ty, depth + 1);
        }
        if n.kind == NodeKind::NODE_ARRAY_TYPE {
            return self.tc_has_elided_lt(m, n.as_data.array_type.element, depth + 1);
        }
        if n.kind == NodeKind::NODE_TUPLE_TYPE {
            let es = n.as_data.array_literal.elements;
            for i in 0..es.len {
                if self.tc_has_elided_lt(m, self.mod_ast_ref(m).list(es)[i as usize], depth + 1) {
                    return true;
                }
            }
            return false;
        }
        if n.kind != NodeKind::NODE_TYPE_PATH {
            return false;
        }
        let args = self.mod_ast_ref(m).at_const(tyn).as_data.type_path.args;
        let mut nlt: i32 = 0;
        for i in 0..args.len {
            let aid = self.mod_ast_ref(m).list(args)[i as usize];
            if self.mod_ast_ref(m).at_const(aid).kind == NodeKind::NODE_LIFETIME && !self.tc_span_empty(
                self.tc_lt_name_in(m, aid),
            ) {
                nlt = nlt + 1;
            }
        }
        let dd = self.mod_ast_ref(m).resolution_def(tyn);
        if dd.node != NODE_NONE && self.mod_ast_ref(dd.module).lifetimes_of(dd.node).len as i32 > nlt && !self.tc_path_is_self(
            m,
            tyn,
        ) {
            return true;
        }
        for i in 0..args.len {
            let aid = self.mod_ast_ref(m).list(args)[i as usize];
            if self.mod_ast_ref(m).at_const(aid).kind != NodeKind::NODE_LIFETIME && self.tc_has_elided_lt(
                m,
                aid,
                depth + 1,
            ) {
                return true;
            }
        }
        return false;
    }

    pub(package) fn tc_check_field_lifetimes(self: &mut Self, decl: NodeId, members: NodeList) {
        let is_tuple = self.ast_ref().ext_agg(decl).is_tuple;
        for i in 0..members.len {
            let mid = self.ast_ref().list(members)[i as usize];
            let tn = self.ast_ref().member_type_node(mid, is_tuple);
            if tn == NODE_NONE {
                continue;
            }
            self.tc_check_ref_lifetime_named(tn, 0);
        }
    }

    pub(package) fn tc_check_ref_lifetime_named(self: &mut Self, tyn: NodeId, depth: i32) {
        if tyn == NODE_NONE || depth > 6 {
            return;
        }
        let n = *self.ast_ref().at_const(tyn);
        if n.has_lt_slot() {
            if self.tc_lt_elided(n.as_data.indirect_type.lifetime) {
                let sp = n.span;
                self.errors.emit_span(
                    dc::MISSING_LIFETIME_SPECIFIER_STORED_TYPE_MUST,
                    sp,
                    format(
                        "missing lifetime specifier: a {} stored in a type must name a lifetime the type declares",
                        pick(n.kind == NodeKind::NODE_SLICE_TYPE, "slice", "reference"),
                    ),
                );
                self.errors.note(
                    format("declare one and use it, e.g. `struct S<'a> { r: &'a i32 }`, or borrow for `'static`"),
                );
            }
            self.tc_check_ref_lifetime_named(n.as_data.indirect_type.ty, depth + 1);
            return;
        }
        if n.kind == NodeKind::NODE_ARRAY_TYPE {
            self.tc_check_ref_lifetime_named(n.as_data.array_type.element, depth + 1);
            return;
        }
        if n.kind == NodeKind::NODE_TUPLE_TYPE {
            let es = n.as_data.array_literal.elements;
            for i in 0..es.len {
                self.tc_check_ref_lifetime_named(self.ast_ref().list(es)[i as usize], depth + 1);
            }
            return;
        }
        if n.kind == NodeKind::NODE_TYPE_PATH {
            let dd = self.ast_ref().resolution_def(tyn);
            let args = self.ast_ref().at_const(tyn).as_data.type_path.args;
            let mut named = false;
            for j in 0..args.len {
                let aid = self.ast_ref().list(args)[j as usize];
                if self.ast_ref().at_const(aid).kind != NodeKind::NODE_LIFETIME {
                    self.tc_check_ref_lifetime_named(aid, depth + 1);
                    continue;
                }
                named = named || !self.tc_lt_elided(aid);
            }
            if !named && dd.node != NODE_NONE && self.mod_ast_ref(dd.module).lifetimes_of(dd.node).len != 0 && !self.tc_path_is_self(
                self.cur_module(),
                tyn,
            ) {
                let sp = n.span;
                self.errors.emit_span(
                    dc::MISSING_LIFETIME_SPECIFIER_FIELD_S_TYPE,
                    sp,
                    format(
                        "missing lifetime specifier: this field's type borrows, so it must name the lifetime it borrows for",
                    ),
                );
            }
        }
    }

    const fn tc_lt_elided(self: &Self, lt: NodeId) bool {
        return self.tc_span_empty(self.tc_lt_name(lt));
    }

    pub(package) const fn borrow_mark(self: &Self) u32 {
        return self.nborrows;
    }

    @cold
    fn bc_flow_limit(self: &mut Self, what: str, cap: u32) {
        let sp = self.name_span(self.ast_ref().ext_name(self.icx.current_fn));
        let msg = format("this function exceeds the borrow checker's limit of {} {}", cap, what);
        for k in self.err_wm..self.errors.errors.len() {
            if self.errors.errors[k].start == sp.start && self.errors.errors[k].msg.equals(&msg) {
                return;
            }
        }
        self.errors.emit_span(dc::BORROW_CHECK_LIMIT, sp, msg);
        self.errors.note(format("this is a compiler limitation; split the function into smaller functions"));
    }

    pub(package) fn borrow_push(self: &mut Self, root: NodeId, kind: u8, place: NodeId, origin: NodeId) bool {
        if self.nborrows >= BC_TABLE_CAP {
            self.bc_flow_limit("live borrows", BC_TABLE_CAP);
            return false;
        }
        let k = self.nborrows;
        self.borrows[k as usize] = Borrow {
            root: root,
            place: place,
            kind: kind,
            region: self.scope_depth as u16,
            origin: origin,
            binding: NODE_NONE,
        };
        self.nborrows = k + 1;
        return true;
    }

    fn borrow_push_bound(self: &mut Self, b: Borrow, binding: NodeId, region: u16) {
        if self.borrow_push(b.root, b.kind, b.place, b.origin) {
            let k = self.nborrows - 1;
            self.borrows[k as usize].binding = binding;
            self.borrows[k as usize].region = region;
        }
    }

    fn bc_push_moved(self: &mut Self, decl: NodeId) {
        if self.nmoved >= BC_MOVED_CAP {
            self.bc_flow_limit("moved bindings", BC_MOVED_CAP);
            return;
        }
        let k = self.nmoved;
        self.moved[k as usize] = decl;
        self.nmoved = k + 1;
        self.ms_bit_set(decl);
    }

    pub(package) fn borrow_create(self: &mut Self, place: NodeId, kind: u8, origin: NodeId) {
        let root = self.borrow_place_root(place);
        if root == NODE_NONE {
            return;
        }
        if !self.borrow_report_conflict(place, kind, origin) {
            self.borrow_push(root, kind, place, origin);
        }
    }

    pub(package) const fn borrow_release_to(self: &mut Self, mark: u32) {
        if self.nborrows <= mark {
            return;
        }
        let mut w = mark;
        let mut i = mark;
        while i < self.nborrows {
            if self.borrows[i as usize].binding != NODE_NONE {
                self.borrows[w as usize] = self.borrows[i as usize];
                w = w + 1;
            }
            i = i + 1;
        }
        self.nborrows = w;
    }

    pub(package) const fn borrow_tombstone_at(self: &mut Self, i: u32) {
        self.borrows[i as usize].root = NODE_NONE;
        self.borrows[i as usize].binding = NODE_NONE;
    }

    pub(package) const fn borrow_erase_origin(self: &mut Self, origin: NodeId) {
        if origin == NODE_NONE {
            return;
        }
        for i in 0..self.nborrows {
            if self.borrows[i as usize].origin == origin {
                self.borrow_tombstone_at(i);
            }
        }
    }

    pub(package) fn borrow_report_conflict(self: &mut Self, place: NodeId, kind: u8, origin: NodeId) bool {
        let root = self.borrow_place_root(place);
        if root == NODE_NONE {
            return false;
        }
        for i in 0..self.nborrows {
            let b = self.borrows[i as usize];
            if b.root != root || kind == BORROW_SHARED && b.kind == BORROW_SHARED || !self.places_overlap(
                place,
                b.place,
            ) {
                continue;
            }
            if i >= self.tc_twophase_wm && b.kind == BORROW_SHARED && b.binding == NODE_NONE {
                continue;
            }
            if self.borrow_dead_after(b, origin) {
                self.borrow_tombstone_at(i);
                continue;
            }
            return true;
        }
        return false;
    }

    pub(package) fn borrow_conflicting_write(self: &mut Self, place: NodeId, after: NodeId) bool {
        let root = self.borrow_place_root(place);
        if root == NODE_NONE {
            return false;
        }
        for i in 0..self.nborrows {
            let b = self.borrows[i as usize];
            if b.root != root || b.kind != BORROW_SHARED || b.binding == NODE_NONE || !self.places_overlap(
                place,
                b.place,
            ) {
                continue;
            }
            if self.borrow_dead_after(b, after) {
                self.borrow_tombstone_at(i);
                continue;
            }
            return true;
        }
        return false;
    }

    pub(package) fn borrow_transfer_ref(self: &mut Self, init: NodeId, binding: NodeId) {
        let e = self.ast_ref().peel(init, false);
        if self.ast_ref().at_const(e).kind != NodeKind::NODE_IDENTIFIER {
            return;
        }
        let rd = self.ast_ref().resolution_def(e);
        if rd.node == NODE_NONE || rd.module != self.cur_module() {
            return;
        }
        let n0 = self.nborrows;
        let region = self.tc_binding_depth(binding) as u16;
        let mut moved = false;
        for i in 0..n0 {
            if self.borrows[i as usize].binding == rd.node {
                if self.borrows[i as usize].kind == BORROW_MUT {
                    self.borrows[i as usize].binding = binding;
                    self.borrows[i as usize].region = region;
                    moved = true;
                } else {
                    self.borrow_push_bound(self.borrows[i as usize], binding, region);
                }
            }
        }
        if moved && !self.is_moved(rd.node) {
            self.bc_push_moved(rd.node);
        }
    }

    pub(package) fn borrow_dead_after(self: &mut Self, b: Borrow, after: NodeId) bool {
        if b.binding == NODE_NONE {
            return false;
        }
        if self.loop_depth != 0 && !self.tc_binding_in_innermost_loop(b.binding) {
            return false;
        }
        let bn = self.ast_ref().at_const(b.binding);
        if bn.kind == NodeKind::NODE_LET && self.ast_ref().at_const(bn.as_data.let_stmt.name).kind == NodeKind::NODE_PATTERN_TUPLE {
            return false;
        }
        for i in 0..self.nborrows {
            if self.borrows[i as usize].binding != b.binding && self.place_through_binding(
                self.borrows[i as usize].place,
            ) == b.binding {
                return false;
            }
        }
        if !self.last_use_built {
            self.tc_build_last_use();
        }
        if self.last_use_at(b.binding as usize) > after {
            return false;
        }
        return true;
    }

    pub(package) fn borrow_nll_drop(self: &mut Self, block_id: NodeId, stmt_id: NodeId) {
        if self.nborrows == 0 {
            return;
        }
        let mut keep = Keep256 {};
        for k in 0..self.nborrows {
            keep[k as usize] = true;
            let b = self.borrows[k as usize];
            if b.binding != NODE_NONE && b.region == self.scope_depth as u16 {
                let bn = self.ast_ref().at_const(b.binding);
                let tuple = bn.kind == NodeKind::NODE_LET && self.ast_ref().at_const(bn.as_data.let_stmt.name).kind == NodeKind::NODE_PATTERN_TUPLE;
                if !tuple {
                    keep[k as usize] = false;
                    let mut nid = stmt_id + 1;
                    while nid < block_id && !keep[k as usize] {
                        let rd = self.ast_ref().resolution_def(nid);
                        keep[k as usize] = rd.node == b.binding && rd.module == self.cur_module();
                        nid = nid + 1;
                    }
                }
            }
        }
        let mut kk = self.nborrows as i32 - 1;
        while kk >= 0 {
            if keep[kk as usize] {
                let thru = self.place_through_binding(self.borrows[kk as usize].place);
                if thru != NODE_NONE {
                    for j in 0..self.nborrows {
                        if self.borrows[j as usize].binding == thru {
                            keep[j as usize] = true;
                        }
                    }
                }
            }
            kk = kk - 1;
        }
        let mut w: u32 = 0;
        for k in 0..self.nborrows {
            if keep[k as usize] {
                self.borrows[w as usize] = self.borrows[k as usize];
                w = w + 1;
            }
        }
        self.nborrows = w;
    }

    pub(package) fn borrow_place_root(self: &mut Self, place: NodeId) NodeId {
        let mut steps = Steps16 {};
        let mut n: i32 = 0;
        return self.place_decompose(place, &mut steps, &mut n);
    }

    pub(package) fn borrow_escape_of_binding(self: &mut Self, binding: NodeId, depth: u32) i32 {
        if depth > 8 {
            return 0;
        }
        let mut esc: i32 = 0;
        for i in 0..self.nborrows {
            if self.borrows[i as usize].binding == binding {
                let e = self.place_escape(self.borrows[i as usize].place, depth);
                if e == 1 {
                    return 1;
                }
                if e != 0 {
                    esc = e;
                }
            }
        }
        return esc;
    }

    pub(package) const fn borrow_same(self: &Self, a: Borrow, b: Borrow) bool {
        return a.root == b.root && a.kind == b.kind && a.region == b.region && a.origin == b.origin;
    }

    pub(package) fn tc_flow_save(self: &Self, s: &mut FlowState) {
        s.moved.truncate(0);
        for i in 0..self.nmoved {
            s.moved.push(self.moved[i as usize]);
        }
        s.late.truncate(0);
        for i in 0..self.nlate {
            s.late.push(self.late[i as usize]);
        }
        s.borrows.truncate(0);
        for i in 0..self.nborrows {
            s.borrows.push(self.borrows[i as usize]);
        }
    }

    pub(package) fn tc_flow_set(self: &mut Self, s: &FlowState) {
        for i in 0..self.nmoved {
            self.ms_bit_clear(self.moved[i as usize]);
        }
        self.nmoved = s.moved.len() as u32;
        for i in 0..s.moved.len() {
            self.moved[i] = s.moved[i];
            self.ms_bit_set(s.moved[i]);
        }
        self.nlate = s.late.len() as u32;
        for i in 0..s.late.len() {
            self.late[i] = s.late[i];
        }
        self.nborrows = s.borrows.len() as u32;
        for i in 0..s.borrows.len() {
            self.borrows[i] = s.borrows[i];
        }
    }

    pub(package) fn tc_flow_clear(self: &Self, s: &mut FlowState) {
        s.moved.truncate(0);
        s.late.truncate(0);
        s.borrows.truncate(0);
    }

    pub(package) fn tc_flow_collect(self: &mut Self, acc: &mut FlowState) {
        'm: for i in 0..self.nmoved {
            for j in 0..acc.moved.len() {
                if acc.moved[j] == self.moved[i as usize] {
                    continue 'm;
                }
            }
            if acc.moved.len() < BC_MOVED_CAP as usize {
                acc.moved.push(self.moved[i as usize]);
            } else {
                self.bc_flow_limit("moved bindings", BC_MOVED_CAP);
            }
        }
        'l: for i in 0..self.nlate {
            for j in 0..acc.late.len() {
                if acc.late[j] == self.late[i as usize] {
                    continue 'l;
                }
            }
            if acc.late.len() < BC_TABLE_CAP as usize {
                acc.late.push(self.late[i as usize]);
            } else {
                self.bc_flow_limit("split-initialized bindings", BC_TABLE_CAP);
            }
        }
        'b: for i in 0..self.nborrows {
            for j in 0..acc.borrows.len() {
                if self.borrow_same(acc.borrows[j], self.borrows[i as usize]) {
                    continue 'b;
                }
            }
            if acc.borrows.len() < BC_TABLE_CAP as usize {
                acc.borrows.push(self.borrows[i as usize]);
            } else {
                self.bc_flow_limit("live borrows", BC_TABLE_CAP);
            }
        }
    }

    pub(package) fn tc_mark_move(self: &mut Self, expr0: NodeId) {
        if expr0 == NODE_NONE {
            return;
        }
        let expr = self.ast_ref().peel(expr0, false);
        let xk = self.ast_ref().at_const(expr).kind;
        let path_const = xk == NodeKind::NODE_MEMBER && self.ast_ref().at_const(expr).as_member().path;
        if xk != NodeKind::NODE_IDENTIFIER && !path_const {
            return;
        }
        let mut d = self.ast_ref().resolution_def(expr);
        if d.node == NODE_NONE && path_const {
            d = self.ast_ref().resolution_def(self.ast_ref().at_const(expr).as_data.member.member);
        }
        if d.node == NODE_NONE {
            return;
        }
        if d.module != self.cur_module() && d.module as usize >= self.pkg_count() {
            return;
        }
        if self.mod_ast_ref(d.module).at_const(d.node).kind != NodeKind::NODE_CONST {
            return;
        }
        let cd = self.mod_ast_ref(d.module).at_const(d.node).as_const_def();
        if !cd.is_static_mut && !cd.is_extern && self.tc_type_is_free(self.ast_ref().type_of(expr)) {
            let sp = self.ast_ref().at_const(expr).span;
            self.errors.emit_span(
                dc::CANNOT_MOVE_VALUE_OUT_CONST_BINDING,
                sp,
                format("cannot move a value out of a 'const' binding"),
            );
            self.errors.note(
                format(
                    "a constant of an owning type is read or borrowed, never moved: the copy would free storage the constant still owns",
                ),
            );
        }
    }

    pub(package) fn tc_unmark_move(self: &mut Self, decl: NodeId) {
        let mut i: u32 = 0;
        while i < self.nmoved {
            if self.moved[i as usize] == decl {
                self.nmoved = self.nmoved - 1;
                self.moved[i as usize] = self.moved[self.nmoved as usize];
                break;
            }
            i = i + 1;
        }
        let mut still = false;
        i = 0;
        while i < self.nmoved {
            if self.moved[i as usize] == decl {
                still = true;
                break;
            }
            i = i + 1;
        }
        if !still {
            self.ms_bit_clear(decl);
        }
    }

    pub(package) const fn is_moved(self: &Self, decl: NodeId) bool {
        let dk = self.ast_ref().dense(decl);
        let idx = dk >> 6;
        if idx >= self.moved_bits.len() {
            return false;
        }
        return (self.moved_bits[idx] >> (dk & 63) as u64 & 1u64) != 0u64;
    }

    pub(package) fn ms_bit_set(self: &mut Self, d: NodeId) {
        let dk = self.ast_ref().dense(d);
        let idx = dk >> 6;
        while self.moved_bits.len() <= idx {
            self.moved_bits.push(0u64);
        }
        self.moved_bits.set(idx, self.moved_bits[idx] | 1u64 << (dk & 63) as u64);
    }

    pub(package) const fn ms_bit_clear(self: &mut Self, d: NodeId) {
        let dk = self.ast_ref().dense(d);
        let idx = dk >> 6;
        if idx < self.moved_bits.len() {
            self.moved_bits.set(idx, self.moved_bits[idx] & ~(1u64 << (dk & 63) as u64));
        }
    }

    pub(package) fn tc_scope_exit(self: &mut Self) {
        let d = self.scope_depth;
        let mut w: u32 = 0;
        for i in 0..self.nborrows {
            let b = self.borrows[i as usize];
            if b.region as u32 >= d {
                continue;
            }
            if b.root != NODE_NONE && self.tc_root_is_reference(b.root) {
                self.borrows[w as usize] = self.borrows[i as usize];
                w = w + 1;
                continue;
            }
            if b.binding != NODE_NONE && b.root != NODE_NONE && self.tc_binding_depth(b.root) >= d {
                continue;
            }
            self.borrows[w as usize] = self.borrows[i as usize];
            w = w + 1;
        }
        self.nborrows = w;
        if self.scope_depth != 0 {
            self.scope_depth = self.scope_depth - 1;
        }
    }

    pub(package) fn tc_record_binding_depth(self: &mut Self, decl: NodeId) {
        if decl != NODE_NONE {
            self.binding_depth.insert(decl, self.scope_depth);
        }
    }

    pub(package) fn tc_binding_depth(self: &Self, decl: NodeId) u32 {
        if decl == NODE_NONE || self.ast_ref().at_const(decl).kind == NodeKind::NODE_PARAMETER {
            return 0;
        }
        switch self.binding_depth.get(&decl) {
            Some(v) => {
                return *v;
            },
            _ => {},
        }
        return 0;
    }

    pub(package) fn tc_binding_in_innermost_loop(self: &Self, binding: NodeId) bool {
        if self.nloops == 0 {
            return false;
        }
        return self.tc_binding_depth(binding) > self.loop_stack[(self.nloops - 1) as usize].depth;
    }

    pub(package) fn addr_escape_at(self: &mut Self, e0: NodeId, depth: u32) i32 {
        let e = self.ast_ref().peel(e0, true);
        let n = self.ast_ref().at_const(e);
        if n.kind == NodeKind::NODE_UNARY && n.as_unary().op == TokenType::Ampersand {
            return self.place_escape(n.as_data.unary.operand, depth);
        }
        if n.kind == NodeKind::NODE_IDENTIFIER && depth < BORROW_ESCAPE_MAX_DEPTH {
            let d = self.ast_ref().resolution_def(e);
            if d.module == self.cur_module() && d.node != NODE_NONE {
                let dn = self.ast_ref().at_const(d.node);
                let dt = self.ast_ref().type_of(d.node);
                if dt != TYPE_NONE && self.type_at(dt).kind == TypeKind::TYPE_REFERENCE {
                    return self.borrow_escape_of_binding(d.node, depth);
                }
                if dn.kind == NodeKind::NODE_LET && dn.as_data.let_stmt.value != NODE_NONE {
                    return self.addr_escape_at(dn.as_data.let_stmt.value, depth + 1);
                }
            }
        }
        return 0;
    }

    pub(package) fn place_escape(self: &mut Self, place: NodeId, depth: u32) i32 {
        let mut steps = Steps16 {};
        let mut ns: i32 = 0;
        let root = self.place_decompose(place, &mut steps, &mut ns);
        if root == NODE_NONE {
            return 0;
        }
        let mut thru = false;
        for i in 0..ns {
            if steps[i as usize].kind == PS_DEREF {
                thru = true;
            }
        }
        if thru {
            if self.ast_ref().at_const(root).kind == NodeKind::NODE_PARAMETER {
                return 0;
            }
            return self.borrow_escape_of_binding(root, depth + 1);
        }
        if self.ast_ref().at_const(root).kind == NodeKind::NODE_PARAMETER {
            return 2;
        }
        return 1;
    }

    pub(package) fn tc_collect_slot_lts(self: &mut Self, m: ModuleId, tyn: NodeId, out: &mut Spans8) i32 {
        if tyn == NODE_NONE {
            return 0;
        }
        let k = self.mod_ast_ref(m).at_const(tyn).kind;
        if self.mod_ast_ref(m).at_const(tyn).has_lt_slot() {
            out[0] = self.tc_lt_name_in(m, self.mod_ast_ref(m).at_const(tyn).as_data.indirect_type.lifetime);
            return 1;
        }
        let mut n = self.tc_collect_lt_args(m, tyn, out);
        if k != NodeKind::NODE_TYPE_PATH || self.tc_path_is_self(m, tyn) {
            return n;
        }
        let dd = self.mod_ast_ref(m).resolution_def(tyn);
        if dd.node == NODE_NONE {
            return n;
        }
        let nlt = self.mod_ast_ref(dd.module).lifetimes_of(dd.node).len as i32;
        while n < nlt && n as usize < out.len() {
            out[n as usize] = tok::Span { start: 0, end: 0 };
            n = n + 1;
        }
        return n;
    }

    pub(package) fn tc_return_dest_lifetime(self: &mut Self, m: ModuleId, ret_tyn: NodeId) tok::Span {
        let mut dest = Spans8 {};
        let n = self.tc_collect_slot_lts(m, ret_tyn, &mut dest);
        if n > 0 {
            return dest[0];
        }
        return tok::Span { start: 0, end: 0 };
    }

    pub(package) fn tc_check_return_lifetime(self: &mut Self, ow: &mut bfx::Owner, vid: NodeId, ret_tyn: NodeId) {
        let mut dest = Spans8 {};
        let nd = self.tc_collect_slot_lts(self.cur_module(), ret_tyn, &mut dest);
        if nd == 0 {
            return;
        }
        let ptyn = self.tc_returned_param_typenode(self.cur_module(), vid);
        if ptyn == NODE_NONE {
            return;
        }
        let mut src = Spans8 {};
        let ns = self.tc_collect_slot_lts(self.cur_module(), ptyn, &mut src);
        let mut n = nd;
        if ns < n {
            n = ns;
        }
        let mut vm: u64 = 0;
        if self.ast_ref().at_const(ret_tyn).kind == NodeKind::NODE_TYPE_PATH {
            let dd = self.ast_ref().resolution_def(ret_tyn);
            if dd.node != NODE_NONE {
                vm = ow.var_mask(dd.module, dd.node, 0);
            }
        }
        for i in 0..n {
            let mut d = dest[i as usize];
            if self.tc_span_empty(d) {
                let es = self.tc_elision_source(self.icx.current_fn);
                if es < 0 {
                    continue;
                }
                let params = self.ast_ref().ext(self.icx.current_fn).function.params;
                let etyn = self.ast_ref().at_const(self.ast_ref().list(params)[es as usize]).as_data.parameter.ty;
                let mut es_lts = Spans8 {};
                if etyn == ptyn || self.tc_collect_slot_lts(self.cur_module(), etyn, &mut es_lts) == 0 {
                    continue;
                }
                d = es_lts[0];
            }
            let v = bfx::Owner::var_slot(vm, i as u32);
            let co = v != 2;
            let contra = v == 2 || v == 3;
            if co && !self.tc_lifetime_outlives(src[i as usize], d) || contra && !self.tc_lifetime_outlives(
                d,
                src[i as usize],
            ) {
                self.tc_return_lifetime_diag(vid);
                return;
            }
        }
    }

    fn tc_return_lifetime_diag(self: &mut Self, vid: NodeId) {
        let sp = self.ast_ref().at_const(vid).span;
        let di = self.tc_region_diag(
            dc::RETURN_OUTLIVES,
            sp.start,
            sp.end - sp.start,
            format(
                "lifetime mismatch: the returned value's lifetime is not declared to outlive the return type's lifetime",
            ),
        );
        self.errors.note_at(
            di,
            format(
                "declare the relationship in the signature, e.g. add `'b: 'a` where the argument's lifetime must outlive the return",
            ),
        );
    }

    pub(package) const fn region_new(self: &mut Self) u32 {
        let r = self.region_next;
        self.region_next = r + 1;
        return r;
    }

    pub(package) fn region_reset(self: &mut Self, fnid: NodeId) {
        self.region_next = REGION_STATIC + 1;
        if fnid == NODE_NONE {
            return;
        }
        self.outlives.clear();
        for which in 0..2u32 {
            let lts = self.tc_scope_lts(fnid, which);
            for i in 0..lts.len {
                let lp = self.ast_ref().list(lts)[i as usize];
                let r = self.region_new();
                self.lt_region.insert(lp, r);
            }
        }
        for which in 0..2u32 {
            let lts = self.tc_scope_lts(fnid, which);
            for i in 0..lts.len {
                let lp = self.ast_ref().list(lts)[i as usize];
                let sup = self.tc_lt_region_of_name(self.tc_lt_name(lp));
                let bnds = self.ast_ref().ext(lp).generic_param.bounds;
                for b in 0..bnds.len {
                    let bid = self.ast_ref().list(bnds)[b as usize];
                    self.region_add_outlives(sup, self.tc_lt_region_of_name(self.tc_lt_name(bid)));
                }
            }
        }
        let ps = self.ast_ref().ext(fnid).function.params;
        for i in 0..ps.len {
            let ptn = self.ast_ref().at_const(self.ast_ref().list(ps)[i as usize]).as_data.parameter.ty;
            self.region_implied(ptn, 0);
        }
        let ext = self.enclosing(self.cur_module(), fnid, NodeKind::NODE_EXTEND);
        if ext != NODE_NONE {
            self.region_implied(self.ast_ref().ext(ext).extend_def.target_type, 0);
        }
        let wc = self.ast_ref().ext(fnid).function.where_clause;
        for w in 0..wc.len {
            let wp = self.ast_ref().at_const(self.ast_ref().list(wc)[w as usize]).as_data.where_predicate;
            if self.ast_ref().at_const(wp.ty).kind != NodeKind::NODE_LIFETIME {
                continue;
            }
            let sup = self.tc_lt_region_of_name(self.tc_lt_name(wp.ty));
            for b in 0..wp.bounds.len {
                let bid = self.ast_ref().list(wp.bounds)[b as usize];
                if self.ast_ref().at_const(bid).kind == NodeKind::NODE_LIFETIME {
                    self.region_add_outlives(sup, self.tc_lt_region_of_name(self.tc_lt_name(bid)));
                }
            }
        }
    }

    pub(package) fn tc_lt_region_of_name(self: &Self, name: tok::Span) u32 {
        if self.tc_span_empty(name) {
            return REGION_NONE;
        }
        if span_is(self.source, name, "'static") {
            return REGION_STATIC;
        }
        if self.icx.current_fn == NODE_NONE {
            return REGION_NONE;
        }
        let a = self.ast_ref();
        for which in 0..2u32 {
            let lts = self.tc_scope_lts(self.icx.current_fn, which);
            for i in 0..lts.len {
                let lp = a.list(lts)[i as usize];
                if spans_eq2(self.source, self.tc_lt_name(lp), self.source, name) {
                    switch self.lt_region.get(&lp) {
                        Some(v) => {
                            return *v;
                        },
                        _ => {},
                    }
                }
            }
        }
        return REGION_NONE;
    }

    pub(package) fn tc_scope_lts(self: &Self, fnid: NodeId, which: u32) NodeList {
        if which == 0 {
            return self.ast_ref().lifetimes_of(fnid);
        }
        let ext = self.enclosing(self.cur_module(), fnid, NodeKind::NODE_EXTEND);
        if ext == NODE_NONE {
            return NodeList { start: 0, len: 0 };
        }
        return self.ast_ref().lifetimes_of(ext);
    }

    fn region_implied(self: &mut Self, tyn: NodeId, depth: i32) {
        if tyn == NODE_NONE || depth > 6 {
            return;
        }
        let n = *self.ast_ref().at_const(tyn);
        if n.has_lt_slot() {
            self.region_implied(n.as_data.indirect_type.ty, depth + 1);
            return;
        }
        if n.kind == NodeKind::NODE_ARRAY_TYPE {
            self.region_implied(n.as_data.array_type.element, depth + 1);
            return;
        }
        let mut es = NodeList { start: 0, len: 0 };
        if n.kind == NodeKind::NODE_TUPLE_TYPE {
            es = n.as_data.array_literal.elements;
        } else if n.kind == NodeKind::NODE_TYPE_PATH {
            es = self.ast_ref().at_const(tyn).as_data.type_path.args;
        }
        for i in 0..es.len {
            let e = self.ast_ref().list(es)[i as usize];
            if self.ast_ref().at_const(e).kind != NodeKind::NODE_LIFETIME {
                self.region_implied(e, depth + 1);
            }
        }
        if n.kind != NodeKind::NODE_TYPE_PATH {
            return;
        }
        let d = self.ast_ref().path_def(tyn);
        if d.node == NODE_NONE {
            return;
        }
        let dk = self.mod_ast_ref(d.module).at_const(d.node).kind;
        let lts = self.mod_ast_ref(d.module).lifetimes_of(d.node);
        if dk != NodeKind::NODE_STRUCT && dk != NodeKind::NODE_ENUM || lts.len == 0 {
            return;
        }
        for i in 0..lts.len {
            let bs = self.mod_ast_ref(d.module).ext(self.mod_ast_ref(d.module).list(lts)[i as usize]).generic_param.bounds;
            for b in 0..bs.len {
                let bn = self.tc_lt_name_in(d.module, self.mod_ast_ref(d.module).list(bs)[b as usize]);
                if span_is(self.mod_src(d.module), bn, "'static") {
                    self.region_add_outlives(self.region_of_lt_arg(es, i), REGION_STATIC);
                    continue;
                }
                for j in 0..lts.len {
                    if spans_eq2(
                        self.mod_src(d.module),
                        self.tc_lt_name_in(d.module, self.mod_ast_ref(d.module).list(lts)[j as usize]),
                        self.mod_src(d.module),
                        bn,
                    ) {
                        self.region_add_outlives(self.region_of_lt_arg(es, i), self.region_of_lt_arg(es, j));
                    }
                }
            }
        }
    }

    fn region_of_lt_arg(self: &Self, es: NodeList, i: u32) u32 {
        let a = self.ast_ref();
        let mut k: u32 = 0;
        for x in 0..es.len {
            let e = a.list(es)[x as usize];
            if a.at_const(e).kind == NodeKind::NODE_LIFETIME {
                if k == i {
                    return self.tc_lt_region_of_name(self.tc_lt_name(e));
                }
                k += 1;
            }
        }
        return REGION_NONE;
    }

    pub(package) fn region_add_outlives(self: &mut Self, sup: u32, sub: u32) {
        if sup == REGION_NONE || sub == REGION_NONE || sup == sub {
            return;
        }
        self.outlives.push(sup as u64 << 32 | sub as u64);
    }

    /// Return true iff region `a` outlives region `b` (`'static` outlives all; equal or transitive).
    pub(package) const fn region_outlives(self: &Self, a: u32, b: u32) bool {
        if a == REGION_NONE || b == REGION_NONE {
            return false;
        }
        if a == b || a == REGION_STATIC {
            return true;
        }
        let mut stack = Regions32 {};
        let mut seen = Regions32 {};
        let mut ns: u32 = 0;
        let mut nseen: u32 = 0;
        stack[0] = a;
        ns = 1;
        while ns > 0 {
            ns = ns - 1;
            let cur = stack[ns as usize];
            if cur == b {
                return true;
            }
            let mut dup = false;
            for i in 0..nseen {
                if seen[i as usize] == cur {
                    dup = true;
                }
            }
            if dup {
                continue;
            }
            if nseen >= 32 {
                return false;
            }
            seen[nseen as usize] = cur;
            nseen = nseen + 1;
            for i in 0..self.outlives.len() {
                let e = self.outlives[i];
                if (e >> 32) as u32 != cur {
                    continue;
                }
                if ns >= 32 {
                    return false;
                }
                stack[ns as usize] = e as u32;
                ns = ns + 1;
            }
        }
        return false;
    }

    pub(package) fn tc_lifetime_outlives(self: &mut Self, src: tok::Span, dst: tok::Span) bool {
        if span_is(self.source, src, "'static") {
            return true;
        }
        if self.tc_span_empty(src) || self.tc_span_empty(dst) {
            return false;
        }
        if spans_eq2(self.source, src, self.source, dst) {
            return true;
        }
        return self.region_outlives(self.tc_lt_region_of_name(src), self.tc_lt_region_of_name(dst));
    }

    pub(package) fn tc_value_source_lifetime(self: &mut Self, value: NodeId) tok::Span {
        let p = self.tc_ident_ref_param(value);
        if p == NODE_NONE {
            return tok::Span { start: 0, end: 0 };
        }
        return self.tc_ref_typenode_lt(self.ast_ref().at_const(p).as_data.parameter.ty);
    }

    pub(package) fn tc_collect_lt_args(self: &Self, m: ModuleId, tyn: NodeId, out: &mut Spans8) i32 {
        if tyn == NODE_NONE || self.mod_ast_ref(m).at_const(tyn).kind != NodeKind::NODE_TYPE_PATH {
            return 0;
        }
        let args = self.mod_ast_ref(m).at_const(tyn).as_data.type_path.args;
        let mut n: i32 = 0;
        for i in 0..args.len {
            let aid = self.mod_ast_ref(m).list(args)[i as usize];
            if self.mod_ast_ref(m).at_const(aid).kind == NodeKind::NODE_LIFETIME && n as usize < out.len() {
                out[n as usize] = self.tc_lt_name_in(m, aid);
                n = n + 1;
            }
        }
        return n;
    }

    pub(package) fn tc_container_elem_lt(self: &Self, m: ModuleId, ptyn: NodeId) tok::Span {
        if ptyn == NODE_NONE {
            return tok::Span { start: 0, end: 0 };
        }
        let n = self.mod_ast_ref(m).at_const(ptyn);
        if n.kind == NodeKind::NODE_REFERENCE_TYPE {
            return self.tc_container_elem_lt(m, n.as_data.indirect_type.ty);
        }
        if n.kind == NodeKind::NODE_TYPE_PATH {
            let args = self.mod_ast_ref(m).at_const(ptyn).as_data.type_path.args;
            for i in 0..args.len {
                let aid = self.mod_ast_ref(m).list(args)[i as usize];
                if self.mod_ast_ref(m).at_const(aid).is_ref_type() {
                    return self.tc_lt_name_in(m, self.mod_ast_ref(m).at_const(aid).as_data.indirect_type.lifetime);
                }
            }
        }
        return tok::Span { start: 0, end: 0 };
    }

    pub(package) fn tc_ident_ref_param(self: &mut Self, arg0: NodeId) NodeId {
        let e = self.ast_ref().peel(arg0, true);
        if self.ast_ref().at_const(e).kind != NodeKind::NODE_IDENTIFIER {
            return NODE_NONE;
        }
        let d = self.ast_ref().resolution_def(e);
        if d.module != self.cur_module() || d.node == NODE_NONE || !self.tc_is_ref_param(d.node) {
            return NODE_NONE;
        }
        return d.node;
    }

    pub(package) fn tc_is_ref_param(self: &mut Self, node: NodeId) bool {
        if node == NODE_NONE {
            return false;
        }
        if self.ast_ref().at_const(node).kind != NodeKind::NODE_PARAMETER {
            return false;
        }
        let tyn = self.ast_ref().at_const(node).as_data.parameter.ty;
        if tyn == NODE_NONE {
            return false;
        }
        let t = self.lower_type_in(self.cur_module(), tyn);
        return t != TYPE_NONE && self.type_at(t).kind == TypeKind::TYPE_REFERENCE;
    }

    pub(package) fn tc_ref_arg_referent(self: &Self, arg0: NodeId) NodeId {
        let a = self.ast_ref();
        let e = a.peel(arg0, true);
        let n = a.at_const(e);
        if n.kind == NodeKind::NODE_UNARY && n.as_unary().op == TokenType::Ampersand {
            return self.tc_place_base_binding(n.as_data.unary.operand);
        }
        return self.tc_place_base_binding(e);
    }

    pub(package) fn tc_ref_covers_generic(self: &mut Self, elem: TypeId, vd: NodeId, vm: ModuleId) bool {
        if elem == TYPE_NONE {
            return false;
        }
        if self.type_at(elem).kind == TypeKind::TYPE_GENERIC && self.type_at(elem).as_data.decl == vd && self.type_at(
            elem,
        ).module == vm {
            return true;
        }
        let mut om: ModuleId = 0;
        let mut od = NODE_NONE;
        let mut gp = Defs8 {};
        let mut ga = Tys8 {};
        let mut gn: i32 = 0;
        if self.aggregate_of(self.strip(elem), &mut om, &mut od, &mut gp, &mut ga, &mut gn) {
            for gi in 0..gn {
                let g = ga[gi as usize];
                if self.type_at(g).kind == TypeKind::TYPE_GENERIC && self.type_at(g).as_data.decl == vd && self.type_at(
                    g,
                ).module == vm {
                    return true;
                }
            }
        }
        return false;
    }

    pub(package) fn tc_typenode_covers_lt(self: &Self, m: ModuleId, node: NodeId, lt: tok::Span) bool {
        if node == NODE_NONE || self.tc_span_empty(lt) {
            return false;
        }
        let n = self.mod_ast_ref(m).at_const(node);
        if n.has_lt_slot() {
            let rl = self.tc_lt_name_in(m, n.as_data.indirect_type.lifetime);
            if !self.tc_span_empty(rl) && spans_eq2(self.mod_src(m), rl, self.mod_src(m), lt) {
                return true;
            }
            return self.tc_typenode_covers_lt(m, n.as_data.indirect_type.ty, lt);
        }
        if n.kind == NodeKind::NODE_ARRAY_TYPE {
            return self.tc_typenode_covers_lt(m, n.as_data.array_type.element, lt);
        }
        let mut subs = NodeList { start: 0, len: 0 };
        if n.kind == NodeKind::NODE_TUPLE_TYPE {
            subs = n.as_data.array_literal.elements;
        } else if n.kind == NodeKind::NODE_TYPE_PATH {
            subs = self.mod_ast_ref(m).at_const(node).as_data.type_path.args;
        }
        for i in 0..subs.len {
            let aid = self.mod_ast_ref(m).list(subs)[i as usize];
            if self.mod_ast_ref(m).at_const(aid).kind == NodeKind::NODE_LIFETIME {
                if spans_eq2(self.mod_src(m), self.tc_lt_name_in(m, aid), self.mod_src(m), lt) {
                    return true;
                }
            } else if self.tc_typenode_covers_lt(m, aid, lt) {
                return true;
            }
        }
        return false;
    }

    pub(package) fn tc_mut_ref_invariant_elem(self: &mut Self, fmod: ModuleId, pn: NodeId) TypeId {
        let lt = self.decl_type_in(fmod, pn);
        if lt == TYPE_NONE || self.type_at(lt).kind != TypeKind::TYPE_REFERENCE || self.type_at(lt).qualifier != TypeQualifier::TYPE_QUAL_MUT as u8 {
            return TYPE_NONE;
        }
        let elem = self.type_at(lt).as_data.elem;
        if self.tc_type_mentions_generic(elem, 0) {
            return elem;
        }
        if self.tc_aggregate_has_invariant_param(elem) {
            return elem;
        }
        return TYPE_NONE;
    }

    pub(package) fn tc_aggregate_has_invariant_param(self: &mut Self, ty: TypeId) bool {
        let mut om: ModuleId = 0;
        let mut od = NODE_NONE;
        let mut gp = Defs8 {};
        let mut ga = Tys8 {};
        let mut gn: i32 = 0;
        if !self.aggregate_of(self.strip(ty), &mut om, &mut od, &mut gp, &mut ga, &mut gn) {
            return false;
        }
        let dd = DefId { module: om, node: od };
        let np = self.variance_nparams(dd);
        for i in 0..np {
            if self.variance_param(dd, i) == V_INVARIANT {
                return true;
            }
        }
        return false;
    }

    pub(package) fn tc_type_mentions_generic(self: &mut Self, ty: TypeId, depth: i32) bool {
        if ty == TYPE_NONE || depth > 6 {
            return false;
        }
        let k = self.type_at(ty).kind;
        if k == TypeKind::TYPE_GENERIC || k == TypeKind::TYPE_ASSOC {
            return true;
        }
        if k == TypeKind::TYPE_REFERENCE || k == TypeKind::TYPE_POINTER {
            return self.tc_type_mentions_generic(self.type_at(ty).as_data.elem, depth + 1);
        }
        if k == TypeKind::TYPE_ARRAY {
            return self.tc_type_mentions_generic(self.type_at(ty).as_data.arr.elem, depth + 1);
        }
        let mut om: ModuleId = 0;
        let mut od = NODE_NONE;
        let mut gp = Defs8 {};
        let mut ga = Tys8 {};
        let mut gn: i32 = 0;
        if !self.aggregate_of(self.strip(ty), &mut om, &mut od, &mut gp, &mut ga, &mut gn) {
            return false;
        }
        for gi in 0..gn {
            if self.tc_type_mentions_generic(ga[gi as usize], depth + 1) {
                return true;
            }
        }
        return false;
    }

    pub(package) fn tc_cross_tie(self: &mut Self, from_ref: NodeId, to_ref: NodeId) {
        let region = self.tc_binding_depth(to_ref) as u16;
        let n = self.nborrows;
        for b in 0..n {
            let bb = self.borrows[b as usize];
            if bb.binding == from_ref && bb.root != NODE_NONE && bb.root != to_ref {
                self.borrow_push_bound(bb, to_ref, region);
            }
        }
    }

    pub(package) fn tc_check_invariant_args(
        self: &mut Self,
        fmod: ModuleId,
        fdecl: NodeId,
        params: NodeList,
        args: NodeList,
        skip: u32,
    ) {
        if self.mod_ast_ref(fmod).at_const(fdecl).kind != NodeKind::NODE_FUNCTION {
            return;
        }
        let end = params.len.min(args.len + skip);
        for i in skip..end {
            let ai = i - skip;
            let ei = self.tc_mut_ref_invariant_elem(fmod, self.mod_ast_ref(fmod).list(params)[i as usize]);
            if ei == TYPE_NONE {
                continue;
            }
            for j in i + 1..end {
                let aj = j - skip;
                let ej = self.tc_mut_ref_invariant_elem(fmod, self.mod_ast_ref(fmod).list(params)[j as usize]);
                if ej != ei {
                    continue;
                }
                let ri = self.tc_ref_arg_referent(self.ast_ref().list(args)[ai as usize]);
                let rj = self.tc_ref_arg_referent(self.ast_ref().list(args)[aj as usize]);
                if ri == NODE_NONE || rj == NODE_NONE || ri == rj {
                    continue;
                }
                self.tc_cross_tie(ri, rj);
                self.tc_cross_tie(rj, ri);
            }
        }
    }

    pub(package) fn tc_check_type_outlives_bounds(
        self: &mut Self,
        fmod: ModuleId,
        fdecl: NodeId,
        params: NodeList,
        args: NodeList,
        skip: u32,
    ) {
        if self.mod_ast_ref(fmod).at_const(fdecl).kind != NodeKind::NODE_FUNCTION {
            return;
        }
        let gens = self.mod_ast_ref(fmod).ext(fdecl).function.generics;
        if gens.len == 0 {
            return;
        }
        for gi in 0..gens.len {
            let g = self.mod_ast_ref(fmod).list(gens)[gi as usize];
            if !self.tc_generic_has_static_bound(fmod, fdecl, g) {
                continue;
            }
            for pi in skip..params.len.min(args.len + skip) {
                let ai = pi - skip;
                let pt = self.decl_type_in(fmod, self.mod_ast_ref(fmod).list(params)[pi as usize]);
                if pt == TYPE_NONE || self.type_at(pt).kind != TypeKind::TYPE_GENERIC || self.type_at(pt).as_data.decl != g {
                    continue;
                }
                let aid = self.ast_ref().list(args)[ai as usize];
                let at = self.ast_ref().type_of(aid);
                if at == TYPE_NONE || !self.tc_may_borrow(at, 0) {
                    continue;
                }
                let asp = self.ast_ref().at_const(aid).span;
                let di = self.tc_region_diag(
                    dc::REGION_ERROR,
                    asp.start,
                    asp.end - asp.start,
                    format("borrowed value does not live long enough: this value must satisfy 'static"),
                );
                self.errors.note_at(
                    di,
                    format("the parameter's type variable is declared `: 'static`, so it cannot hold a borrow"),
                );
                if self.type_at(at).kind == TypeKind::TYPE_FUNCTION {
                    self.errors.note_at(
                        di,
                        format(
                            "this closure captures a borrow (or mutates a capture, which captures `&mut`); move the value in instead, or share it through an `Arc`",
                        ),
                    );
                }
                if !self.tc_carries_borrow(at) {
                    self.errors.note_at(
                        di,
                        format(
                            "its type names a type parameter that may hold a borrow: bound that parameter by `'static`",
                        ),
                    );
                }
            }
        }
    }

    pub(package) fn tc_generic_has_static_bound(self: &mut Self, fmod: ModuleId, fdecl: NodeId, g: NodeId) bool {
        if self.tc_bounds_have_static(fmod, self.mod_ast_ref(fmod).ext(g).generic_param.bounds) {
            return true;
        }
        let wc = self.mod_ast_ref(fmod).ext(fdecl).function.where_clause;
        for w in 0..wc.len {
            let wp = self.mod_ast_ref(fmod).at_const(self.mod_ast_ref(fmod).list(wc)[w as usize]).as_data.where_predicate;
            if self.mod_ast_ref(fmod).resolution(wp.ty) == g && self.tc_bounds_have_static(fmod, wp.bounds) {
                return true;
            }
        }
        return false;
    }

    pub(package) fn tc_param_shares_recv_region(self: &mut Self, md: DefId, recv_ty: TypeId, idx: i32, arg: NodeId) bool {
        let fnn = self.mod_ast_ref(md.module).at_const(md.node);
        if fnn.kind != NodeKind::NODE_FUNCTION || self.mod_ast_ref(md.module).ext(md.node).function.params.len as i32 <= idx {
            return false;
        }
        let pdecl = self.mod_ast_ref(md.module).list(self.mod_ast_ref(md.module).ext(md.node).function.params)[idx as usize];
        let ptyn = self.mod_ast_ref(md.module).at_const(pdecl).as_data.parameter.ty;
        if ptyn == NODE_NONE {
            return false;
        }
        let pt = self.decl_type_in(md.module, pdecl);
        if pt == TYPE_NONE || self.type_at(pt).kind != TypeKind::TYPE_GENERIC {
            return false;
        }
        let gdecl = self.type_at(pt).as_data.decl;
        let gmod = self.type_at(pt).module;
        let own = self.mod_ast_ref(md.module).ext(md.node).function.generics;
        for k in 0..own.len {
            if self.mod_ast_ref(md.module).list(own)[k as usize] == gdecl && gmod == md.module {
                return false;
            }
        }
        let ext = self.enclosing(md.module, md.node, NodeKind::NODE_EXTEND);
        if ext != NODE_NONE && self.tc_ext_keyed(md.module, ext) {
            return false;
        }
        let subst = self.tc_method_param(recv_ty, md, idx);
        return self.tc_carries_borrow(subst) || arg != NODE_NONE && self.tc_expr_is_closure(arg);
    }

    pub(package) fn tc_expr_is_closure(self: &Self, e0: NodeId) bool {
        let a = self.ast_ref();
        let mut e = e0;
        loop {
            let n = a.at_const(e);
            if n.kind == NodeKind::NODE_UNARY && (n.as_unary().op == TokenType::Move || n.as_unary().op == TokenType::Unsafe) {
                e = n.as_data.unary.operand;
            } else {
                return n.kind == NodeKind::NODE_CLOSURE;
            }
        }
    }

    pub(package) const fn tc_root_is_reference(self: &mut Self, root: NodeId) bool {
        if root == NODE_NONE {
            return false;
        }
        let t = self.ast_ref().type_of(root);
        return t != TYPE_NONE && self.type_at(t).kind == TypeKind::TYPE_REFERENCE;
    }

    pub(package) fn tc_reborrow_inherit(self: &mut Self, recv_n: NodeId, origin: NodeId) {
        let root = self.tc_place_base_binding(recv_n);
        if root == NODE_NONE {
            return;
        }
        let n = self.nborrows;
        for i in 0..n {
            let b = self.borrows[i as usize];
            if b.binding == root && b.root != NODE_NONE {
                self.borrow_push(b.root, b.kind, b.place, origin);
            }
        }
    }

    pub(package) fn tc_slice_result_borrows(self: &mut Self, obj_n: NodeId, result: TypeId) {
        if result == TYPE_NONE || !self.tc_carries_borrow(result) {
            return;
        }
        let rty = self.strip(self.ast_ref().type_of(obj_n));
        if !self.tc_carries_borrow(rty) {
            self.borrow_create(obj_n, BORROW_SHARED, obj_n);
        } else {
            self.tc_reborrow_inherit(obj_n, obj_n);
        }
    }

    pub(package) fn bc_move_held_borrows(self: &mut Self, from_expr: NodeId, to_binding: NodeId, to_region: u16) {
        if to_binding == NODE_NONE {
            return;
        }
        let e = self.ast_ref().peel(from_expr, false);
        if self.ast_ref().at_const(e).kind != NodeKind::NODE_IDENTIFIER {
            return;
        }
        let d = self.ast_ref().resolution_def(e);
        if d.module != self.cur_module() || d.node == NODE_NONE || d.node == to_binding {
            return;
        }
        let cnt = self.nborrows;
        for i in 0..cnt {
            let b = self.borrows[i as usize];
            if b.binding == d.node && b.root != NODE_NONE {
                self.borrow_push_bound(b, to_binding, to_region);
            }
        }
    }

    pub(package) fn tc_place_base_binding(self: &Self, place: NodeId) NodeId {
        let a = self.ast_ref();
        let pn = a.at_const(place);
        switch pn.kind {
            NODE_IDENTIFIER => {
                let d = a.resolution_def(place);
                return pick(d.module == self.cur_module(), d.node, NODE_NONE);
            },
            NODE_MEMBER => {
                if pn.as_member().path {
                    return NODE_NONE;
                }
                return self.tc_place_base_binding(pn.as_data.member.object);
            },
            NODE_INDEX => {
                return self.tc_place_base_binding(pn.as_data.index.object);
            },
            NODE_UNARY => {
                if pn.as_unary().op == TokenType::Star {
                    return self.tc_place_base_binding(pn.as_data.unary.operand);
                }
                return NODE_NONE;
            },
            _ => {
                return NODE_NONE;
            },
        }
    }

    pub(package) fn tc_region_diag(self: &mut Self, code: u16, at: u32, len: u32, msg: String) usize {
        return self.errors.emit_ordered(code, self.err_wm, at, len, msg);
    }

    pub(package) fn tc_lt_name(self: &Self, lt: NodeId) tok::Span {
        return self.tc_lt_name_in(self.cur_module(), lt);
    }

    /// Lower function `id` to Core IR, replay its event tape, run Core IR loan/move analysis, and
    /// optionally retain lowered bodies in `ctx.keep` and register them in `ctx.recur`.
    pub(package) fn bc_fn(
        self: &mut Self,
        id: NodeId,
        ow: &mut bfx::Owner,
        ctx: &mut bfi::BorrowCtx,
        irbodies: &mut Vector<irl::Lowerer>,
    ) {
        let fnd = self.ast_ref().ext(id).function;
        if fnd.body == NODE_NONE || self.tc_unknown_intrinsic(self.cur_module(), id) {
            return;
        }
        self.bc_flow_reset(id);
        self.err_wm = self.errors.errors.len();
        self.bc_unsafe_spans.truncate(0);
        let tl = ctx.st.pr.start();
        let quiet = self.bc_ir_lower(id, ctx, irbodies);
        ctx.st.pr.stop(bfi::BP_LOWER, tl);
        for b in 0..irbodies.len() {
            let bw = irbodies.at(b);
            for u in 0..bw.unsafe_spans.len() {
                self.bc_unsafe_spans.push(bw.unsafe_spans[u]);
            }
        }
        let td = ctx.st.pr.start();
        self.region_reset(id);
        ctx.st.pr.stop(bfi::BP_DECL, td);
        if quiet && irbodies.len() != 0 {
            ctx.rep.reset();
            let tn = irbodies.at(0).tape.len();
            let tr = ctx.st.pr.start();
            self.bc_replay(ow, irbodies, 0, 0, tn, &mut ctx.rep);
            ctx.st.pr.stop(bfi::BP_REPLAY, tr);
            let mut irres = Vector::<bfi::FlowErr>::new();
            self.bc_ir_analyze(ow, irbodies, ctx, &mut irres);
            let te = ctx.st.pr.start();
            self.bc_ir_emit(&mut irres);
            ctx.st.pr.stop(bfi::BP_EMIT, te);
        }
        loop {
            switch irbodies.pop() {
                Some(lw) => {
                    if ctx.keep != null {
                        let tk = ctx.st.pr.start();
                        // Safety: non-null `ctx.keep` points to the driver-owned body keep valid for this pass.
                        unsafe (&mut *ctx.keep).put(&lw);
                        ctx.st.pr.stop(bfi::BP_KEEP, tk);
                    }
                    if ctx.recur != null && lw.body.owner.node == id {
                        // Safety: non-null `ctx.recur` points to the driver-owned recursion table valid for this pass.
                        unsafe (&mut *ctx.recur).add(self.pkg(), &lw.body);
                    }
                    ctx.lower_pool.push(lw);
                },
                _ => {
                    break;
                },
            }
        }
        self.bc_flow_reset(NODE_NONE);
    }

    fn bc_flow_reset(self: &mut Self, f: NodeId) {
        for mi in 0..self.nmoved {
            self.ms_bit_clear(self.moved[mi as usize]);
        }
        self.nmoved = 0;
        self.nlate = 0;
        self.nborrows = 0;
        self.scope_depth = 0;
        self.loop_depth = 0;
        self.icx.current_fn = f;
    }

    /// Replay the lowerer's event tape `bodies[bi].tape[lo..hi]` to drive call-boundary, region,
    /// and lexical-scope borrow checks alongside Core IR analysis.
    /// Loop bodies replay at most once (`in_loop_recheck`) when a pass introduces new moves or borrows.
    pub(package) fn bc_replay(
        self: &mut Self,
        ow: &mut bfx::Owner,
        bodies: &Vector<irl::Lowerer>,
        bi: usize,
        lo: usize,
        hi: usize,
        st: &mut bfi::RepSt,
    ) {
        let tp9 = bodies.at(bi).tape.as_slice();
        let mut i = lo;
        while i < hi {
            // Decode packed tape word: `kind (8b) | aux (24b) | node (32b)`.
            let e = tp9[i];
            let k = (e >> 56) as u8;
            let aux = (e >> 32 & 0xFFFFFFu64) as u32;
            let node = (e & 0xFFFFFFFFu64) as NodeId;
            if k == ir::TP_CONST_MOVE {
                self.tc_mark_move(node);
            } else if k == ir::TP_MARK_PUSH || k == ir::TP_CALL_MARK {
                st.bms.push(self.borrow_mark());
            } else if k == ir::TP_MARK_POP {
                self.borrow_release_to(rep_bm(st));
            } else if k == ir::TP_SCOPE_PUSH {
                self.scope_depth = self.scope_depth + 1;
            } else if k == ir::TP_SCOPE_POP {
                self.tc_scope_exit();
            } else if k == ir::TP_NLL {
                if self.nborrows != 0 {
                    let ss = self.ast_ref().at_const(node).as_data.block.statements;
                    let sid = self.ast_ref().list(ss)[aux as usize];
                    self.borrow_nll_drop(node, sid);
                }
            } else if k == ir::TP_LET {
                let bm = rep_bm(st);
                self.bc_let_post(node, bm);
            } else if k == ir::TP_LET_TUPLE {
                let bm = rep_bm(st);
                self.bc_let_tuple_post(node, bm);
            } else if k == ir::TP_ASSIGN_PRE {
                self.bc_assign_pre(node);
                st.bms.push(self.borrow_mark());
            } else if k == ir::TP_ASSIGN_POST {
                let bm = rep_bm(st);
                self.bc_assign_post(node, bm);
            } else if k == ir::TP_RET_VAL {
                if self.icx.current_fn != NODE_NONE {
                    let rl = self.ast_ref().ext(self.icx.current_fn).function.returns;
                    if aux < rl.len {
                        self.tc_check_return_lifetime(ow, node, self.ast_ref().list(rl)[aux as usize]);
                    }
                }
            } else if k == ir::TP_RET_POST {
                let bm = rep_bm(st);
                self.bc_return_post(node, bm);
            } else if k == ir::TP_CALL {
                if aux == 1 {
                    let callee = self.ast_ref().at_const(node).as_data.call.callee;
                    let mem = self.ast_ref().at_const(callee).as_data.member.member;
                    let obj = self.ast_ref().at_const(callee).as_data.member.object;
                    self.check_free_receiver(mem, obj);
                } else {
                    let bm = rep_bm(st);
                    self.bc_call_post(node, bm, self.nborrows);
                }
            } else if k == ir::TP_REF {
                let operand = self.ast_ref().at_const(node).as_data.unary.operand;
                let rt = self.ast_ref().type_of(node);
                let mut bk = BORROW_SHARED;
                if rt != TYPE_NONE && self.type_at(rt).kind == TypeKind::TYPE_REFERENCE && self.type_at(rt).qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 {
                    bk = BORROW_MUT;
                }
                self.borrow_create(operand, bk, node);
            } else if k == ir::TP_CAST_ERASE {
                self.borrow_erase_origin(node);
            } else if k == ir::TP_SLICE {
                self.tc_slice_result_borrows(
                    self.ast_ref().at_const(node).as_data.index.object,
                    self.ast_ref().type_of(node),
                );
            } else if k == ir::TP_CLOSURE {
                // Recurse into nested closure body tape (capped at depth 8), then check outer captures.
                if self.icx.nclos < 8 {
                    let cn = self.icx.nclos;
                    self.icx.clos_stack[cn as usize] = node;
                    self.icx.nclos = cn + 1;
                    for b2 in 0..bodies.len() {
                        if bodies.at(b2).body.owner.node == node {
                            self.bc_replay(ow, bodies, b2, 0, bodies.at(b2).tape.len(), st);
                            break;
                        }
                    }
                    self.icx.nclos = self.icx.nclos - 1;
                    self.bc_closure_caps(node);
                } else {
                    self.bc_flow_limit("nested closures", 8);
                }
            } else if k == ir::TP_FLOW_SAVE {
                // Branch and match flow-state save/join frames.
                rep_flow_push(self, st);
            } else if k == ir::TP_FLOW_ELSE {
                let ti = st.fdepth - 1;
                if !self.tc_stmt_returns(self.ast_ref().at_const(node).as_data.if_stmt.then_branch) {
                    self.tc_flow_collect(st.acc.index_mut(ti));
                }
                self.tc_flow_set(st.pre.at(ti));
            } else if k == ir::TP_FLOW_JOIN {
                let ti = st.fdepth - 1;
                if !self.tc_stmt_returns(self.ast_ref().at_const(node).as_data.if_stmt.else_branch) {
                    self.tc_flow_collect(st.acc.index_mut(ti));
                }
                self.tc_flow_set(st.acc.at(ti));
                st.fdepth = ti;
            } else if k == ir::TP_MATCH_PRE {
                let bm = rep_bm(st);
                let scrut = self.ast_ref().at_const(node).as_data.match_expr.value;
                let sy = self.ast_ref().type_of(scrut);
                let mut bind_ref = false;
                if sy != TYPE_NONE {
                    let sk = self.type_at(sy).kind;
                    bind_ref = sk == TypeKind::TYPE_REFERENCE || sk == TypeKind::TYPE_POINTER;
                }
                if !bind_ref {
                    self.borrow_release_to(bm);
                }
                rep_flow_push(self, st);
                st.mbm.push(bm);
            } else if k == ir::TP_ARM {
                let ti = st.fdepth - 1;
                self.tc_flow_set(st.pre.at(ti));
                self.bc_pattern_depths(self.ast_ref().at_const(node).as_data.match_arm.pattern);
            } else if k == ir::TP_ARM_END {
                let body = self.ast_ref().at_const(node).as_data.match_arm.body;
                let bt = self.ast_ref().type_of(body);
                let diverges = self.tc_stmt_returns(body) || bt != TYPE_NONE && self.type_at(bt).kind == TypeKind::TYPE_NEVER;
                let ti = st.fdepth - 1;
                if !diverges {
                    self.tc_flow_collect(st.acc.index_mut(ti));
                }
            } else if k == ir::TP_MATCH_POST {
                let ti = st.fdepth - 1;
                if self.ast_ref().at_const(node).as_data.match_expr.arms.len != 0 {
                    self.tc_flow_set(st.acc.at(ti));
                }
                st.fdepth = ti;
                self.borrow_release_to(st.mbm.pop().unwrap_or(0));
            } else if k == ir::TP_LOOP_PUSH {
                // Loop frame tracking and one-shot recheck for cross-iteration moves/borrows.
                self.loop_depth = self.loop_depth + 1;
                let nk9 = self.ast_ref().at_const(node).kind;
                let lbl = if nk9 == NodeKind::NODE_WHILE {
                    self.ast_ref().at_const(node).as_data.while_stmt.label
                } else {
                    self.ast_ref().ext(node).for_stmt.label
                };
                st.les.push(self.tc_loop_push(lbl, node, false));
            } else if k == ir::TP_LOOP_POP {
                let le = st.les.pop().unwrap_or(-1);
                if le >= 0 {
                    self.nloops = le as u32;
                }
                self.loop_depth = self.loop_depth - 1;
            } else if k == ir::TP_BODY_START {
                let nk9 = self.ast_ref().at_const(node).kind;
                if nk9 == NodeKind::NODE_FOR || nk9 == NodeKind::NODE_INLINE_FOR {
                    self.tc_record_binding_depth(node);
                    self.bc_pattern_depths(self.ast_ref().ext(node).for_stmt.binding);
                }
                st.seg.push((i + 1) as u64 << 32 | self.nmoved as u64 << 16 | self.nborrows as u64);
            } else if k == ir::TP_BODY_END {
                let sv = st.seg.pop().unwrap_or(0);
                let start = (sv >> 32) as usize;
                let nm0 = (sv >> 16 & 0xFFFFu64) as u32;
                let nb0 = (sv & 0xFFFFu64) as u32;
                if (self.nmoved > nm0 || self.nborrows > nb0) && !self.in_loop_recheck {
                    self.in_loop_recheck = true;
                    self.bc_replay(ow, bodies, bi, start, i, st);
                    self.in_loop_recheck = false;
                }
            }
            i += 1;
        }
    }

    pub(package) fn bc_return_post(self: &mut Self, id: NodeId, bm: u32) {
        let values = self.ast_ref().at_const(id).as_data.return_stmt.values;
        let mut ret_list = NodeList { start: 0, len: 0 };
        if self.icx.current_fn != NODE_NONE {
            ret_list = self.ast_ref().ext(self.icx.current_fn).function.returns;
        }
        for i in 0..values.len {
            let vid = self.ast_ref().list(values)[i as usize];
            let esc = self.addr_escape_at(vid, 0);
            if esc != 0 {
                let mut ret_ptr = false;
                if i < ret_list.len {
                    let rt2 = self.ast_ref().slot_type_node(self.ast_ref().list(ret_list)[i as usize]);
                    ret_ptr = self.ast_ref().at_const(rt2).kind == NodeKind::NODE_POINTER_TYPE;
                }
                let vt2 = self.ast_ref().type_of(vid);
                let vt2k = pick(vt2 != TYPE_NONE, self.type_at(vt2).kind as u8, 0xFF);
                if !ret_ptr && vt2 != TYPE_NONE && vt2k != TypeKind::TYPE_POINTER as u8 && self.tc_carries_borrow(vt2) {
                    continue;
                }
                let sp = self.ast_ref().at_const(vid).span;
                let w = if esc == 2 {
                    "function parameter"
                } else {
                    "local variable"
                };
                self.errors.emit_span(
                    dc::RETURNING_POINTER_REFERENCE_WHICH_DOES_NOT,
                    sp,
                    format("returning a pointer/reference to a {}, which does not outlive the call", w),
                );
            }
        }
        self.borrow_release_to(bm);
    }

    pub(package) fn bc_let_tuple_post(self: &mut Self, id: NodeId, bm: u32) {
        let nm = self.ast_ref().at_const(id).as_data.let_stmt.name;
        let eids = self.ast_ref().at_const(nm).as_data.pattern.children;
        for k in 0..eids.len {
            self.tc_record_binding_depth(self.ast_ref().list(eids)[k as usize]);
        }
        self.tc_record_binding_depth(id);
        if self.bc_tuple_binds_reference(nm) && self.nborrows > bm {
            for j in bm..self.nborrows {
                self.borrows[j as usize].binding = id;
                self.borrows[j as usize].region = self.scope_depth as u16;
            }
        } else {
            self.borrow_release_to(bm);
        }
    }

    pub(package) fn bc_let_post(self: &mut Self, id: NodeId, bm: u32) {
        let value = self.ast_ref().at_const(id).as_data.let_stmt.value;
        self.tc_record_binding_depth(id);
        let binding = self.ast_ref().type_of(id);
        let binding_is_ref = binding != TYPE_NONE && self.type_at(binding).kind == TypeKind::TYPE_REFERENCE;
        let binding_carries = binding != TYPE_NONE && self.tc_carries_borrow(binding);
        if binding_carries && self.nborrows > bm {
            for k in bm..self.nborrows {
                self.borrows[k as usize].binding = id;
                self.borrows[k as usize].region = self.scope_depth as u16;
            }
        } else if binding_carries && !binding_is_ref && value != NODE_NONE {
            self.bc_move_held_borrows(value, id, self.scope_depth as u16);
        } else {
            self.borrow_release_to(bm);
            if binding_is_ref && value != NODE_NONE {
                self.borrow_transfer_ref(value, id);
            }
        }
    }

    pub(package) fn bc_tuple_binds_reference(self: &mut Self, nm: NodeId) bool {
        let eids = self.ast_ref().at_const(nm).as_data.pattern.children;
        for k in 0..eids.len {
            let t = self.ast_ref().type_of(self.ast_ref().list(eids)[k as usize]);
            if t != TYPE_NONE && self.type_at(t).kind == TypeKind::TYPE_REFERENCE {
                return true;
            }
        }
        return false;
    }

    pub(package) fn bc_pattern_depths(self: &mut Self, pat: NodeId) {
        if pat == NODE_NONE {
            return;
        }
        let n = self.ast_ref().at_const(pat);
        if n.kind == NodeKind::NODE_PATTERN_NAME {
            self.tc_record_binding_depth(pat);
            self.tc_unmark_move(pat);
            return;
        }
        if n.kind == NodeKind::NODE_PATTERN_TUPLE || n.kind == NodeKind::NODE_PATTERN_STRUCT || n.kind == NodeKind::NODE_PATTERN_SLICE {
            let cs = n.as_data.pattern.children;
            for i in 0..cs.len {
                self.bc_pattern_depths(self.ast_ref().list(cs)[i as usize]);
            }
            return;
        }
        if n.kind == NodeKind::NODE_PATTERN_REST && n.as_data.pattern.name != NODE_NONE {
            self.bc_pattern_depths(n.as_data.pattern.name);
        }
    }

    pub(package) fn bc_assign_pre(self: &mut Self, id: NodeId) {
        let bd = self.ast_ref().at_const(id).as_binary();
        let plain = bd.op == TokenType::Equal;
        let mut ld = DefId { module: 0, node: NODE_NONE };
        if plain && self.ast_ref().at_const(bd.left).kind == NodeKind::NODE_IDENTIFIER {
            ld = self.ast_ref().resolution_def(bd.left);
        }
        let lhs_local = ld.node != NODE_NONE && ld.module == self.cur_module();
        if lhs_local {
            let ln = self.ast_ref().at_const(ld.node);
            if ln.kind == NodeKind::NODE_LET && !ln.as_let().is_mutable {
                let sp = self.ast_ref().at_const(bd.left).span;
                if self.tc_is_late(ld.node) {
                    self.errors.emit_span(
                        dc::CANNOT_ASSIGN_TWICE_IMMUTABLE_BINDING_DECLARE,
                        sp,
                        format("cannot assign twice to an immutable binding; declare it 'let mut'"),
                    );
                } else if self.nloops != 0 && !self.tc_binding_in_innermost_loop(ld.node) {
                    self.errors.emit_span(
                        dc::CANNOT_INITIALIZE_IMMUTABLE_BINDING_INSIDE_LOOP,
                        sp,
                        format(
                            "cannot initialize an immutable binding inside a loop it was declared outside of; declare it 'let mut'",
                        ),
                    );
                } else if self.nlate < BC_TABLE_CAP {
                    self.tc_add_late(ld.node);
                } else {
                    self.bc_flow_limit("split-initialized bindings", BC_TABLE_CAP);
                }
            }
        }
        let lt = pick(lhs_local, self.ast_ref().type_of(ld.node), TYPE_NONE);
        let ref_rebind = lt != TYPE_NONE && self.type_at(lt).kind == TypeKind::TYPE_REFERENCE;
        let carrier_rebind = lt != TYPE_NONE && !ref_rebind && self.tc_carries_borrow(lt);
        if ref_rebind || carrier_rebind {
            for i in 0..self.nborrows {
                if self.borrows[i as usize].binding == ld.node {
                    self.borrow_tombstone_at(i);
                }
            }
        }
    }

    pub(package) fn bc_assign_post(self: &mut Self, id: NodeId, bm: u32) {
        let bd = self.ast_ref().at_const(id).as_binary();
        let plain = bd.op == TokenType::Equal;
        let mut ld = DefId { module: 0, node: NODE_NONE };
        if plain && self.ast_ref().at_const(bd.left).kind == NodeKind::NODE_IDENTIFIER {
            ld = self.ast_ref().resolution_def(bd.left);
        }
        let lhs_local = ld.node != NODE_NONE && ld.module == self.cur_module();
        let lt = pick(lhs_local, self.ast_ref().type_of(ld.node), TYPE_NONE);
        let ref_rebind = lt != TYPE_NONE && self.type_at(lt).kind == TypeKind::TYPE_REFERENCE;
        let carrier_rebind = lt != TYPE_NONE && !ref_rebind && self.tc_carries_borrow(lt);
        let l = self.ast_ref().type_of(bd.left);
        if ref_rebind {
            if self.nborrows > bm {
                let region = self.tc_binding_depth(ld.node) as u16;
                for k in bm..self.nborrows {
                    self.borrows[k as usize].binding = ld.node;
                    self.borrows[k as usize].region = region;
                }
            } else {
                self.borrow_transfer_ref(bd.right, ld.node);
            }
        } else if carrier_rebind || lt == TYPE_NONE && self.tc_carries_borrow(l) || self.tc_expr_is_closure(bd.right) {
            let proot = self.tc_place_base_binding(bd.left);
            if proot != NODE_NONE {
                let region = self.tc_binding_depth(proot) as u16;
                for k in bm..self.nborrows {
                    if self.borrows[k as usize].binding == NODE_NONE && self.borrows[k as usize].root != NODE_NONE {
                        self.borrows[k as usize].binding = proot;
                        self.borrows[k as usize].region = region;
                    }
                }
                self.bc_move_held_borrows(bd.right, proot, region);
            }
        }
        let _ = self.borrow_conflicting_write(bd.left, id);
    }

    pub(package) fn bc_call_post(self: &mut Self, id: NodeId, arg_bm: u32, arg_end: u32) {
        let packed = self.bc_call_info(id);
        let callee_id = self.ast_ref().at_const(id).as_data.call.callee;
        if packed == 0u64 {
            if self.ast_ref().at_const(callee_id).kind == NodeKind::NODE_MEMBER && !self.ast_ref().at_const(callee_id).as_member().path {
                let mem = self.ast_ref().at_const(callee_id).as_data.member.member;
                let recv = self.ast_ref().at_const(callee_id).as_data.member.object;
                if span_is(self.mod_src(self.cur_module()), self.ast_ref().at_const(mem).as_data.name.text, "free") {
                    self.check_free_receiver(mem, recv);
                }
            }
            return;
        }
        let args = self.ast_ref().at_const(id).as_data.call.args;
        let mut recv_n = NODE_NONE;
        if self.ast_ref().at_const(callee_id).kind == NodeKind::NODE_MEMBER && !self.ast_ref().at_const(callee_id).as_member().path {
            recv_n = self.ast_ref().at_const(callee_id).as_data.member.object;
        }
        let md = DefId { module: (packed >> 40) as ModuleId, node: (packed >> 8 & 0xFFFFFFFFu64) as NodeId };
        let skip = (packed & 0xFFu64) as u32;
        let params = self.mod_ast_ref(md.module).ext(md.node).function.params;
        let returns = self.mod_ast_ref(md.module).ext(md.node).function.returns;
        for pi in skip..params.len.min(args.len + skip) {
            let i = pi - skip;
            let ptyn = self.mod_ast_ref(md.module).at_const(self.mod_ast_ref(md.module).list(params)[pi as usize]).as_data.parameter.ty;
            if ptyn == NODE_NONE {
                continue;
            }
            let aid = self.ast_ref().list(args)[i as usize];
            let at = self.ast_ref().type_of(aid);
            if self.mod_ast_ref(md.module).at_const(ptyn).kind == NodeKind::NODE_POINTER_TYPE && at != TYPE_NONE && self.type_at(
                at,
            ).kind == TypeKind::TYPE_REFERENCE {
                self.borrow_erase_origin(aid);
            }
        }
        if recv_n != NODE_NONE && skip == 1 {
            let saved_tp = self.tc_twophase_wm;
            self.tc_twophase_wm = arg_bm;
            self.check_call_receiver(callee_id, md.module, params, returns);
            self.tc_twophase_wm = saved_tp;
        }
        let ret = self.ast_ref().type_of(id);
        let ret_kind = pick(ret != TYPE_NONE, self.type_at(ret).kind as u8, 0xFF);
        if recv_n != NODE_NONE && skip == 1 && ret != TYPE_NONE && ret_kind != TypeKind::TYPE_REFERENCE as u8 && self.tc_carries_borrow(
            ret,
        ) {
            let raw = self.ast_ref().type_of(recv_n);
            let via_ref = raw != TYPE_NONE && self.type_at(raw).kind == TypeKind::TYPE_REFERENCE;
            let rty = self.strip(raw);
            if !via_ref && !self.tc_carries_borrow(rty) {
                self.borrow_create(recv_n, BORROW_SHARED, recv_n);
            } else {
                self.tc_reborrow_inherit(recv_n, recv_n);
            }
        }
        self.relate_call(md, params, args, skip, recv_n, arg_bm, arg_end);
        if ret != TYPE_NONE && self.tc_carries_borrow(ret) && recv_n == NODE_NONE {
            let rtn = if returns.len > 0 {
                self.mod_ast_ref(md.module).list(returns)[0]
            } else {
                NODE_NONE
            };
            self.relate_result_precision(md, params, args, skip, arg_bm, arg_end, rtn);
        }
    }

    /// Precompute return-lifetime attributability flags for every function and method in the current
    /// module and store them in `Package` before body checking begins.
    pub(package) fn bc_record_ret_attr(self: &mut Self) {
        if !self.pkg().sched.built {
            return;
        }
        let m = self.cur_module();
        let items = self.ast_ref().at_const(self.ast_ref().root).as_data.program.items;
        for i in 0..items.len {
            let id = self.ast_ref().list(items)[i as usize];
            let k = self.ast_ref().at_const(id).kind;
            if k == NodeKind::NODE_FUNCTION {
                let ra = self.bc_fn_ret_attr(m, id);
                // Safety: pre-pass runs serially with exclusive write access to `Package` metadata.
                unsafe (&mut *self.package).set_item_ret_attr(m, id, ra);
            } else if k == NodeKind::NODE_EXTEND && !self.pkg().is_gen_tmpl_ext(m, id) {
                let ms = self.ast_ref().ext(id).extend_def.items;
                for j in 0..ms.len {
                    let mid = self.ast_ref().list(ms)[j as usize];
                    if self.ast_ref().at_const(mid).kind == NodeKind::NODE_FUNCTION {
                        let ra = self.bc_fn_ret_attr(m, mid);
                        // Safety: pre-pass runs serially with exclusive write access to `Package` metadata.
                        unsafe (&mut *self.package).set_item_ret_attr(m, mid, ra);
                    }
                }
            }
        }
    }

    fn bc_fn_ret_attr(self: &mut Self, m: ModuleId, f: NodeId) bool {
        let fd = self.ast_ref().ext(f).function;
        if fd.returns.len == 0 {
            return true;
        }
        let mut any_borrow = false;
        for i in 0..fd.returns.len {
            let rn = self.ast_ref().slot_type_node(self.ast_ref().list(fd.returns)[i as usize]);
            let rt = if rn != NODE_NONE {
                self.ast_ref().type_of(rn)
            } else {
                TYPE_NONE
            };
            if rt == TYPE_NONE || !self.ast_ref().type_concrete(rt) || self.tc_carries_borrow(rt) {
                any_borrow = true;
                break;
            }
        }
        return !any_borrow || self.tc_scan_returns_attributable(m, fd.body, 0);
    }

    pub(package) fn tc_result_attributable(self: &mut Self, md: DefId) bool {
        let v = self.pkg().item_ret_attr(md.module, md.node);
        if v == 0 || v == 1 {
            return v != 0;
        }
        let body = self.mod_ast_ref(md.module).ext(md.node).function.body;
        return self.tc_scan_returns_attributable(md.module, body, 0);
    }

    pub(package) fn tc_scan_returns_attributable(self: &mut Self, m: ModuleId, node: NodeId, depth: i32) bool {
        if node == NODE_NONE {
            return true;
        }
        if depth > 64 {
            return false;
        }
        let n = *self.mod_ast_ref(m).at_const(node);
        let d = depth + 1;
        return switch n.kind {
            NODE_RETURN => {
                let vals = n.as_data.return_stmt.values;
                for i in 0..vals.len {
                    let vid = self.mod_ast_ref(m).list(vals)[i as usize];
                    let vt = self.mod_ast_ref(m).type_of(vid);
                    if vt != TYPE_NONE && !self.tc_carries_borrow(vt) {
                        continue;
                    }
                    if self.tc_returned_param_typenode(m, vid) == NODE_NONE {
                        return false;
                    }
                }
                true
            },
            NODE_BLOCK => self.tc_scan_list_attributable(m, n.as_data.block.statements, d),
            NODE_IF => self.tc_scan_returns_attributable(m, n.as_data.if_stmt.condition, d) && self.tc_scan_returns_attributable(
                m,
                n.as_data.if_stmt.then_branch,
                d,
            ) && self.tc_scan_returns_attributable(m, n.as_data.if_stmt.else_branch, d),
            NODE_WHILE => self.tc_scan_returns_attributable(m, n.as_data.while_stmt.condition, d) && self.tc_scan_returns_attributable(
                m,
                n.as_data.while_stmt.body,
                d,
            ),
            NODE_FOR | NODE_INLINE_FOR => self.tc_scan_returns_attributable(
                m,
                self.mod_ast_ref(m).ext(node).for_stmt.iterable,
                d,
            ) && self.tc_scan_returns_attributable(m, self.mod_ast_ref(m).ext(node).for_stmt.body, d),
            NODE_MATCH => {
                if !self.tc_scan_returns_attributable(m, n.as_data.match_expr.value, d) {
                    return false;
                }
                self.tc_scan_list_attributable(m, n.as_data.match_expr.arms, d)
            },
            NODE_MATCH_ARM => self.tc_scan_returns_attributable(m, n.as_data.match_arm.guard, d) && self.tc_scan_returns_attributable(
                m,
                n.as_data.match_arm.body,
                d,
            ),
            NODE_LET => self.tc_scan_returns_attributable(m, n.as_data.let_stmt.value, d),
            NODE_EXPRESSION_STATEMENT | NODE_DEFER => self.tc_scan_returns_attributable(m, n.as_data.single.value, d),
            NODE_BREAK => self.tc_scan_returns_attributable(m, n.as_data.flow.value, d),
            NODE_UNARY => self.tc_scan_returns_attributable(m, n.as_data.unary.operand, d),
            NODE_BINARY | NODE_ASSIGNMENT => self.tc_scan_returns_attributable(m, n.as_data.binary.left, d) && self.tc_scan_returns_attributable(
                m,
                n.as_data.binary.right,
                d,
            ),
            NODE_CALL => self.tc_scan_returns_attributable(m, n.as_data.call.callee, d) && self.tc_scan_list_attributable(
                m,
                n.as_data.call.args,
                d,
            ),
            NODE_INDEX => self.tc_scan_returns_attributable(m, n.as_data.index.object, d) && self.tc_scan_returns_attributable(
                m,
                n.as_data.index.index,
                d,
            ),
            NODE_MEMBER => self.tc_scan_returns_attributable(m, n.as_data.member.object, d),
            NODE_CAST => self.tc_scan_returns_attributable(m, n.as_data.cast.expression, d),
            NODE_GENERIC_SPECIALIZATION => self.tc_scan_returns_attributable(m, n.as_data.specialization.expression, d),
            NODE_ARRAY_LITERAL | NODE_TUPLE => self.tc_scan_list_attributable(m, n.as_data.array_literal.elements, d),
            NODE_STRUCT_INITIALIZER => self.tc_scan_list_attributable(m, n.as_data.struct_initializer.fields, d) && (n.as_data.struct_initializer.base == NODE_NONE || self.tc_scan_returns_attributable(
                m,
                n.as_data.struct_initializer.base,
                d,
            )),
            NODE_FIELD_INITIALIZER => self.tc_scan_returns_attributable(m, n.as_data.field_initializer.value, d),
            NODE_RANGE => self.tc_scan_returns_attributable(m, n.as_data.pattern_range.start, d) && self.tc_scan_returns_attributable(
                m,
                n.as_data.pattern_range.end,
                d,
            ),
            NODE_VA_EXPR => self.tc_scan_returns_attributable(m, n.as_data.va_op.ap, d) && self.tc_scan_returns_attributable(
                m,
                n.as_data.va_op.extra,
                d,
            ),
            _ => true,
        };
    }

    fn tc_scan_list_attributable(self: &mut Self, m: ModuleId, list: NodeList, depth: i32) bool {
        for i in 0..list.len {
            if !self.tc_scan_returns_attributable(m, self.mod_ast_ref(m).list(list)[i as usize], depth) {
                return false;
            }
        }
        return true;
    }

    pub(package) fn tc_returned_param_typenode(self: &mut Self, m: ModuleId, vid: NodeId) NodeId {
        let e = self.mod_ast_ref(m).peel(vid, true);
        if self.mod_ast_ref(m).at_const(e).kind != NodeKind::NODE_IDENTIFIER {
            return NODE_NONE;
        }
        let d = self.mod_ast_ref(m).resolution_def(e);
        if d.node == NODE_NONE || self.mod_ast_ref(d.module).at_const(d.node).kind != NodeKind::NODE_PARAMETER {
            return NODE_NONE;
        }
        return self.mod_ast_ref(d.module).at_const(d.node).as_data.parameter.ty;
    }

    /// Tombstone unstored transient borrows (`binding == NODE_NONE`) of call arguments proven not to
    /// flow into the return value, leaving storage-tied borrows intact.
    pub(package) fn relate_result_precision(
        self: &mut Self,
        md: DefId,
        params: NodeList,
        args: NodeList,
        skip: u32,
        arg_bm: u32,
        arg_end: u32,
        ret_tyn: NodeId,
    ) {
        if arg_end <= arg_bm {
            return;
        }
        // Trust the signature only when the modular return check verified what the result borrows;
        // otherwise keep every argument tied conservatively.
        if !self.tc_result_attributable(md) {
            return;
        }
        let dest = self.tc_return_dest_lifetime(md.module, ret_tyn);
        let mut nref: i32 = 0;
        let mut only_ref: i32 = -1;
        for pi in skip..params.len {
            let pt = self.mod_ast_ref(md.module).at_const(self.mod_ast_ref(md.module).list(params)[pi as usize]).as_data.parameter.ty;
            if pt != NODE_NONE && self.mod_ast_ref(md.module).at_const(pt).is_ref_type() {
                nref = nref + 1;
                only_ref = pi as i32;
            }
        }
        if self.tc_span_empty(dest) && nref != 1 {
            return;
        }
        let mut flowing = Nodes8 {};
        let mut nflow: i32 = 0;
        for pi in skip..params.len.min(args.len + skip) {
            let ptyn = self.mod_ast_ref(md.module).at_const(self.mod_ast_ref(md.module).list(params)[pi as usize]).as_data.parameter.ty;
            let mut flows = false;
            if self.tc_span_empty(dest) {
                flows = pi as i32 == only_ref;
            } else {
                flows = ptyn != NODE_NONE && self.tc_typenode_covers_lt(md.module, ptyn, dest);
            }
            let ai = pi - skip;
            if flows {
                if nflow == 8 {
                    return;
                }
                flowing[nflow as usize] = self.tc_ref_arg_referent(self.ast_ref().list(args)[ai as usize]);
                nflow = nflow + 1;
            }
        }
        for pi in skip..params.len.min(args.len + skip) {
            let ai = pi - skip;
            let ptyn = self.mod_ast_ref(md.module).at_const(self.mod_ast_ref(md.module).list(params)[pi as usize]).as_data.parameter.ty;
            let mut flows = false;
            if self.tc_span_empty(dest) {
                flows = pi as i32 == only_ref;
            } else {
                flows = ptyn != NODE_NONE && self.tc_typenode_covers_lt(md.module, ptyn, dest);
            }
            if flows {
                continue;
            }
            let referent = self.tc_ref_arg_referent(self.ast_ref().list(args)[ai as usize]);
            if referent == NODE_NONE {
                continue;
            }
            let mut shared = false;
            for f in 0..nflow {
                if flowing[f as usize] == referent {
                    shared = true;
                }
            }
            if shared {
                continue;
            }
            for bi in arg_bm..arg_end {
                if self.borrows[bi as usize].binding == NODE_NONE && self.borrows[bi as usize].root == referent {
                    self.borrow_tombstone_at(bi);
                }
            }
        }
    }

    /// Enforce call-boundary lifetime relations: `'static` bounds, `&mut` invariance, and tying every
    /// consumer argument's borrows to any receiver or `&mut` storage parameter sharing its region.
    pub(package) fn relate_call(
        self: &mut Self,
        md: DefId,
        params: NodeList,
        args: NodeList,
        skip: u32,
        recv_n: NodeId,
        arg_bm: u32,
        arg_end: u32,
    ) {
        if self.mod_ast_ref(md.module).at_const(md.node).kind != NodeKind::NODE_FUNCTION {
            return;
        }
        self.tc_check_type_outlives_bounds(md.module, md.node, params, args, skip);
        self.tc_check_invariant_args(md.module, md.node, params, args, skip);
        let mut sidx: i32 = 0;
        if recv_n != NODE_NONE && skip == 1 {
            sidx = -1;
        }
        while sidx < params.len as i32 {
            let cur = sidx;
            sidx = sidx + 1;
            let mut store_root = NODE_NONE;
            let mut is_recv = false;
            let mut recv_ty: TypeId = TYPE_NONE;
            let mut ps_elem: TypeId = TYPE_NONE;
            let mut ps_pointee = NODE_NONE;
            if cur == -1 {
                is_recv = true;
                recv_ty = self.ast_ref().type_of(recv_n);
                let mut arg_closure = false;
                for ci in 0..args.len {
                    if self.tc_expr_is_closure(self.ast_ref().list(args)[ci as usize]) {
                        arg_closure = true;
                    }
                }
                if !self.tc_carries_borrow(recv_ty) && !arg_closure || params.len <= 1 {
                    continue;
                }
                if self.ast_ref().at_const(recv_n).kind == NodeKind::NODE_IDENTIFIER {
                    let rd = self.ast_ref().resolution_def(recv_n);
                    if rd.module == self.cur_module() && rd.node != NODE_NONE {
                        store_root = rd.node;
                    }
                } else {
                    store_root = self.place_through_binding(recv_n);
                }
            } else {
                if cur as u32 < skip {
                    continue;
                }
                let ps_ty = self.mod_ast_ref(md.module).at_const(self.mod_ast_ref(md.module).list(params)[cur as usize]).as_data.parameter.ty;
                if ps_ty == NODE_NONE {
                    continue;
                }
                let lt = self.decl_type_in(md.module, self.mod_ast_ref(md.module).list(params)[cur as usize]);
                if lt == TYPE_NONE || self.type_at(lt).kind != TypeKind::TYPE_REFERENCE || self.type_at(lt).qualifier != TypeQualifier::TYPE_QUAL_MUT as u8 {
                    continue;
                }
                ps_elem = self.type_at(lt).as_data.elem;
                ps_pointee = self.mod_ast_ref(md.module).at_const(ps_ty).as_data.indirect_type.ty;
                let sa = cur as u32 - skip;
                if sa >= args.len {
                    continue;
                }
                store_root = self.tc_ref_arg_referent(self.ast_ref().list(args)[sa as usize]);
            }
            if store_root == NODE_NONE {
                continue;
            }
            self.relate_store_consumers(
                md,
                params,
                args,
                skip,
                cur,
                store_root,
                is_recv,
                recv_n,
                recv_ty,
                ps_elem,
                ps_pointee,
                arg_bm,
                arg_end,
            );
        }
    }

    fn tc_storage_is_root(self: &mut Self, is_recv: bool, recv_n: NodeId, args: NodeList, sidx: i32, skip: u32) bool {
        if is_recv {
            return recv_n != NODE_NONE && self.ast_ref().at_const(self.ast_ref().peel(recv_n, true)).kind == NodeKind::NODE_IDENTIFIER;
        }
        if sidx < skip as i32 || sidx as u32 - skip >= args.len {
            return false;
        }
        let e = self.ast_ref().peel(self.ast_ref().list(args)[(sidx as u32 - skip) as usize], true);
        let n = self.ast_ref().at_const(e);
        if n.kind == NodeKind::NODE_UNARY && n.as_unary().op == TokenType::Ampersand {
            return self.ast_ref().at_const(self.ast_ref().peel(n.as_data.unary.operand, true)).kind == NodeKind::NODE_IDENTIFIER;
        }
        return n.kind == NodeKind::NODE_IDENTIFIER;
    }

    pub(package) fn relate_store_consumers(
        self: &mut Self,
        md: DefId,
        params: NodeList,
        args: NodeList,
        skip: u32,
        sidx: i32,
        store_root: NodeId,
        is_recv: bool,
        recv_n: NodeId,
        recv_ty: TypeId,
        ps_elem: TypeId,
        ps_pointee: NodeId,
        arg_bm: u32,
        arg_end: u32,
    ) {
        let region = self.tc_binding_depth(store_root) as u16;
        let is_ref_store = self.tc_is_ref_param(store_root);
        let mut elem_lt = tok::Span { start: 0, end: 0 };
        if is_ref_store {
            elem_lt = self.tc_container_elem_lt(
                self.cur_module(),
                self.ast_ref().at_const(store_root).as_data.parameter.ty,
            );
        }
        for c in skip..params.len.min(args.len + skip) {
            if c as i32 == sidx {
                continue;
            }
            let ca = c - skip;
            let aid = self.ast_ref().list(args)[ca as usize];
            let shares = self.relate_consumer_shares(md, c, aid, is_recv, recv_ty, ps_elem, ps_pointee);
            if !shares {
                continue;
            }
            for bi in arg_bm..arg_end {
                if self.borrows[bi as usize].binding == NODE_NONE && self.borrows[bi as usize].root != NODE_NONE && self.borrows[bi as usize].root != store_root {
                    self.borrows[bi as usize].binding = store_root;
                    self.borrows[bi as usize].region = region;
                }
            }
            let vbase = self.tc_place_base_binding(aid);
            if vbase != NODE_NONE && vbase != store_root {
                self.tc_cross_tie(vbase, store_root);
            }
            let cp = self.tc_ident_ref_param(aid);
            let mut escapes = false;
            if is_ref_store && cp != NODE_NONE && cp != store_root {
                let mut sp = NODE_NONE;
                if !is_recv {
                    sp = self.tc_ident_ref_param(self.ast_ref().list(args)[(sidx as u32 - skip) as usize]);
                }
                if sp == store_root {
                    escapes = !self.relate_store_lts_ok(md, c, sp, cp, ps_pointee);
                } else if self.tc_storage_is_root(is_recv, recv_n, args, sidx, skip) {
                    escapes = !self.tc_lifetime_outlives(self.tc_value_source_lifetime(aid), elem_lt);
                }
            }
            if escapes {
                let asp = self.ast_ref().at_const(aid).span;
                let di = self.tc_region_diag(
                    dc::ESCAPING_BORROW,
                    asp.start,
                    asp.end - asp.start,
                    format(
                        "borrowed value does not live long enough: it is stored into caller-visible data whose lifetime it is not declared to outlive",
                    ),
                );
                self.errors.note_at(
                    di,
                    format(
                        "tie the lifetimes with a shared parameter, e.g. `fn f<'a>(dst: &mut Vector<&'a T>, src: &'a T)`",
                    ),
                );
            }
        }
    }

    pub(package) fn relate_store_lts_ok(self: &mut Self, md: DefId, c: u32, sp: NodeId, cp: NodeId, ps_pointee: NodeId) bool {
        let params = self.mod_ast_ref(md.module).ext(md.node).function.params;
        let ct = self.mod_ast_ref(md.module).at_const(self.mod_ast_ref(md.module).list(params)[c as usize]).as_data.parameter.ty;
        let rst = self.ast_ref().at_const(sp).as_data.parameter.ty;
        let rct = self.ast_ref().at_const(cp).as_data.parameter.ty;
        if self.ast_ref().at_const(rst).kind != NodeKind::NODE_REFERENCE_TYPE {
            return true;
        }
        let rpointee = self.ast_ref().at_const(rst).as_data.indirect_type.ty;
        let mut lts = Vector::<tok::Span>::new();
        self.tc_typenode_lifetimes(md.module, ps_pointee, &mut lts, 0);
        for i in 0..lts.len() {
            let mut ds = Spans8 {};
            let mut nd: i32 = 0;
            self.tc_caller_lts_at(md.module, ps_pointee, rpointee, lts[i], &mut ds, &mut nd, 0);
            if nd == 0 {
                continue;
            }
            let mut ss = Spans8 {};
            let mut ns: i32 = 0;
            self.tc_caller_lts_at(md.module, ct, rct, lts[i], &mut ss, &mut ns, 0);
            if ns as usize > ss.len() {
                return false;
            }
            for k in 0..ns {
                if !self.tc_lifetime_outlives(ss[k as usize], ds[0]) {
                    return false;
                }
            }
        }
        return true;
    }

    pub(package) fn tc_caller_lts_at(
        self: &Self,
        cm: ModuleId,
        ct: NodeId,
        rt: NodeId,
        l: tok::Span,
        out: &mut Spans8,
        n: &mut i32,
        depth: i32,
    ) {
        if ct == NODE_NONE || rt == NODE_NONE || depth > 6 {
            return;
        }
        let ca = self.mod_ast_ref(cm);
        let ra = self.ast_ref();
        let cn = ca.at_const(ct);
        let rn = ra.at_const(rt);
        if cn.kind != rn.kind {
            return;
        }
        if cn.has_lt_slot() {
            if spans_eq2(
                self.mod_src(cm),
                self.tc_lt_name_in(cm, cn.as_data.indirect_type.lifetime),
                self.mod_src(cm),
                l,
            ) {
                if (*n) as usize < out.len() {
                    out[(*n) as usize] = self.tc_lt_name(rn.as_data.indirect_type.lifetime);
                }
                *n = *n + 1;
            }
            self.tc_caller_lts_at(cm, cn.as_data.indirect_type.ty, rn.as_data.indirect_type.ty, l, out, n, depth + 1);
            return;
        }
        if cn.kind == NodeKind::NODE_ARRAY_TYPE {
            self.tc_caller_lts_at(
                cm,
                cn.as_data.array_type.element,
                rn.as_data.array_type.element,
                l,
                out,
                n,
                depth + 1,
            );
            return;
        }
        let mut cs = NodeList { start: 0, len: 0 };
        let mut rs = NodeList { start: 0, len: 0 };
        if cn.kind == NodeKind::NODE_TUPLE_TYPE {
            cs = cn.as_data.array_literal.elements;
            rs = rn.as_data.array_literal.elements;
        } else if cn.kind == NodeKind::NODE_TYPE_PATH {
            let cd = ca.resolution_def(ct);
            let rd = ra.resolution_def(rt);
            if cd.node == NODE_NONE || cd.node != rd.node || cd.module != rd.module || self.tc_path_is_self(
                self.cur_module(),
                rt,
            ) {
                return;
            }
            cs = ca.at_const(ct).as_data.type_path.args;
            rs = ra.at_const(rt).as_data.type_path.args;
        }
        let mut nlt: u32 = 0;
        let mut nty: u32 = 0;
        for i in 0..cs.len {
            let cid = ca.list(cs)[i as usize];
            let is_lt = ca.at_const(cid).kind == NodeKind::NODE_LIFETIME;
            let rid = self.tc_nth_arg(rs, is_lt, pick(is_lt, nlt, nty));
            if !is_lt {
                nty = nty + 1;
                self.tc_caller_lts_at(cm, cid, rid, l, out, n, depth + 1);
                continue;
            }
            nlt = nlt + 1;
            if spans_eq2(self.mod_src(cm), self.tc_lt_name_in(cm, cid), self.mod_src(cm), l) {
                if (*n) as usize < out.len() {
                    out[(*n) as usize] = self.tc_lt_name(rid);
                }
                *n = *n + 1;
            }
        }
    }

    pub(package) fn tc_nth_arg(self: &Self, args: NodeList, lts: bool, k: u32) NodeId {
        let a = self.ast_ref();
        let mut seen: u32 = 0;
        for i in 0..args.len {
            let aid = a.list(args)[i as usize];
            if a.at_const(aid).kind == NodeKind::NODE_LIFETIME == lts {
                if seen == k {
                    return aid;
                }
                seen = seen + 1;
            }
        }
        return NODE_NONE;
    }

    pub(package) fn relate_consumer_shares(
        self: &mut Self,
        md: DefId,
        c: u32,
        aid: NodeId,
        is_recv: bool,
        recv_ty: TypeId,
        ps_elem: TypeId,
        ps_pointee: NodeId,
    ) bool {
        if is_recv {
            return self.tc_param_shares_recv_region(md, recv_ty, c as i32, aid);
        }
        let params = self.mod_ast_ref(md.module).ext(md.node).function.params;
        let pv_ty = self.mod_ast_ref(md.module).at_const(self.mod_ast_ref(md.module).list(params)[c as usize]).as_data.parameter.ty;
        if pv_ty == NODE_NONE {
            return false;
        }
        let vt = self.decl_type_in(md.module, self.mod_ast_ref(md.module).list(params)[c as usize]);
        if vt != TYPE_NONE && self.type_at(vt).kind == TypeKind::TYPE_GENERIC {
            if self.tc_ref_covers_generic(ps_elem, self.type_at(vt).as_data.decl, self.type_at(vt).module) {
                return true;
            }
        }
        let mut vlts = Vector::<tok::Span>::new();
        self.tc_typenode_lifetimes(md.module, pv_ty, &mut vlts, 0);
        for li in 0..vlts.len() {
            if self.tc_typenode_covers_lt(md.module, ps_pointee, vlts[li]) {
                return true;
            }
        }
        return false;
    }

    pub(package) fn bc_closure_caps(self: &mut Self, id: NodeId) {
        let caps = self.ast_ref().ext(id).closure.captures;
        let mut_caps = self.ast_ref().ext(id).closure.mut_caps as u64;
        let ref_caps = self.ast_ref().ext(id).closure.ref_caps as u64;
        for i in 0..caps.len {
            let cid = self.ast_ref().list(caps)[i as usize];
            let cty = self.ast_ref().type_of(cid);
            let by_ptr = ((mut_caps | ref_caps) >> i as u64 & 1u64) != 0;
            if by_ptr || !self.tc_value_owns(cty) {
                continue;
            }
            for f in 0..self.icx.nclos {
                if self.tc_capture_index(self.icx.clos_stack[f as usize], cid) >= 0 {
                    let sp = self.ast_ref().at_const(id).span;
                    self.errors.emit_span(
                        dc::CANNOT_TAKE_OWNERSHIP_VALUE_ALSO_CAPTURED,
                        sp,
                        format("cannot take ownership of a value also captured by an enclosing closure"),
                    );
                    break;
                }
            }
            for b in 0..self.nborrows {
                if self.borrows[b as usize].root == cid && self.borrow_dead_after(self.borrows[b as usize], id) {
                    self.borrow_tombstone_at(b);
                }
            }
            self.bc_push_moved(cid);
        }
        let cap_bw = self.nborrows;
        for i in 0..caps.len {
            let cid = self.ast_ref().list(caps)[i as usize];
            for b in 0..cap_bw {
                let bb = self.borrows[b as usize];
                if bb.binding == cid && bb.root != NODE_NONE {
                    self.borrow_push(bb.root, bb.kind, bb.place, id);
                }
            }
        }
        for i in 0..caps.len {
            if (mut_caps >> i as u64 & 1u64) == 0 {
                continue;
            }
            let cid = self.ast_ref().list(caps)[i as usize];
            let cty = self.ast_ref().type_of(cid);
            if cty == TYPE_NONE {
                continue;
            }
            let ck = self.type_at(cty).kind;
            if ck == TypeKind::TYPE_REFERENCE || ck == TypeKind::TYPE_POINTER {
                continue;
            }
            self.borrow_push(cid, BORROW_MUT, cid, id);
        }
        for i in 0..caps.len {
            if (ref_caps >> i as u64 & 1u64) != 0 {
                let cid = self.ast_ref().list(caps)[i as usize];
                self.borrow_push(cid, BORROW_SHARED, cid, id);
            }
        }
    }

    fn free_is_destructor(self: &Self, mem: NodeId) bool {
        let d = self.ast_ref().resolution_def(mem);
        if d.node == NODE_NONE {
            return true;
        }
        let da = self.mod_ast_ref(d.module);
        let ext = self.enclosing(d.module, d.node, NodeKind::NODE_EXTEND);
        if ext != NODE_NONE {
            let it = da.ext(ext).extend_def.interface_type;
            return it != NODE_NONE && self.is_free_iface(da.resolution_def(it));
        }
        let itf = self.enclosing(d.module, d.node, NodeKind::NODE_INTERFACE);
        return itf != NODE_NONE && self.is_free_iface(DefId { module: d.module, node: itf });
    }

    fn free_leaves_box(self: &mut Self, recv: NodeId) bool {
        let mut vt = self.ast_ref().type_of(recv);
        if vt == TYPE_NONE || self.type_at(vt).kind == TypeKind::TYPE_POINTER {
            return false;
        }
        let mut thru_ref = false;
        if self.type_at(vt).kind == TypeKind::TYPE_REFERENCE {
            thru_ref = true;
            vt = self.type_at(vt).as_data.elem;
        }
        let mut place = recv;
        for _ in 0..self.ast_ref().nnodes() {
            let pn = self.ast_ref().at_const(place);
            let mut base = NODE_NONE;
            if pn.kind == NodeKind::NODE_UNARY && pn.as_unary().op == TokenType::Star {
                base = pn.as_data.unary.operand;
            } else if pn.kind == NodeKind::NODE_MEMBER && !pn.as_member().path {
                base = pn.as_data.member.object;
            } else if pn.kind == NodeKind::NODE_INDEX {
                base = pn.as_data.index.object;
            } else {
                break;
            }
            let bt = self.ast_ref().type_of(base);
            if bt != TYPE_NONE && self.type_at(bt).kind == TypeKind::TYPE_POINTER {
                return false;
            }
            if bt != TYPE_NONE && self.type_at(bt).kind == TypeKind::TYPE_REFERENCE {
                thru_ref = true;
            }
            place = base;
        }
        if !thru_ref {
            return false;
        }
        let f = self.icx.current_fn;
        if f != NODE_NONE && self.ast_ref().at_const(f).kind == NodeKind::NODE_FUNCTION && self.ast_ref().ext(f).function.params.len >= 1 && span_is(
            self.mod_src(self.cur_module()),
            self.ast_ref().at_const(self.ast_ref().ext_name(f)).as_data.name.text,
            "free",
        ) {
            return false;
        }
        return self.tc_holds_box(vt, true, 0);
    }

    fn check_free_receiver(self: &mut Self, mem: NodeId, recv: NodeId) {
        if self.free_is_destructor(mem) && self.free_leaves_box(recv) {
            self.errors.emit_span(
                dc::CANNOT_FREE_BOX_THROUGH_REFERENCE,
                self.ast_ref().at_const(recv).span,
                format(
                    "cannot free a value that holds a Box through a reference: its owner frees it again; assign a new value or free the owner",
                ),
            );
        }
        let rty = *self.type_at(self.ast_ref().type_of(recv));
        let mut thru = NODE_NONE;
        if rty.kind == TypeKind::TYPE_REFERENCE && self.ast_ref().at_const(recv).kind == NodeKind::NODE_IDENTIFIER {
            let rd = self.ast_ref().resolution_def(recv);
            if rd.module == self.cur_module() {
                thru = rd.node;
            }
        } else if rty.kind != TypeKind::TYPE_POINTER {
            thru = self.place_through_binding(recv);
        }
        let mut through_owner = false;
        let mut i: u32 = 0;
        while thru != NODE_NONE && i < self.nborrows && !through_owner {
            let b = self.borrows[i as usize];
            if b.binding == thru && b.root != NODE_NONE {
                let rk = self.ast_ref().at_const(b.root).kind;
                if rk == NodeKind::NODE_LET || rk == NodeKind::NODE_PATTERN_NAME || rk == NodeKind::NODE_IDENTIFIER || rk == NodeKind::NODE_FOR || rk == NodeKind::NODE_INLINE_FOR {
                    if rty.kind == TypeKind::TYPE_REFERENCE {
                        let rsp = self.ast_ref().at_const(recv).span;
                        self.errors.emit_span(
                            dc::CANNOT_FREE_BORROWED_VALUE_OWNING_BINDING,
                            rsp,
                            format("cannot free a borrowed value: its owning binding frees it again at scope exit"),
                        );
                    }
                    through_owner = true;
                }
            }
            i = i + 1;
        }
        if !through_owner && rty.kind != TypeKind::TYPE_POINTER && rty.kind != TypeKind::TYPE_REFERENCE && self.tc_type_is_free(
            self.ast_ref().type_of(recv),
        ) {
            self.tc_mark_move(recv);
        }
    }

    /// Check a method call receiver: reject borrowing from an owned temporary, verify `.free()` and
    /// by-value `self` ownership rules, and record the receiver borrow.
    pub(package) fn check_call_receiver(
        self: &mut Self,
        callee_id: NodeId,
        fmod: ModuleId,
        params: NodeList,
        returns: NodeList,
    ) {
        let mem = self.ast_ref().at_const(callee_id).as_data.member.member;
        let recv = self.ast_ref().at_const(callee_id).as_data.member.object;
        let rvk = self.type_at(self.ast_ref().type_of(recv)).kind;
        let recv_is_owned_temp = !self.is_place(recv) && rvk != TypeKind::TYPE_REFERENCE && rvk != TypeKind::TYPE_POINTER;
        let mut self_by_ref = true;
        if params.len >= 1 {
            let p0 = self.mod_ast_ref(fmod).list(params)[0];
            let pt = self.mod_ast_ref(fmod).at_const(p0).as_data.parameter.ty;
            self_by_ref = pt == NODE_NONE || self.mod_ast_ref(fmod).at_const(pt).kind == NodeKind::NODE_REFERENCE_TYPE;
        }
        // Reject reference-returning `&self`/`&mut self` calls on owned rvalues: the returned
        // reference would outlive the temporary. By-value `self` methods return borrows already held inside `self`.
        if returns.len == 1 && recv_is_owned_temp && self_by_ref {
            let r0 = self.mod_ast_ref(fmod).list(returns)[0];
            if self.mod_ast_ref(fmod).at_const(r0).is_ref_type() {
                let rsp = self.ast_ref().at_const(recv).span;
                self.errors.emit_span(
                    dc::CANNOT_BORROW_INTO_TEMPORARY_VALUE_BIND,
                    rsp,
                    format("cannot borrow into a temporary value; bind it to a variable first"),
                );
            }
        }
        let is_free = span_is(self.mod_src(self.cur_module()), self.ast_ref().at_const(mem).as_data.name.text, "free");
        if is_free {
            self.check_free_receiver(mem, recv);
            return;
        }
        let p0 = self.mod_ast_ref(fmod).list(params)[0];
        let pt = self.mod_ast_ref(fmod).at_const(p0).as_data.parameter.ty;
        let mut ptk = NodeKind::NODE_NONE_KIND;
        if pt != NODE_NONE {
            ptk = self.mod_ast_ref(fmod).at_const(pt).kind;
        }
        if ptk != NodeKind::NODE_POINTER_TYPE && ptk != NodeKind::NODE_REFERENCE_TYPE {
            let rt = *self.type_at(self.ast_ref().type_of(recv));
            if rt.kind == TypeKind::TYPE_REFERENCE && self.tc_value_owns(rt.as_data.elem) {
                self.errors.emit_span(
                    dc::CANNOT_CALL_VALUE_SELF_METHOD_THROUGH,
                    self.ast_ref().at_const(recv).span,
                    format(
                        "cannot move a Free value out of a reference to call a by-value 'self' method (it would be freed twice); call it on the owner, or take '&self'",
                    ),
                );
            }
            if self.ast_ref().deref_use_at(mem) != null {
                self.borrow_report_conflict(recv, BORROW_SHARED, recv);
            }
        } else {
            let mut bk = BORROW_SHARED;
            if self.mod_ast_ref(fmod).at_const(pt).as_indirect_type().qualifier == TypeQualifier::TYPE_QUAL_MUT {
                bk = BORROW_MUT;
            }
            let mut ret_ref = false;
            if returns.len == 1 {
                let rr0 = self.mod_ast_ref(fmod).list(returns)[0];
                let rtn = self.mod_ast_ref(fmod).slot_type_node(rr0);
                ret_ref = rtn != NODE_NONE && self.mod_ast_ref(fmod).at_const(rtn).is_ref_type();
            }
            if ret_ref {
                self.borrow_create(recv, bk, recv);
            } else {
                self.borrow_report_conflict(recv, bk, recv);
            }
        }
    }
    pub(package) fn tc_ref_typenode_lt(self: &Self, tyn: NodeId) tok::Span {
        if tyn == NODE_NONE {
            return tok::Span { start: 0, end: 0 };
        }
        let n = self.ast_ref().at_const(tyn);
        if !n.is_ref_type() {
            return tok::Span { start: 0, end: 0 };
        }
        return self.tc_lt_name(n.as_data.indirect_type.lifetime);
    }

    /// Return packed callee resolution (`fmod << 40 | fdecl << 8 | receiver_skip`) from the
    /// typechecker's `call_info` side table, or `0` when absent.
    pub(package) fn bc_call_info(self: &Self, id: NodeId) u64 {
        return self.ast_ref().call_info_of(id).unwrap_or(0u64);
    }
}
