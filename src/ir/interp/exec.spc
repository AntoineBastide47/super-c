// Core IR interpreter loop (`run_interp`), place/operand/rvalue/aggregate evaluation, zeroing,
// string/slice/pointer materialization, SIMD vector ops, and scalar arithmetic/casts.
import ir::interp::core as *;
import ir::interp::calls as *;
import ir::interp::eval as *;
import std::spec::seq as *;
import math;
import ast::ast as *;
import module::loader as loader;
import ir::core as ir;
import ir::cpu_features as cf;
import ir::layout as lay;
import lexer::token as tok;
import lexer::token_type as *;
import utils::persist as *;
import typechecker::render as rnd;

extend Interp {
    pub(module) fn zero_of(self: &mut Self, m: ModuleId, t: TypeId, depth: i32) IVal {
        if depth > CLONE_MAX_DEPTH || t == TYPE_NONE {
            return none();
        }
        let a = self.p().module_ast_const(m);
        let y = *a.type_at(t);
        if y.kind == TypeKind::TYPE_BUILTIN {
            let b = y.builtin();
            if b == BuiltinType::BT_BOOL {
                return iv_bool(m, t, false);
            }
            if b == BuiltinType::BT_F32 || b == BuiltinType::BT_F64 {
                return iv_float(m, t, 0.0);
            }
            if b == BuiltinType::BT_C32 || b == BuiltinType::BT_C64 || b == BuiltinType::BT_VALIST || b == BuiltinType::BT_VOID {
                return none();
            }
            return iv_int(m, t, 0);
        }
        if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_FUNCTION {
            return iv_ptr(m, t, 0, 0);
        }
        if y.kind == TypeKind::TYPE_MASK {
            return iv_int(m, t, 0);
        }
        if y.kind == TypeKind::TYPE_OPAQUE {
            return IVal { kind: IV_UNIT, tm: m, ty: t, i: 0, f: 0.0 };
        }
        if y.kind == TypeKind::TYPE_ARRAY || y.kind == TypeKind::TYPE_SIMD {
            let n = self.arr_count(m, &y, 0, NODE_NONE, 0, null, null);
            if n <= 0 {
                return none();
            }
            let id = self.obj_new(n as u64);
            if id == 0 {
                return none();
            }
            let ez = self.zero_of(m, y.as_data.arr.elem, depth + 1);
            if ez.kind == IV_NONE {
                return none();
            }
            let _ = self.obj_fill(id, 0, n as u64, ez, depth + 1);
            self.vec_tag(id, m, t);
            return IVal { kind: IV_OBJ, tm: m, ty: t, i: id, f: 0.0 };
        }
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_INSTANCE {
            let mut dm = y.module;
            let mut dn = y.as_data.decl;
            let mut inst = TyInstance {};
            let mut has_inst = false;
            if y.kind == TypeKind::TYPE_INSTANCE {
                inst = *a.instance(y.as_data.inst);
                dm = inst.module;
                dn = inst.decl;
                has_inst = true;
            }
            let da = self.p().module_ast_const(dm);
            if da.at_const(dn).kind != NodeKind::NODE_STRUCT || has_inst && self.is_prelude_decl(dm, dn, "Box") {
                return none();
            }
            let is_union = da.ext_agg(dn).is_union;
            if self.user_free(dm, dn) {
                return none();
            }
            let nf = self.field_count(dm, dn);
            let id = self.obj_decl(nf, dm, dn);
            if id == 0 {
                return none();
            }
            if has_inst {
                self.obj_mut(id).nargs = inst.n;
                for gi in 0..inst.n {
                    let mut gm2: ModuleId = m;
                    let mut gt2 = inst.args[gi as usize];
                    let _ = self.rty_arg(m, inst.args[gi as usize], &mut gm2, &mut gt2);
                    self.obj_mut(id).am[gi as usize] = gm2;
                    self.obj_mut(id).at[gi as usize] = gt2;
                }
            }
            let mut zam: [ModuleId; OBJ_ARGS] = [[0] = 0];
            let mut zat: [TypeId; OBJ_ARGS] = [[0] = TYPE_NONE];
            let mut zn: u8 = 0;
            if has_inst {
                zn = inst.n;
                for gi in 0..zn {
                    zam[gi as usize] = self.obj_ref(id).am[gi as usize];
                    zat[gi as usize] = self.obj_ref(id).at[gi as usize];
                }
            }
            let mut si: usize = 0;
            for i in 0..pick(is_union && nf != 0, 1, nf) {
                let fv = self.zero_field(dm, dn, zn, &zam[0], &zat[0], i);
                self.failed = false;
                if fv.kind == IV_NONE {
                    return none();
                }
                self.obj_mut(id).slots.set(si, fv);
                si += 1;
            }
            if is_union && nf != 0 {
                self.obj_mut(id).uactive = 0;
            }
            return IVal { kind: IV_OBJ, tm: m, ty: t, i: id, f: 0.0 };
        }
        return none();
    }

    /// Execute `b` with `args` bound to parameter locals; returns slot 0 (`IV_UNIT` if void) and leaves
    /// all return slots in `self.rets` until the next frame executes.

    pub(module) fn run_interp(self: &mut Self, b: &ir::CoreBody, args: &Vector<IVal>) IVal {
        let env = self.obj_new(b.locals_len() as u32);
        if env == 0 {
            return none();
        }
        self.obj_mut(env).frame = 1;
        self.in_run += 1;
        for i in 0..args.len() {
            let li = b.returns as usize + i;
            if li < b.locals_len() {
                let lty = b.local(li as u32).ty;
                let a0 = *args.at(i);
                let mut av = if a0.kind != IV_OBJ && a0.kind != IV_STR && a0.kind != IV_PTR {
                    a0
                } else if self.ref_like(b.module, lty) {
                    a0
                } else {
                    self.obj_clone(a0, 0)
                };
                if av.kind == IV_OBJ || av.kind == IV_PTR {
                    av = self.maybe_slice_wrap(b.module, lty, av);
                }
                self.obj_mut(env).slots.set(li, av);
            }
        }
        let all = !self.pa_on && !unsafe (&*self.pkg).contract_checks_run(b.module);
        let mut blk = b.entry;
        if b.contracts.len() != 0 {
            blk = self.past_contract_site(b, blk, all);
        }
        let mut r = none();
        loop {
            if blk as usize >= b.blocks_len() {
                let _ = self.bail();
                break;
            }
            let bb = b.block(blk);
            let mut si: u32 = 0;
            while si < bb.stmt_len && !self.failed {
                let s = b.stmt(bb.stmt_start + si);
                if self.lint_on && self.in_run == 1 {
                    self.top_span = s.span;
                }
                if s.kind == ir::ST_ASSIGN {
                    if !self.tick() {
                        break;
                    }
                    let v = self.rvalue(b, env, s.rvalue);
                    if self.failed {
                        self.note_unsup(
                            b.module,
                            s.span,
                            b.rvalue(s.rvalue).kind,
                            ir::IR_NONE as u8,
                            DefId { module: 0, node: NODE_NONE },
                        );
                        break;
                    }
                    self.write_place(b, env, s.place, v);
                }
                si += 1;
            }
            if self.failed {
                break;
            }
            if !self.tick() {
                break;
            }
            let t = bb.term;
            if self.lint_on && self.in_run == 1 {
                self.top_span = t.span;
            }
            if t.kind == ir::TM_GOTO || t.kind == ir::TM_DROP {
                blk = t.t0;
                if b.contracts.len() != 0 {
                    blk = self.past_contract_site(b, blk, all);
                }
            } else if t.kind == ir::TM_SWITCH {
                let d = self.operand(b, env, t.a);
                if d.kind != IV_INT && d.kind != IV_BOOL {
                    let _ = self.bail();
                    self.note_unsup(b.module, t.span, ir::IR_NONE as u8, t.kind, t.callee);
                    break;
                }
                let mut target = t.t0;
                for k in 0..t.sw_len {
                    let pair = b.switch_pair((t.sw_start + k) as usize);
                    if (pair >> 32) as i64 == (d.i & 0xFFFFFFFF) {
                        target = (pair & 0xFFFFFFFFu64) as u32;
                        break;
                    }
                }
                blk = target;
            } else if t.kind == ir::TM_ASSERT {
                if t.proved == ir::CP_ASSUME {
                    blk = t.t0;
                    continue;
                }
                let c = self.operand(b, env, t.a);
                if c.kind != IV_BOOL || c.i == 0 {
                    if self.pa_on && !self.failed && c.kind == IV_BOOL {
                        self.assert_failed(b, blk, t.span);
                    }
                    let _ = self.bail();
                    break;
                }
                blk = t.t0;
            } else if t.kind == ir::TM_RETURN {
                self.rets.truncate(0);
                if b.returns != 0 {
                    for ri in 0..b.returns {
                        self.rets.push(self.obj_ref(env).slots[ri as usize]);
                    }
                    r = *self.rets.at(0);
                } else {
                    r = iv_unit();
                }
                break;
            } else if t.kind == ir::TM_CALL {
                if !self.call(b, env, &t) {
                    self.note_unsup(b.module, t.span, ir::IR_NONE as u8, t.kind, t.callee);
                    break;
                }
                blk = t.t0;
            } else {
                let _ = self.bail();
                self.note_unsup(b.module, t.span, ir::IR_NONE as u8, t.kind, t.callee);
                break;
            }
        }
        self.in_run -= 1;
        if self.failed {
            return none();
        }
        return r;
    }

    pub(module) fn str_materialize(self: &mut Self, m: ModuleId, v: IVal) IVal {
        let sp = tok::Span { start: (v.i >> 32) as u32, end: (v.i & 0xFFFFFFFF) as u32 };
        let src = self.src_of(m);
        if sp.end < sp.start || sp.end as usize > src.len() {
            return self.bail();
        }
        let form = v.f as i64;
        let ttk = ((form & 0xFF) as u8) as TokenType;
        let seg = (form & 256) != 0;
        let raw = ttk == TokenType::RawStringLiteral || ttk == TokenType::MatchertextLiteral;
        let mut i = sp.start;
        let mut endpos = sp.end;
        if sp.end == sp.start {} else if !seg && ttk == TokenType::MatchertextLiteral {
            while i < sp.end && src.byte_at(i as usize) != 34 {
                i += 1;
            }
            if i + 2 >= sp.end {
                return self.bail();
            }
            i += 2;
            endpos = sp.end - 2;
        } else if !seg && ttk == TokenType::RawStringLiteral && sp.end > sp.start && src.byte_at(sp.start as usize) != 34 && src.byte_at(
            sp.start as usize,
        ) != 35 {} else if !seg {
            let mut hashes: u32 = 0;
            while i < sp.end && src.byte_at(i as usize) != 34 {
                if src.byte_at(i as usize) == 35 {
                    hashes += 1;
                }
                i += 1;
            }
            if i >= sp.end {
                return self.bail();
            }
            i += 1;
            endpos = sp.end - 1;
            if raw {
                endpos -= hashes;
            }
        }
        if endpos - i > 4096 {
            return self.bail();
        }
        let mut text = String::new();
        while i < endpos {
            let c = src.byte_at(i as usize);
            i += 1;
            if seg && ttk != TokenType::MatchertextLiteral && (c == 123 || c == 125) && i < endpos && src.byte_at(
                i as usize,
            ) == c {
                i += 1;
            }
            text.push_byte(c);
        }
        let mut dec = String::new();
        if raw {
            dec.push_string(&text);
        } else {
            tok::str_decode(&text, &mut dec);
        }
        let mut bytes = Vector::<u8>::with_capacity(dec.len());
        for k in 0..dec.len() {
            bytes.push(dec.as_str().byte_at(k));
        }
        return self.str_object(m, v.ty, &mut bytes);
    }

    pub(module) fn make_str_val(
        self: &mut Self,
        dm: ModuleId,
        dn: NodeId,
        tm: ModuleId,
        ty: TypeId,
        ptr: *const u8,
        nb: u32,
        is_static: bool,
        as_ptr: bool,
    ) IVal {
        let block = if is_static {
            self.obj_static(nb + 1)
        } else {
            self.obj_new(nb + 1)
        };
        if block == 0 {
            return none();
        }
        self.obj_mut(block).heap = 1;
        self.obj_mut(block).bytes = nb + 1;
        self.obj_mut(block).em = 0;
        self.obj_mut(block).et = Ast::builtin(BuiltinType::BT_U8);
        self.obj_mut(block).esz = 1;
        for k in 0..nb {
            self.obj_mut(block).slots.set(
                k as usize,
                iv_int(0, Ast::builtin(BuiltinType::BT_U8), unsafe ptr[k as usize]),
            );
        }
        self.obj_mut(block).slots.set(nb as usize, iv_int(0, Ast::builtin(BuiltinType::BT_U8), 0));
        if as_ptr {
            return iv_ptr(0, ty, block, 0);
        }
        let dv = self.decl_view(dm, dn);
        if dv.fp < 0 || dv.fl < 0 {
            return if is_static {
                self.bail()
            } else {
                none()
            };
        }
        let so = self.obj_decl(self.field_count(dm, dn), dm, dn);
        if so == 0 {
            return none();
        }
        self.obj_mut(so).slots.set(dv.fp as usize, iv_ptr(0, TYPE_NONE, block, 0));
        self.obj_mut(so).slots.set(dv.fl as usize, iv_int(0, Ast::builtin(BuiltinType::BT_USIZE), nb));
        return IVal { kind: IV_OBJ, tm: tm, ty: ty, i: so, f: 0.0 };
    }

    fn str_object(self: &mut Self, m: ModuleId, ty: TypeId, bytes: &mut Vector<u8>) IVal {
        let a = self.p().module_ast_const(m);
        let mut dm: ModuleId = 0;
        let mut dn = NODE_NONE;
        let ptr = ty != TYPE_NONE && a.type_at(ty).kind == TypeKind::TYPE_POINTER;
        if ty != TYPE_NONE {
            let y = *a.type_at(ty);
            if y.kind == TypeKind::TYPE_STRUCT {
                dm = y.module;
                dn = y.as_data.decl;
            } else if y.kind == TypeKind::TYPE_INSTANCE {
                let it2 = *a.instance(y.as_data.inst);
                dm = it2.module;
                dn = it2.decl;
            }
        }
        if dn == NODE_NONE && !ptr {
            return self.bail();
        }
        return self.make_str_val(dm, dn, m, ty, bytes.as_slice().ptr, bytes.len() as u32, true, ptr);
    }

    fn arr_widen(self: &mut Self, rm: ModuleId, y: Ty, v: IVal) IVal {
        let want_len = self.arr_count(rm, &y, 0, NODE_NONE, 0, null, null);
        let vid = v.i as u32;
        if !self.obj_valid(vid) || want_len <= 0 {
            return v;
        }
        {
            let op = self.obj_ref(vid);
            if op.dn != NODE_NONE || op.heap != 0 || op.is_enum != 0 || op.clos != 0 {
                return v;
            }
        }
        let have = self.obj_ref(vid).slots.len() as i64;
        if have >= want_len {
            return v;
        }
        let mut em2 = rm;
        let mut et2 = y.as_data.arr.elem;
        let _ = self.rty(rm, y.as_data.arr.elem, &mut em2, &mut et2);
        let ez = self.zero_of(em2, et2, 0);
        self.failed = false;
        if ez.kind == IV_NONE {
            return v;
        }
        if self.live_slots + (want_len - have) as u64 > self.max_slots {
            return v;
        }
        self.live_slots += (want_len - have) as u64;
        for _ in have..want_len {
            let cloned = self.obj_clone(ez, 0);
            let c0 = self.obj_ref(v.i as u32).slots.capacity();
            self.obj_mut(v.i as u32).slots.push(none());
            self.slot_cap += (self.obj_ref(v.i as u32).slots.capacity() - c0) as u64;
            self.store(v.i as u32, self.obj_ref(v.i as u32).slots.len() - 1, cloned);
        }
        return v;
    }

    pub(module) fn maybe_slice_wrap(self: &mut Self, m: ModuleId, want: TypeId, v: IVal) IVal {
        if v.kind != IV_OBJ || want == TYPE_NONE {
            return v;
        }
        let mut rm: ModuleId = 0;
        let mut rt = TYPE_NONE;
        if !self.rty(m, want, &mut rm, &mut rt) {
            return v;
        }
        let y = *self.p().module_ast_const(rm).type_at(rt);
        if y.kind == TypeKind::TYPE_ARRAY {
            return self.arr_widen(rm, y, v);
        }
        if y.kind != TypeKind::TYPE_INSTANCE {
            return v;
        }
        let it = *self.p().module_ast_const(rm).instance(y.as_data.inst);
        let dv = self.decl_view(it.module, it.decl);
        if dv.fp < 0 || dv.fl < 0 {
            return v;
        }
        let vid = v.i as u32;
        if !self.obj_valid(vid) {
            return v;
        }
        let n = {
            let op = self.obj_ref(vid);
            if op.dm == it.module && op.dn == it.decl {
                return v;
            }
            if op.dn != NODE_NONE || op.heap != 0 || op.is_enum != 0 || op.clos != 0 {
                return v;
            }
            op.slots.len() as i64
        };
        let w = self.slice_view(m, want, vid, 0, n);
        if w.kind == IV_OBJ {
            return w;
        }
        self.failed = false;
        return v;
    }

    pub(module) fn slice_view(self: &mut Self, m: ModuleId, sty: TypeId, obj: u32, off: u32, n: i64) IVal {
        let mut rm: ModuleId = 0;
        let mut rt = TYPE_NONE;
        if !self.rty(m, sty, &mut rm, &mut rt) {
            return none();
        }
        let y = *self.p().module_ast_const(rm).type_at(rt);
        if y.kind != TypeKind::TYPE_INSTANCE {
            return none();
        }
        let it = *self.p().module_ast_const(rm).instance(y.as_data.inst);
        let sm = it.module;
        let sn = it.decl;
        let dv = self.decl_view(sm, sn);
        let ptr_i = dv.fp;
        let len_i = dv.fl;
        if ptr_i < 0 || len_i < 0 || n < 0 {
            return none();
        }
        let so = self.obj_decl(self.field_count(sm, sn), sm, sn);
        if so == 0 {
            return none();
        }
        self.obj_mut(so).nargs = 1;
        self.obj_mut(so).am[0] = if it.n > 0 {
            rm
        } else {
            0
        };
        self.obj_mut(so).at[0] = if it.n > 0 {
            it.args[0]
        } else {
            TYPE_NONE
        };
        self.obj_mut(so).slots.set(ptr_i as usize, iv_ptr(0, TYPE_NONE, obj, off));
        self.obj_mut(so).slots.set(len_i as usize, iv_int(0, Ast::builtin(BuiltinType::BT_USIZE), n));
        return IVal { kind: IV_OBJ, tm: m, ty: sty, i: so, f: 0.0 };
    }

    pub(module) fn str_bytes(self: &mut Self, v: IVal, out: &mut Vector<u8>) bool {
        let mut sv = v;
        if sv.kind == IV_STR {
            sv = self.str_materialize(sv.tm, sv);
            if self.failed || sv.kind != IV_OBJ {
                self.failed = false;
                return false;
            }
        }
        if sv.kind != IV_OBJ {
            return false;
        }
        let sid = sv.i as u32;
        if !self.obj_valid(sid) || self.obj_ref(sid).dn == NODE_NONE {
            return false;
        }
        let dm = self.obj_ref(sid).dm;
        let dn = self.obj_ref(sid).dn;
        let dv = self.decl_view(dm, dn);
        let ptr_i = dv.fp;
        let len_i = dv.fl;
        if ptr_i < 0 || len_i < 0 {
            return false;
        }
        let pv = self.obj_ref(sid).slots[ptr_i as usize];
        let lv = self.obj_ref(sid).slots[len_i as usize];
        return self.ptr_bytes(pv, lv, out);
    }

    pub(module) fn ptr_bytes(self: &mut Self, pv: IVal, lv: IVal, out: &mut Vector<u8>) bool {
        if lv.kind != IV_INT || lv.i < 0 {
            return false;
        }
        if lv.i == 0 {
            return true;
        }
        if pv.kind != IV_PTR || pv_obj(pv) == 0 {
            return false;
        }
        let bid = pv_obj(pv);
        if !self.obj_valid(bid) || self.obj_ref(bid).dead != 0 {
            return false;
        }
        let off = pv_off(pv) as u64;
        if off + lv.i as u64 > self.obj_ref(bid).slots.len() as u64 {
            return false;
        }
        for i in 0..lv.i {
            let bv = self.obj_ref(bid).slots[(off + i as u64) as usize];
            if bv.kind != IV_INT {
                return false;
            }
            out.push((bv.i & 0xff) as u8);
        }
        return true;
    }

    fn ptr_elem(
        self: &mut Self,
        b: &ir::CoreBody,
        p: IVal,
        idx: i64,
        ty: TypeId,
        obj: &mut u32,
        slot: &mut u32,
        out: &mut IVal,
    ) bool {
        if p.kind != IV_PTR {
            return self.fail();
        }
        let tid = pv_obj(p);
        if tid == 0 {
            if pv_off(p) != 0 {
                if self.zst_cell(b, ty, obj, slot) {
                    *out = self.obj_ref(*obj).slots[0];
                    return true;
                }
                return self.fail();
            }
            self.it_trap(IT_TRAP_UB_NULL_DEREF, "null dereference");
            return false;
        }
        if !self.obj_valid(tid) || self.obj_ref(tid).item == 2 {
            return self.fail();
        }
        let td = self.obj_ref(tid).dead;
        if td != 0 {
            return self.dead_trap(td);
        }
        let no = pv_off(p) as i64 + idx;
        if no < 0 || no as usize >= self.obj_ref(tid).slots.len() {
            let fe = self.flat_elem(tid, no, obj, slot);
            if fe == FE_OK {
                *out = self.obj_ref(*obj).slots[(*slot) as usize];
                return true;
            }
            if fe == FE_UNKNOWN {
                return self.fail();
            }
            self.it_trap(IT_TRAP_UB_OOB, "out-of-bounds access");
            return false;
        }
        *obj = tid;
        *slot = no as u32;
        *out = self.obj_ref(tid).slots[no as usize];
        return true;
    }

    pub(module) fn resolve_place(
        self: &mut Self,
        b: &ir::CoreBody,
        env: u32,
        pid: ir::PlaceId,
        obj: &mut u32,
        slot: &mut u32,
    ) bool {
        // Phase 1: anchor `(obj, slot)` at the base local (or its lazily materialized `LS_STATIC_REF` item cell).
        let pl = b.place(pid);
        *obj = env;
        *slot = pl.base;
        if b.local(pl.base).storage == ir::LS_STATIC_REF {
            let mut cref = self.obj_ref(env).slots[pl.base as usize];
            if cref.kind == IV_NONE {
                let cell = self.item_cell(b.local(pl.base).item);
                if cell == 0 {
                    return false;
                }
                cref = iv_ptr(0, TYPE_NONE, cell, 0);
                self.obj_mut(env).slots.set(pl.base as usize, cref);
            }
            *obj = pv_obj(cref);
            *slot = 0;
            if self.obj_ref(*obj).item == 2 {
                return self.fail();
            }
        }
        // Phase 2: step through projections (string materialization, derefs, struct/union fields, slice/array/ptr indices, downcasts).
        let mut cur = self.obj_ref(*obj).slots[(*slot) as usize];
        for i in 0..pl.proj_len {
            let pj = b.proj(pl.proj_start + i);
            if cur.kind == IV_STR {
                let sv = self.str_materialize(cur.tm, cur);
                if self.failed || sv.kind != IV_OBJ {
                    return self.fail();
                }
                self.store(*obj, (*slot) as usize, sv);
                cur = sv;
            }
            if pj.kind == ir::PJ_DEREF {
                if cur.kind == IV_OBJ {
                    if i + 1 == pl.proj_len {
                        self.deref_obj = cur.i as u32;
                    }
                    continue;
                }
                if cur.kind != IV_PTR {
                    return self.fail();
                }
                if !self.ptr_elem(b, cur, 0, pj.ty, obj, slot, &mut cur) {
                    return false;
                }
                continue;
            }
            let mut idx: i64 = -1;
            let mut is_union = false;
            if pj.kind == ir::PJ_FIELD {
                if pj.data == ir::PJ_UNION_FIELD {
                    is_union = true;
                }
                if pj.sub != NODE_NONE {
                    let mut dm: ModuleId = 0;
                    let mut dn = NODE_NONE;
                    if cur.kind == IV_OBJ {
                        let cid = cur.i as u32;
                        if self.obj_valid(cid) && self.obj_ref(cid).dn != NODE_NONE {
                            dm = self.obj_ref(cid).dm;
                            dn = self.obj_ref(cid).dn;
                        }
                    }
                    if dn == NODE_NONE {
                        let a = self.p().module_ast_const(cur.tm);
                        if cur.ty == TYPE_NONE {
                            return self.fail();
                        }
                        let y = *a.type_at(cur.ty);
                        if y.kind == TypeKind::TYPE_STRUCT {
                            dm = y.module;
                            dn = y.as_data.decl;
                        } else if y.kind == TypeKind::TYPE_INSTANCE {
                            let it2 = *a.instance(y.as_data.inst);
                            dm = it2.module;
                            dn = it2.decl;
                        } else {
                            return self.fail();
                        }
                    }
                    idx = self.field_ordinal(dm, dn, pj.sub);
                } else if pj.data != ir::IR_NONE && !is_union {
                    idx = pj.data;
                }
            } else if pj.kind == ir::PJ_INDEX_CONST {
                idx = pj.data;
            } else if pj.kind == ir::PJ_INDEX_OP {
                let iv = self.operand(b, env, pj.data);
                if iv.kind != IV_INT {
                    return self.fail();
                }
                idx = iv.i;
            } else if pj.kind == ir::PJ_DOWNCAST {
                if cur.kind != IV_OBJ {
                    return self.fail();
                }
                continue;
            } else {
                return self.fail();
            }
            if cur.kind == IV_OBJ && (pj.kind == ir::PJ_INDEX_CONST || pj.kind == ir::PJ_INDEX_OP) {
                let vid = cur.i as u32;
                if self.obj_valid(vid) && self.obj_ref(vid).dn != NODE_NONE {
                    let vdm = self.obj_ref(vid).dm;
                    let vdn = self.obj_ref(vid).dn;
                    let dv = self.decl_view(vdm, vdn);
                    let vk = dv.kind;
                    let pord = dv.p;
                    let lord = dv.l;
                    if vk == 1 {
                        let lenv = self.obj_ref(vid).slots[lord as usize];
                        if lenv.kind == IV_INT && (idx < 0 || idx >= lenv.i) {
                            self.it_trap(IT_TRAP_UB_OOB, "out-of-bounds access");
                            return false;
                        }
                        cur = self.obj_ref(vid).slots[pord as usize];
                        if cur.kind != IV_PTR {
                            return self.fail();
                        }
                    } else if vk == 2 {
                        cur = self.obj_ref(vid).slots[pord as usize];
                    }
                }
            }
            if idx >= 0 && cur.kind == IV_PTR && (pj.kind == ir::PJ_INDEX_CONST || pj.kind == ir::PJ_INDEX_OP) {
                if !self.ptr_elem(b, cur, idx, pj.ty, obj, slot, &mut cur) {
                    return false;
                }
                continue;
            }
            if idx >= 0 && cur.kind != IV_OBJ && cur.kind != IV_NONE && (pj.kind == ir::PJ_INDEX_CONST || pj.kind == ir::PJ_INDEX_OP) {
                if !self.obj_valid(*obj) {
                    return self.fail();
                }
                let ns = (*slot) as i64 + idx;
                if ns < 0 || ns as usize >= self.obj_ref(*obj).slots.len() {
                    let fe = self.flat_elem(*obj, ns, obj, slot);
                    if fe == FE_OK {
                        cur = self.obj_ref(*obj).slots[(*slot) as usize];
                        continue;
                    }
                    if fe == FE_UNKNOWN {
                        return self.fail();
                    }
                }
                if ns < 0 || ns as usize >= self.obj_ref(*obj).slots.len() {
                    self.it_trap(IT_TRAP_UB_OOB, "out-of-bounds access");
                    return false;
                }
                *slot = ns as u32;
                cur = self.obj_ref(*obj).slots[ns as usize];
                continue;
            }
            if idx < 0 || cur.kind != IV_OBJ {
                return self.fail();
            }
            let id = cur.i as u32;
            if !self.obj_valid(id) {
                return self.fail();
            }
            let mut base_slot = idx;
            if self.obj_ref(id).is_enum != 0 {
                base_slot = idx + 1;
            }
            if base_slot < 0 || base_slot as usize >= self.obj_ref(id).slots.len() {
                if pj.kind == ir::PJ_INDEX_CONST || pj.kind == ir::PJ_INDEX_OP {
                    self.it_trap(IT_TRAP_UB_OOB, "out-of-bounds access");
                } else {
                    self.failed = true;
                }
                return false;
            }
            let uact0 = self.obj_ref(id).uactive;
            if is_union && uact0 >= 0 && uact0 != base_slot as i32 && self.obj_ref(id).slots[base_slot as usize].kind == IV_NONE && self.obj_ref(
                id,
            ).slots[uact0 as usize].kind == IV_INT && (!self.pun_ok || i + 1 != pl.proj_len) {
                let mut zam: [ModuleId; OBJ_ARGS] = [[0] = 0];
                let mut zat: [TypeId; OBJ_ARGS] = [[0] = TYPE_NONE];
                let zn = self.obj_ref(id).nargs;
                for gi in 0..zn {
                    zam[gi as usize] = self.obj_ref(id).am[gi as usize];
                    zat[gi as usize] = self.obj_ref(id).at[gi as usize];
                }
                let (zdm, zdn) = (self.obj_ref(id).dm, self.obj_ref(id).dn);
                let mut z = self.zero_field(zdm, zdn, zn, &zam[0], &zat[0], base_slot as u32);
                self.failed = false;
                if z.kind == IV_NONE {
                    return self.fail();
                }
                if base_slot == 0 && self.p().is_prelude_item(DefId { module: zdm, node: zdn }, "Uninit") {
                    z = self.mark_uninit(z, 0);
                }
                let op = self.obj_mut(id);
                op.slots.set(base_slot as usize, z);
                let prev_u = op.uactive as usize;
                op.slots.set(prev_u, none());
                op.uactive = base_slot as i32;
            }
            let uact1 = self.obj_ref(id).uactive;
            if is_union && uact1 >= 0 && uact1 != base_slot as i32 {
                let av = self.obj_ref(id).slots[uact1 as usize];
                if !self.pun_ok || i + 1 != pl.proj_len || av.kind != IV_INT && av.kind != IV_FLOAT {
                    return self.fail();
                }
                self.pun_slot = base_slot;
                base_slot = uact1;
            }
            *obj = id;
            *slot = base_slot as u32;
            cur = self.obj_ref(id).slots[base_slot as usize];
        }
        return true;
    }

    fn zst_cell(self: &mut Self, b: &ir::CoreBody, ty: TypeId, obj: &mut u32, slot: &mut u32) bool {
        let mut m: ModuleId = 0;
        let mut t = TYPE_NONE;
        if !self.rty(b.module, ty, &mut m, &mut t) {
            return false;
        }
        let l = self.lsvc.layout(m, t);
        if !l.ok || l.size != 0 {
            return false;
        }
        if self.zcell == 0 {
            self.zcell = self.obj_static(1);
            if self.zcell == 0 {
                return false;
            }
        }
        *obj = self.zcell;
        *slot = 0;
        return true;
    }

    fn read_place(self: &mut Self, b: &ir::CoreBody, env: u32, pid: ir::PlaceId) IVal {
        let pl = b.place(pid);
        if pl.proj_len == 0 && b.local(pl.base).storage != ir::LS_STATIC_REF {
            return self.obj_ref(env).slots[pl.base as usize];
        }
        let mut obj: u32 = 0;
        let mut slot: u32 = 0;
        self.pun_ok = true;
        self.pun_slot = -1;
        let ok = self.resolve_place(b, env, pid, &mut obj, &mut slot);
        self.pun_ok = false;
        if !ok {
            return none();
        }
        let v = self.obj_ref(obj).slots[slot as usize];
        if self.pun_slot < 0 {
            return v;
        }
        return self.repun(v, b.module, pl.ty);
    }

    fn repun(self: &mut Self, v: IVal, m: ModuleId, t: TypeId) IVal {
        let mut sb = BuiltinType::BT_COUNT;
        let mut db = BuiltinType::BT_COUNT;
        if !self.bt_of(v.tm, v.ty, &mut sb) || !self.bt_of(m, t, &mut db) {
            return self.bail();
        }
        let pw = self.pw();
        let ws = pick(sb == BuiltinType::BT_F32, 32, bt_bits(sb, pw));
        let wd = pick(db == BuiltinType::BT_F32, 32, bt_bits(db, pw));
        if ws != wd {
            return self.bail();
        }
        if self.pa_on && v.kind == IV_FLOAT && v.f != v.f {
            return self.bail();
        }
        return Interp::bits_lane(Interp::lane_bits(v, sb, pw), db, m, t, pw);
    }

    fn place_typed(self: &Self, b: &ir::CoreBody, pid: ir::PlaceId, v: IVal) IVal {
        if v.kind != IV_INT && v.kind != IV_FLOAT {
            return v;
        }
        let pty = b.place(pid).ty;
        if v.ty == pty && v.tm == b.module {
            return v;
        }
        if pty == TYPE_NONE {
            return v;
        }
        if pty <= BuiltinType::BT_COUNT as u32 {
            return IVal { kind: v.kind, tm: b.module, ty: pty, i: v.i, f: v.f };
        }
        let mut pb = BuiltinType::BT_COUNT;
        if !self.bt_of(b.module, pty, &mut pb) || pb == BuiltinType::BT_COUNT {
            return v;
        }
        return IVal { kind: v.kind, tm: b.module, ty: pty, i: v.i, f: v.f };
    }

    pub(module) fn write_place(self: &mut Self, b: &ir::CoreBody, env: u32, pid: ir::PlaceId, v0: IVal) {
        let pl = b.place(pid);
        if pl.proj_len == 0 && b.local(pl.base).storage != ir::LS_STATIC_REF && v0.kind != IV_OBJ && v0.kind != IV_STR && v0.kind != IV_PTR && v0.kind != IV_NONE {
            let v = self.place_typed(b, pid, v0);
            self.obj_mut(env).slots.set(pl.base as usize, v);
            return;
        }
        let v = self.place_typed(b, pid, self.maybe_slice_wrap(b.module, pl.ty, v0));
        let mut obj: u32 = 0;
        let mut slot: u32 = 0;
        self.pun_ok = true;
        self.pun_slot = -1;
        self.deref_obj = 0;
        let ok = self.resolve_place(b, env, pid, &mut obj, &mut slot);
        self.pun_ok = false;
        let target = self.deref_obj;
        self.deref_obj = 0;
        if !ok {
            return;
        }
        if self.pun_slot >= 0 {
            slot = self.pun_slot as u32;
        }
        if v.kind == IV_OBJ && obj == env && pl.proj_len == 0 && self.ref_like(b.module, pl.ty) {
            self.obj_mut(env).slots.set(slot as usize, v);
            return;
        }
        let cv = self.obj_clone(v, 0);
        if v.kind != IV_NONE && cv.kind == IV_NONE {
            self.failed = true;
            return;
        }
        if target != 0 && cv.kind == IV_OBJ && cv.i as u32 != target {
            let sid = cv.i as u32;
            if !self.obj_valid(target) || !self.obj_valid(sid) || self.obj_ref(target).slots.len() != self.obj_ref(sid).slots.len() {
                self.failed = true;
                return;
            }
            let nslots = self.obj_ref(sid).slots.len();
            for k in 0..nslots {
                let sv = self.obj_ref(sid).slots[k];
                self.store(target, k, sv);
            }
            let su = self.obj_ref(sid).uactive;
            self.obj_mut(target).uactive = su;
            return;
        }
        if !self.obj_valid(obj) {
            self.failed = true;
            return;
        }
        let ou = self.obj_ref(obj).uactive;
        let odn = self.obj_ref(obj).dn;
        let odm = self.obj_ref(obj).dm;
        if ou >= 0 || odn != NODE_NONE && obj != env && self.is_union_decl(odm, odn) {
            self.obj_mut(obj).uactive = slot as i32;
        }
        self.store(obj, slot as usize, cv);
    }

    const fn is_union_decl(self: &Self, dm: ModuleId, dn: NodeId) bool {
        let a = self.p().module_ast_const(dm);
        return a.at_const(dn).kind == NodeKind::NODE_STRUCT && a.ext_agg(dn).is_union;
    }

    pub(module) fn operand(self: &mut Self, b: &ir::CoreBody, env: u32, opid: ir::OperandId) IVal {
        let op = b.operand(opid);
        if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
            let v = self.read_place(b, env, op.data);
            return self.place_typed(b, op.data, v);
        }
        if op.kind != ir::OP_CONST {
            return self.bail();
        }
        let c = b.constant(op.data);
        if c.kind == ir::CK_INT {
            if c.val != 0 || c.raw.end <= c.raw.start {
                return iv_int(b.module, c.ty, c.val);
            }
            let s0n = self.src_of(b.module);
            if c.raw.end == c.raw.start + 1 && c.raw.start as usize < s0n.len() && s0n.byte_at(c.raw.start as usize) == 48 {
                return iv_int(b.module, c.ty, 0);
            }
            if c.raw.end as usize <= s0n.len() && s0n.slice(c.raw.start as usize, c.raw.end as usize) == "null" {
                return iv_ptr(b.module, c.ty, 0, 0);
            }
            let mut v: i64 = 0;
            if !c.int_value(s0n, &mut v) {
                return self.bail();
            }
            return iv_int(b.module, c.ty, v);
        }
        if c.kind == ir::CK_BOOL {
            return IVal { kind: IV_BOOL, tm: b.module, ty: c.ty, i: c.val, f: 0.0 };
        }
        if c.kind == ir::CK_UNIT {
            return IVal { kind: IV_UNIT, tm: b.module, ty: c.ty, i: 0, f: 0.0 };
        }
        if c.kind == ir::CK_ITEM {
            if c.targ_len() != 0 {
                return self.assoc_value(b, &c);
            }
            return self.item_value(c.item.module, c.item.node);
        }
        if c.kind == ir::CK_FLOAT {
            let sp = c.raw;
            let s0 = self.src_of(b.module);
            if sp.end <= sp.start || sp.end as usize > s0.len() {
                return self.bail();
            }
            let mut tb = BuiltinType::BT_F64;
            let _ = self.bt_of(b.module, c.ty, &mut tb);
            return switch float_literal_value(s0, sp, tb == BuiltinType::BT_F32) {
                Some(v) => iv_float(b.module, c.ty, v),
                None => self.bail(),
            };
        }
        if c.kind == ir::CK_FBITS {
            let mut tb = BuiltinType::BT_F64;
            let _ = self.bt_of(b.module, c.ty, &mut tb);
            return Interp::bits_lane(c.val as u64, tb, b.module, c.ty, self.pw());
        }
        if c.kind == ir::CK_BYTES {
            let mut bytes = Vector::<u8>::new();
            for k in 0..c.val & 0xFFFFFFFF {
                bytes.push(b.bytes[((c.val >> 32) + k) as usize]);
            }
            return self.str_object(b.module, c.ty, &mut bytes);
        }
        if c.kind == ir::CK_UNDEF {
            let z = self.zero_of(b.module, c.ty, 0);
            if z.kind == IV_NONE {
                return z;
            }
            return self.mark_uninit(z, 0);
        }
        if c.kind == ir::CK_STR {
            let sp = c.raw;
            let v = IVal {
                kind: IV_STR,
                tm: b.module,
                ty: c.ty,
                i: sp.start as i64 << 32 | sp.end as i64,
                f: c.val as f64,
            };
            let pa = self.p().module_ast_const(b.module);
            if c.ty != TYPE_NONE && pa.type_at(c.ty).kind == TypeKind::TYPE_POINTER {
                return self.str_materialize(b.module, v);
            }
            return v;
        }
        return self.bail();
    }

    // Evaluate Core IR rvalue `rid` in frame `env`, dispatching scalar/SIMD arithmetic, casts, refs,
    // aggregates, repeats, closures, slice/len/discriminant ops, and compile-time intrinsics (`sizeof`,
    // `alignof`, `type_info`, `type_id`, custom attributes, checked arithmetic/bounds, `dyn_cast`).
    pub(module) fn rvalue(self: &mut Self, b: &ir::CoreBody, env: u32, rid: ir::RvalueId) IVal {
        // Phase 1: evaluate use, binary/unary (delegating vector operands to `vec_rvalue`), and SIMD rvalues.
        let rv = b.rvalue(rid);
        if rv.kind == ir::RV_USE {
            return self.operand(b, env, rv.a);
        }
        if rv.kind == ir::RV_BINARY {
            let l = self.operand(b, env, rv.a);
            let r = self.operand(b, env, rv.b);
            if self.failed {
                return none();
            }
            if l.kind == IV_OBJ && rv.c != TokenType::EqualEqual as u8 && rv.c != TokenType::BangEqual as u8 {
                return self.vec_rvalue(b, &rv, l, r, none());
            }
            if l.kind == IV_FLOAT && r.kind == IV_FLOAT && ir::generic_cmp(&rv) {
                let mut tb = BuiltinType::BT_F64;
                let _ = self.bt_of(l.tm, l.ty, &mut tb);
                if tb == BuiltinType::BT_F32 || tb == BuiltinType::BT_F64 {
                    let (kl, kr) = (total_key(l.f, tb), total_key(r.f, tb));
                    let res = switch rv.c as TokenType {
                        EqualEqual => kl == kr,
                        BangEqual => kl != kr,
                        LessThan => kl < kr,
                        LessThanEqual => kl <= kr,
                        GreaterThan => kl > kr,
                        _ => kl >= kr,
                    };
                    return iv_bool(b.module, rv.target, res);
                }
            }
            return self.binary(l, r, rv.c, b.module, rv.target);
        }
        if rv.kind == ir::RV_UNARY {
            let v = self.operand(b, env, rv.a);
            if self.failed {
                return none();
            }
            if v.kind == IV_OBJ && (rv.b == TokenType::Minus as u32 || rv.b == TokenType::Tilde as u32) {
                return self.vec_rvalue(b, &rv, v, none(), none());
            }
            let mut rm: ModuleId = 0;
            let mut rt = TYPE_NONE;
            if v.kind == IV_INT && self.rty(b.module, rv.target, &mut rm, &mut rt) {
                let ty = *self.p().module_ast_const(rm).type_at(rt);
                if ty.kind == TypeKind::TYPE_MASK {
                    let n = self.arr_count(rm, &ty, 0, NODE_NONE, 0, null, null) as u64;
                    return iv_int(b.module, rv.target, (~(v.i as u64) & ~0u64 >> 64 - n) as i64);
                }
            }
            return self.unary(v, rv.b as u8, b.module, rv.target);
        }
        if rv.kind == ir::RV_SIMD {
            let mut x: [IVal; 4] = [none(); 4];
            for k in 0..rv.b {
                x[k as usize] = self.operand(b, env, b.oper_arg((rv.a + k) as usize));
            }
            if self.failed {
                return none();
            }
            if rv.c >= ir::SIMD_APPROX_MIN && rv.c <= ir::SIMD_APPROX_SWIZZLE {
                self.it_trap(
                    IT_TRAP_UNSUPPORTED,
                    "std::simd::approx operations are not allowed in compile-time evaluation",
                );
                return self.bail();
            }
            if rv.c >= ir::SIMD_SWIZZLE {
                return self.vec_lanes(b, &rv, &x);
            }
            return self.vec_rvalue(b, &rv, x[0], x[1], x[2]);
        }
        // Phase 2: evaluate casts (numeric, SIMD-array, pointer/ref/dyn) and address/reference formation.
        if rv.kind == ir::RV_CAST {
            let v = self.operand(b, env, rv.a);
            if self.failed {
                return none();
            }
            if v.kind == IV_OBJ && rv.b == ir::CAST_NUMERIC {
                return self.vec_rvalue(b, &rv, v, none(), none());
            }
            if rv.b == ir::CAST_SIMD_ARRAY {
                let cv = self.obj_clone(v, 0);
                if cv.kind != IV_OBJ {
                    return self.bail();
                }
                let tt = self.vty(b, rv.target);
                self.vec_tag(cv.i as u32, b.module, tt);
                return IVal { kind: cv.kind, tm: b.module, ty: tt, i: cv.i, f: 0.0 };
            }
            if rv.b == ir::CAST_MASK_BITS {
                let mut rm: ModuleId = 0;
                let mut rt = TYPE_NONE;
                if v.kind != IV_INT || !self.rty(b.module, rv.target, &mut rm, &mut rt) {
                    return self.bail();
                }
                let ty = *self.p().module_ast_const(rm).type_at(rt);
                let n = pick(ty.kind == TypeKind::TYPE_MASK, self.arr_count(rm, &ty, 0, NODE_NONE, 0, null, null), 64);
                let mut bits = v.i as u64;
                if n <= 32 {
                    bits = bits & u64::MAX >> pick(n <= 8, 56u64, pick(n <= 16, 48u64, 32u64));
                }
                return iv_int(b.module, rv.target, bits as i64);
            }
            if rv.b == ir::CAST_UNCHECKED {
                let mut tb = BuiltinType::BT_I64;
                if v.kind != IV_FLOAT || !self.bt_of(b.module, rv.target, &mut tb) {
                    return self.bail();
                }
                let t = math::trunc(v.f);
                let half = (1u64 << (bt_bits(tb, self.pw()) - 1) as u64) as f64;
                let fits = if bt_unsigned(tb) {
                    t >= 0.0 && t < 2.0 * half
                } else {
                    t >= 0.0 - half && t < half
                };
                if !fits {
                    return self.trap_none(
                        IT_TRAP_UB_OVERFLOW,
                        "`to_int_unchecked` of NaN or of a value outside the integer type",
                    );
                }
                return self.cast(v, b.module, rv.target);
            }
            if rv.b != ir::CAST_NUMERIC {
                return self.bail();
            }
            if v.kind == IV_FN {
                self.it_trap_text(IT_TRAP_UNSUPPORTED, format("a function's address has no compile-time value"));
                return none();
            }
            return self.cast(v, b.module, rv.target);
        }
        if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR {
            let pl = b.place(rv.a);
            let it = b.local(pl.base).item;
            if pl.proj_len == 0 && b.local(pl.base).storage == ir::LS_STATIC_REF && self.p().module_ast_const(it.module).at_const(
                it.node,
            ).kind == NodeKind::NODE_CONST {
                let cell = self.item_cell(it);
                if cell == 0 {
                    return none();
                }
                return iv_ptr(b.module, rv.target, cell, 0);
            }
            let mut obj: u32 = 0;
            let mut slot: u32 = 0;
            if !self.resolve_place(b, env, rv.a, &mut obj, &mut slot) {
                return none();
            }
            return iv_ptr(b.module, rv.target, obj, slot);
        }
        // Phase 3: evaluate aggregates, repeats, closures, lengths, slice projections, and enum discriminants.
        if rv.kind == ir::RV_AGGREGATE {
            return self.aggregate(b, env, &rv);
        }
        if rv.kind == ir::RV_REPEAT {
            let mut ev = self.operand(b, env, rv.a);
            if self.failed {
                return none();
            }
            if ev.kind == IV_INT || ev.kind == IV_FLOAT {
                let mut em: ModuleId = b.module;
                let mut et = rv.target;
                if self.rty(b.module, rv.target, &mut em, &mut et) {
                    let ey = *self.p().module_ast_const(em).type_at(et);
                    let mut aem: ModuleId = 0;
                    let mut aet = TYPE_NONE;
                    if ey.kind == TypeKind::TYPE_ARRAY && self.rty(em, ey.as_data.arr.elem, &mut aem, &mut aet) {
                        let ay = *self.p().module_ast_const(aem).type_at(aet);
                        if ay.kind == TypeKind::TYPE_BUILTIN {
                            let ab = ay.builtin();
                            let is_fp = ab == BuiltinType::BT_F32 || ab == BuiltinType::BT_F64;
                            if ev.kind == IV_FLOAT && is_fp || ev.kind == IV_INT && !is_fp && ab != BuiltinType::BT_BOOL && ab != BuiltinType::BT_VOID {
                                ev.tm = aem;
                                ev.ty = aet;
                            }
                        }
                    }
                }
            }
            let cv = self.operand(b, env, rv.b);
            if self.failed {
                return none();
            }
            if cv.kind != IV_INT || cv.i < 0 {
                return self.bail();
            }
            let n = cv.i as u64;
            let id = self.obj_new(n);
            if id == 0 {
                return none();
            }
            if !self.obj_fill(id, 0, n, ev, 0) {
                return none();
            }
            return IVal { kind: IV_OBJ, tm: b.module, ty: self.vty(b, rv.target), i: id, f: 0.0 };
        }
        if rv.kind == ir::RV_CLOSURE {
            let id = self.obj_new(rv.b);
            if id == 0 {
                return none();
            }
            self.obj_mut(id).clos = 1;
            self.obj_mut(id).dm = rv.item.module;
            self.obj_mut(id).dn = rv.item.node;
            for i in 0..rv.b {
                let opid = b.oper_arg((rv.a + i) as usize);
                if opid == ir::IR_NONE {
                    return self.bail();
                }
                let v = self.operand(b, env, opid);
                if self.failed {
                    return none();
                }
                let cv = self.obj_clone(v, 0);
                if v.kind != IV_NONE && cv.kind == IV_NONE {
                    return none();
                }
                self.obj_mut(id).slots.set(i as usize, cv);
            }
            return IVal { kind: IV_OBJ, tm: b.module, ty: self.vty(b, rv.target), i: id, f: 0.0 };
        }
        if rv.kind == ir::RV_LEN {
            let mut v = self.read_place(b, env, rv.a);
            let mut peel = 0;
            while v.kind == IV_PTR && peel < 3 {
                let mut lv = none();
                if !self.loadp(v, &mut lv) {
                    return none();
                }
                v = lv;
                peel += 1;
            }
            if v.kind == IV_STR {
                v = self.str_materialize(v.tm, v);
                if self.failed || v.kind != IV_OBJ {
                    self.failed = true;
                    return none();
                }
            }
            if v.kind == IV_OBJ {
                let op = self.obj_ptr(v.i as u32);
                if op == null {
                    return self.bail();
                }
                if unsafe (*op).dn != NODE_NONE {
                    let dv = self.decl_view(unsafe (*op).dm, unsafe (*op).dn);
                    let pi = dv.fp;
                    let li = dv.fl;
                    if pi >= 0 && li >= 0 {
                        let lv2 = unsafe (*op).slots[li as usize];
                        if lv2.kind != IV_INT {
                            return self.bail();
                        }
                        return iv_int(b.module, rv.target, lv2.i);
                    }
                }
                let mut n = (unsafe (*op).slots.len()) as i64;
                if unsafe (*op).is_enum != 0 {
                    n -= 1;
                }
                return iv_int(b.module, rv.target, n);
            }
            return self.bail();
        }
        if rv.kind == ir::RV_SLICE {
            let mut cv2 = self.read_place(b, env, rv.a);
            if cv2.kind == IV_STR {
                cv2 = self.str_materialize(cv2.tm, cv2);
                if self.failed || cv2.kind != IV_OBJ {
                    self.failed = true;
                    return none();
                }
            }
            if cv2.kind != IV_OBJ {
                return self.bail();
            }
            let cid = cv2.i as u32;
            if !self.obj_valid(cid) {
                return self.bail();
            }
            let mut sobj = cid;
            let mut soff: u32 = 0;
            let mut total = self.obj_ref(cid).slots.len() as i64;
            let cp2_dm = self.obj_ref(cid).dm;
            let cp2_dn = self.obj_ref(cid).dn;
            if cp2_dn != NODE_NONE {
                let dv = self.decl_view(cp2_dm, cp2_dn);
                let pi2 = dv.fp;
                let li2 = dv.fl;
                if pi2 >= 0 && li2 >= 0 {
                    let pv2 = self.obj_ref(cid).slots[pi2 as usize];
                    let lv3 = self.obj_ref(cid).slots[li2 as usize];
                    if pv2.kind != IV_PTR || lv3.kind != IV_INT {
                        return self.bail();
                    }
                    sobj = pv_obj(pv2);
                    soff = pv_off(pv2);
                    total = lv3.i;
                }
            }
            let mut lo: i64 = 0;
            if rv.b != ir::IR_NONE {
                let lov = self.operand(b, env, rv.b);
                if lov.kind != IV_INT {
                    return self.bail();
                }
                lo = lov.i;
            }
            let mut hi = total;
            if rv.item.node != NODE_NONE {
                let hv2 = self.operand(b, env, rv.item.node);
                if hv2.kind != IV_INT {
                    return self.bail();
                }
                hi = hv2.i;
            }
            if (rv.c & 1) != 0 {
                hi += 1;
            }
            if lo < 0 || hi < lo || hi > total {
                return self.trap_none(IT_TRAP_UB_OOB, "out-of-bounds access");
            }
            let sv = self.slice_view(b.module, rv.target, sobj, soff + lo as u32, hi - lo);
            if sv.kind != IV_OBJ {
                return self.bail();
            }
            return sv;
        }
        if rv.kind == ir::RV_DISCRIMINANT {
            let mut v = self.read_place(b, env, rv.a);
            let mut peel = 0;
            while v.kind == IV_PTR && peel < 3 {
                let mut lv = none();
                if !self.loadp(v, &mut lv) {
                    return none();
                }
                v = lv;
                peel += 1;
            }
            if v.kind == IV_INT {
                return iv_int(b.module, rv.target, v.i);
            }
            if v.kind != IV_OBJ {
                return self.bail();
            }
            let op = self.obj_ptr(v.i as u32);
            if op == null || unsafe (*op).is_enum == 0 {
                return self.bail();
            }
            let tag = unsafe (*op).slots[0];
            return iv_int(b.module, rv.target, tag.i);
        }
        // Phase 4: evaluate compile-time intrinsics (safepoints, bounds/overflow checks, layout queries, reflection, custom attrs).
        if rv.kind == ir::RV_INTRINSIC {
            if rv.c == ir::IN_SAFEPOINT {
                return IVal { kind: IV_UNIT, tm: b.module, ty: rv.target, i: 0, f: 0.0 };
            }
            if rv.c == ir::IN_SAFEPOINT_C {
                return iv_int(b.module, rv.target, 0);
            }
            if rv.c == ir::IN_CHUNK {
                return self.operand(b, env, b.oper_arg((rv.a + 1) as usize));
            }
            if rv.c == ir::IN_LIKELY || rv.c == ir::IN_UNLIKELY || rv.c == ir::IN_DECLASSIFY {
                return self.operand(b, env, b.oper_arg(rv.a as usize));
            }
            if rv.c == ir::IN_GROUP_FITS {
                let iv = self.operand(b, env, b.oper_arg(rv.a as usize));
                let lv = self.operand(b, env, b.oper_arg((rv.a + 1) as usize));
                let wv = self.operand(b, env, b.oper_arg((rv.a + 2) as usize));
                if iv.kind != IV_INT || lv.kind != IV_INT || wv.kind != IV_INT {
                    return self.bail();
                }
                return iv_bool(
                    b.module,
                    rv.target,
                    iv.i as u64 <= lv.i as u64 && wv.i as u64 <= lv.i as u64 - iv.i as u64,
                );
            }
            if rv.c == ir::IN_RETURN_ADDRESS {
                return self.trap_none(IT_TRAP_UNSUPPORTED, "a return address has no compile-time value");
            }
            if rv.c == ir::IN_VOLATILE_LOAD || rv.c == ir::IN_NT_LOAD {
                let pv = self.operand(b, env, b.oper_arg(rv.a as usize));
                let mut v = none();
                if self.failed || !self.loadp(pv, &mut v) {
                    return self.bail();
                }
                return v;
            }
            if rv.c == ir::IN_VOLATILE_STORE || rv.c == ir::IN_NT_STORE {
                let pv = self.operand(b, env, b.oper_arg(rv.a as usize));
                let v = self.operand(b, env, b.oper_arg((rv.a + 1) as usize));
                if self.failed || !self.store_through(pv, v) {
                    return self.bail();
                }
                return iv_unit();
            }
            if rv.c == ir::IN_PREFETCH_READ || rv.c == ir::IN_PREFETCH_WRITE || rv.c == ir::IN_SFENCE {
                return iv_unit();
            }
            if rv.c == ir::IN_SIMD_LOAD_NT || rv.c == ir::IN_SIMD_STORE_NT {
                let p = self.operand(b, env, b.oper_arg(rv.a as usize));
                let load = rv.c == ir::IN_SIMD_LOAD_NT;
                let v0 = if load {
                    none()
                } else {
                    self.operand(b, env, b.oper_arg((rv.a + 1) as usize))
                };
                if self.failed {
                    return none();
                }
                let vty = if load {
                    rv.target
                } else {
                    b.operand(b.oper_arg((rv.a + 1) as usize)).ty
                };
                let mut n: u64 = 0;
                let mut em: ModuleId = 0;
                let mut et = TYPE_NONE;
                let mut bt = BuiltinType::BT_VOID;
                if !self.vshape(b.module, vty, &mut n, &mut em, &mut et, &mut bt) {
                    return self.bail();
                }
                let tt = self.vty(b, rv.target);
                return self.simd_ptr_mem(b, p, 0, load, v0, n, em, et, b.module, tt, rv.target, iv_unit());
            }
            if rv.c == ir::IN_SIMD_LOAD_INTERLEAVED || rv.c == ir::IN_SIMD_STORE_INTERLEAVED {
                let p = self.operand(b, env, b.oper_arg(rv.a as usize));
                let load = rv.c == ir::IN_SIMD_LOAD_INTERLEAVED;
                let v0 = if load {
                    none()
                } else {
                    self.operand(b, env, b.oper_arg((rv.a + 1) as usize))
                };
                if self.failed {
                    return none();
                }
                let aty = if load {
                    rv.target
                } else {
                    b.operand(b.oper_arg((rv.a + 1) as usize)).ty
                };
                let mut am: ModuleId = 0;
                let mut art = TYPE_NONE;
                if aty == TYPE_NONE || !self.rty(b.module, aty, &mut am, &mut art) {
                    return self.bail();
                }
                let ay = *self.p().module_ast_const(am).type_at(art);
                if ay.kind != TypeKind::TYPE_ARRAY {
                    return self.bail();
                }
                let k = self.arr_count(am, &ay, 0, NODE_NONE, 0, null, null) as u64;
                let vty = ay.as_data.arr.elem;
                let mut n: u64 = 0;
                let mut em: ModuleId = 0;
                let mut et = TYPE_NONE;
                let mut bt = BuiltinType::BT_VOID;
                if k < 2 || k > 4 || !self.vshape(am, vty, &mut n, &mut em, &mut et, &mut bt) {
                    return self.bail();
                }
                if load {
                    let arr_id = self.obj_new(k);
                    if arr_id == 0 {
                        return none();
                    }
                    let mut vids: [u32; 4] = [0; 4];
                    for ch in 0..k {
                        let vid = self.obj_new(n);
                        if vid == 0 {
                            return none();
                        }
                        self.vec_tag(vid, am, vty);
                        vids[ch as usize] = vid;
                    }
                    for i in 0..n {
                        for ch in 0..k {
                            let mut obj: u32 = 0;
                            let mut slot: u32 = 0;
                            let mut cur = none();
                            if !self.ptr_elem(b, p, (i * k + ch) as i64, et, &mut obj, &mut slot, &mut cur) {
                                return none();
                            }
                            let mut l = cur;
                            l.tm = em;
                            l.ty = et;
                            self.obj_mut(vids[ch as usize]).slots.set(i as usize, l);
                        }
                    }
                    for ch in 0..k {
                        self.obj_mut(arr_id).slots.set(
                            ch as usize,
                            IVal { kind: IV_OBJ, tm: am, ty: vty, i: vids[ch as usize], f: 0.0 },
                        );
                    }
                    return IVal { kind: IV_OBJ, tm: b.module, ty: self.vty(b, rv.target), i: arr_id, f: 0.0 };
                } else {
                    if v0.kind != IV_OBJ || v0.i == 0 || self.obj_mut(v0.i as u32).slots.len() < k as usize {
                        return self.bail();
                    }
                    let mut chv: [IVal; 4] = [none(); 4];
                    for ch in 0..k {
                        chv[ch as usize] = self.obj_mut(v0.i as u32).slots[ch as usize];
                    }
                    for i in 0..n {
                        for ch in 0..k {
                            let mut obj: u32 = 0;
                            let mut slot: u32 = 0;
                            let mut cur = none();
                            if !self.ptr_elem(b, p, (i * k + ch) as i64, et, &mut obj, &mut slot, &mut cur) {
                                return none();
                            }
                            let vl = self.vlane(chv[ch as usize], i, em, et);
                            self.obj_mut(obj).slots.set(slot as usize, vl);
                        }
                    }
                    return iv_unit();
                }
            }
            if rv.c == ir::IN_BOUNDS || rv.c == ir::IN_BOUNDS_PROVEN {
                let iv = self.operand(b, env, b.oper_arg(rv.a as usize));
                let lv = self.operand(b, env, b.oper_arg((rv.a + 1) as usize));
                if iv.kind != IV_INT || lv.kind != IV_INT {
                    return self.bail();
                }
                if iv.i as u64 >= lv.i as u64 && rv.item.node == ir::CHECK_LANES {
                    self.it_trap_text(
                        IT_TRAP_UB_OOB,
                        format("index out of bounds: the index is {} but the length is {}", iv.i as u64, lv.i as u64),
                    );
                    return none();
                }
                if iv.i as u64 >= lv.i as u64 {
                    return self.trap_none(IT_TRAP_UB_OOB, "index out of bounds");
                }
                return iv_int(b.module, rv.target, iv.i);
            }
            if rv.c == ir::IN_BOUNDS_GROUP || rv.c == ir::IN_BOUNDS_GROUP_PROVEN {
                let iv = self.operand(b, env, b.oper_arg(rv.a as usize));
                let lv = self.operand(b, env, b.oper_arg((rv.a + 1) as usize));
                let wv = self.operand(b, env, b.oper_arg((rv.a + 2) as usize));
                if iv.kind != IV_INT || lv.kind != IV_INT || wv.kind != IV_INT {
                    return self.bail();
                }
                if iv.i as u64 > lv.i as u64 || wv.i as u64 > lv.i as u64 - iv.i as u64 {
                    if rv.item.node == ir::CHECK_VEC {
                        self.it_trap_text(
                            IT_TRAP_UB_OOB,
                            format(
                                "index out of bounds: {} lanes from {} but the length is {}",
                                wv.i as u64,
                                iv.i as u64,
                                lv.i as u64,
                            ),
                        );
                        return none();
                    }
                    return self.trap_none(IT_TRAP_UB_OOB, "index out of bounds");
                }
                return iv_int(b.module, rv.target, iv.i);
            }
            if rv.c == ir::IN_RANGE_BOUNDS || rv.c == ir::IN_RANGE_BOUNDS_PROVEN {
                let sv = self.operand(b, env, b.oper_arg(rv.a as usize));
                let ev = self.operand(b, env, b.oper_arg((rv.a + 1) as usize));
                let nv = self.operand(b, env, b.oper_arg((rv.a + 2) as usize));
                if sv.kind != IV_INT || ev.kind != IV_INT || nv.kind != IV_INT {
                    return self.bail();
                }
                if sv.i as u64 > ev.i as u64 || ev.i as u64 > nv.i as u64 {
                    return self.trap_none(IT_TRAP_UB_OOB, "range out of bounds");
                }
                return iv_int(b.module, rv.target, ev.i);
            }
            if rv.c == ir::IN_SIZEOF || rv.c == ir::IN_ALIGNOF || rv.c == ir::IN_DANGLING {
                let mut lm: ModuleId = 0;
                let mut lt = TYPE_NONE;
                if !self.rty(b.module, rv.b, &mut lm, &mut lt) {
                    return self.bail();
                }
                let l = self.lsvc.layout(lm, lt);
                if !l.ok {
                    return self.bail();
                }
                let v = pick(rv.c != ir::IN_SIZEOF, l.align, l.size);
                if rv.c == ir::IN_DANGLING {
                    return iv_ptr(b.module, rv.target, 0, v as u32);
                }
                return iv_int(b.module, rv.target, v as i64);
            }
            if rv.c == ir::IN_ZEROED {
                let mut zm: ModuleId = 0;
                let mut zt = TYPE_NONE;
                if !self.rty(b.module, rv.target, &mut zm, &mut zt) {
                    return self.bail();
                }
                let z = self.zero_of(zm, zt, 0);
                if z.kind == IV_NONE {
                    return self.bail();
                }
                let mut out = z;
                out.tm = b.module;
                out.ty = rv.target;
                return out;
            }
            if rv.c == ir::IN_TYPE_NAME {
                let mut tm2: ModuleId = 0;
                let mut tt2 = TYPE_NONE;
                if !self.rty(b.module, rv.b, &mut tm2, &mut tt2) {
                    return self.bail();
                }
                let mut nm = String::new();
                rnd::render_qualified_name(self.p(), self.p().module_ast_const(tm2), tt2, &mut nm);
                let mut bytes = Vector::<u8>::with_capacity(nm.len() + 1);
                for k in 0..nm.len() {
                    bytes.push(nm.as_str().byte_at(k));
                }
                let l0 = self.lvl;
                self.lvl = 0;
                let v = self.str_object(b.module, rv.target, &mut bytes);
                self.lvl = l0;
                return v;
            }
            if rv.c == ir::IN_TYPE_ID {
                let mut tm2: ModuleId = 0;
                let mut tt2 = TYPE_NONE;
                if !self.rty(b.module, rv.b, &mut tm2, &mut tt2) {
                    return self.bail();
                }
                let h = rnd::canon_type_id(self.p(), tm2, tt2);
                return iv_int(0, Ast::builtin(BuiltinType::BT_U64), h as i64);
            }
            if rv.c == ir::IN_SIMD_NATIVE_LANES {
                let mut tm2: ModuleId = 0;
                let mut tt2 = TYPE_NONE;
                let mut bt = BuiltinType::BT_VOID;
                if !self.rty(b.module, rv.b, &mut tm2, &mut tt2) || !self.bt_of(tm2, tt2, &mut bt) {
                    return self.bail();
                }
                let mut fs = self.p().features;
                if b.owner.node != NODE_NONE && self.p().module_ast_const(b.owner.module).at_const(b.owner.node).kind == NodeKind::NODE_FUNCTION {
                    fs = cf::join(fs, self.p().fn_set(b.owner.module, b.owner.node));
                }
                if self.cur_fn.node != NODE_NONE && self.p().module_ast_const(self.cur_fn.module).at_const(
                    self.cur_fn.node,
                ).kind == NodeKind::NODE_FUNCTION {
                    fs = cf::join(fs, self.p().fn_set(self.cur_fn.module, self.cur_fn.node));
                }
                fs = cf::close(fs);
                let pb = lay::target_for(self.p().arch).ptr as u32;
                let n = cf::native_lanes(fs, self.p().simd_width, cf::simd_elem_bytes(bt, pb));
                return iv_int(0, Ast::builtin(BuiltinType::BT_USIZE), n);
            }
            if rv.c == ir::IN_CUSTOM_ATTR || rv.c == ir::IN_CUSTOM_ATTRS || rv.c == ir::IN_ANNOTATED || rv.c == ir::IN_ANNOTATED_FNS {
                if rv.c == ir::IN_ANNOTATED || rv.c == ir::IN_ANNOTATED_FNS {
                    if self.cur_item != loader::ITEM_NONE {
                        return self.bail();
                    }
                    let nm2 = self.p().modules.len();
                    for mi2 in 0..nm2 {
                        if !self.p().modules[mi2].has_ast {
                            continue;
                        }
                        let da2 = self.p().module_ast_const(mi2 as ModuleId);
                        for ci2 in 0..da2.custom_attrs.len() {
                            let ca2 = *da2.custom_attrs.at(ci2);
                            if da2.container_of(ca2.owner) == NODE_NONE && da2.type_of(ca2.expr) == TYPE_NONE {
                                return self.bail();
                            }
                        }
                    }
                }
                let mut am2: ModuleId = 0;
                let mut at2 = TYPE_NONE;
                if !self.rty(b.module, rv.b, &mut am2, &mut at2) {
                    return self.bail();
                }
                if rv.target == TYPE_NONE {
                    return self.bail();
                }
                let mode: u8 = if rv.c == ir::IN_CUSTOM_ATTR {
                    0
                } else if rv.c == ir::IN_CUSTOM_ATTRS {
                    1
                } else if rv.c == ir::IN_ANNOTATED {
                    2
                } else {
                    3
                };
                let l0 = self.lvl;
                self.lvl = 0;
                let v = self.custom_attr_val(b.module, rv.target, rv.item, am2, at2, mode);
                self.lvl = l0;
                if v.kind != IV_OBJ {
                    return self.bail();
                }
                return v;
            }
            if rv.c == ir::IN_TYPE_INFO {
                let mut tm2: ModuleId = 0;
                let mut tt2 = TYPE_NONE;
                if !self.rty(b.module, rv.b, &mut tm2, &mut tt2) {
                    return self.bail();
                }
                if rv.target == TYPE_NONE {
                    return self.bail();
                }
                let yt = *self.p().module_ast_const(b.module).type_at(rv.target);
                if yt.kind != TypeKind::TYPE_STRUCT {
                    return self.bail();
                }
                let l0 = self.lvl;
                self.lvl = 0;
                let v = self.type_info_decl(b.module, yt.module, yt.as_data.decl, rv.target, tm2, tt2);
                self.lvl = l0;
                if v.kind != IV_OBJ {
                    return self.bail();
                }
                return v;
            }
            return self.bail();
        }
        return self.bail();
    }

    // Construct a fresh CTFE aggregate (`AGG_STRUCT`, `AGG_TUPLE`, `AGG_VARIANT`, or `AGG_ARRAY`) `IObj`
    // (or scalar tag for payload-less enums), cloning operand sub-objects for value semantics and zero-filling omitted slots.
    // Bails if the aggregate's declaration has a user-defined `free` hook that CTFE cannot elide.
    pub(module) fn aggregate(self: &mut Self, b: &ir::CoreBody, env: u32, rv: &ir::Rvalue) IVal {
        // Phase 1: resolve payload-less enum fast path and extract aggregate declaration `(dm, dn)` + generic type args.
        let mut is_enum = false;
        let mut tagv: i64 = -1;
        if rv.c == ir::AGG_VARIANT {
            if !self.variant_value(rv.item, &mut tagv) {
                return self.bail();
            }
            let mut vpos0: i32 = 0;
            let en0 = self.variant_enum(rv.item.module, rv.item.node, &mut vpos0);
            if !self.p().module_ast_const(rv.item.module).enum_has_payload(en0) {
                return iv_int(b.module, rv.target, tagv);
            }
            is_enum = true;
        }
        let mut dm: ModuleId = 0;
        let mut dn = NODE_NONE;
        let mut nargs: u8 = 0;
        let mut am: [ModuleId; OBJ_ARGS] = [[0] = 0];
        let mut at: [TypeId; OBJ_ARGS] = [[0] = TYPE_NONE];
        if rv.c == ir::AGG_STRUCT || rv.c == ir::AGG_TUPLE || rv.c == ir::AGG_VARIANT {
            let mut am0: ModuleId = b.module;
            let mut at0 = rv.target;
            if rv.target != TYPE_NONE && !self.rty(b.module, rv.target, &mut am0, &mut at0) {
                am0 = b.module;
                at0 = rv.target;
            }
            let a = self.p().module_ast_const(am0);
            if at0 != TYPE_NONE {
                let y = *a.type_at(at0);
                if y.kind == TypeKind::TYPE_STRUCT {
                    dm = y.module;
                    dn = y.as_data.decl;
                } else if y.kind == TypeKind::TYPE_INSTANCE {
                    let it2 = *a.instance(y.as_data.inst);
                    dm = it2.module;
                    dn = it2.decl;
                    nargs = it2.n;
                    for gi in 0..nargs {
                        let mut gm2: ModuleId = 0;
                        let mut gt2 = TYPE_NONE;
                        if self.rty_arg(am0, it2.args[gi as usize], &mut gm2, &mut gt2) {
                            am[gi as usize] = gm2;
                            at[gi as usize] = gt2;
                        } else {
                            am[gi as usize] = am0;
                            at[gi as usize] = it2.args[gi as usize];
                        }
                    }
                }
            }
            if rv.c == ir::AGG_VARIANT {
                let mut vpos: i32 = 0;
                let en = self.variant_enum(rv.item.module, rv.item.node, &mut vpos);
                if dm != rv.item.module || dn != en {
                    nargs = 0;
                }
                dm = rv.item.module;
                dn = en;
            } else if dn == NODE_NONE && rv.item.node != NODE_NONE {
                dm = rv.item.module;
                dn = rv.item.node;
            }
        }
        if dn != NODE_NONE && (rv.c != ir::AGG_VARIANT || rv.b != 0) && self.user_free(dm, dn) {
            return self.bail();
        }
        // Phase 2: allocate `IObj` slots (reserving slot 0 for enum tag), then clone operands or zero-fill omitted fields.
        let mut nslots = rv.b;
        if is_enum {
            nslots += 1;
        }
        let id = self.obj_decl(nslots, dm, dn);
        if id == 0 {
            return none();
        }
        self.obj_mut(id).nargs = nargs;
        for gi in 0..nargs {
            self.obj_mut(id).am[gi as usize] = am[gi as usize];
            self.obj_mut(id).at[gi as usize] = at[gi as usize];
        }
        let is_union2 = dn != NODE_NONE && self.is_union_decl(dm, dn);
        let mut si: usize = 0;
        if is_enum {
            self.obj_mut(id).is_enum = 1;
            self.obj_mut(id).slots.set(0, iv_int(0, TYPE_NONE, tagv));
            si = 1;
        }
        let base2 = si;
        let mut aem: ModuleId = 0;
        let mut aet = TYPE_NONE;
        if rv.c == ir::AGG_ARRAY {
            let mut em: ModuleId = b.module;
            let mut et = rv.target;
            if self.rty(b.module, rv.target, &mut em, &mut et) {
                let ey = *self.p().module_ast_const(em).type_at(et);
                if ey.kind == TypeKind::TYPE_ARRAY {
                    let _ = self.rty(em, ey.as_data.arr.elem, &mut aem, &mut aet);
                }
            }
        }
        for i in 0..rv.b {
            let opid = b.oper_arg((rv.a + i) as usize);
            if opid == ir::IR_NONE {
                let mut z = none();
                if !is_union2 && dn != NODE_NONE && !is_enum {
                    z = self.zero_field(dm, dn, nargs, &am[0], &at[0], i);
                } else if rv.c == ir::AGG_ARRAY && aet != TYPE_NONE {
                    z = self.zero_of(aem, aet, 0);
                }
                self.failed = false;
                if z.kind != IV_NONE {
                    self.obj_mut(id).slots.set(si, z);
                }
                si += 1;
                continue;
            }
            let v = self.operand(b, env, opid);
            if self.failed {
                return none();
            }
            let mut cv = self.obj_clone(v, 0);
            if v.kind != IV_NONE && cv.kind == IV_NONE {
                return none();
            }
            if aet != TYPE_NONE && (cv.kind == IV_INT || cv.kind == IV_FLOAT) {
                let ay = *self.p().module_ast_const(aem).type_at(aet);
                if ay.kind == TypeKind::TYPE_BUILTIN {
                    let ab = ay.builtin();
                    let is_fp = ab == BuiltinType::BT_F32 || ab == BuiltinType::BT_F64;
                    if cv.kind == IV_FLOAT && is_fp || cv.kind == IV_INT && !is_fp && ab != BuiltinType::BT_BOOL && ab != BuiltinType::BT_VOID {
                        cv.tm = aem;
                        cv.ty = aet;
                    }
                }
            }
            if cv.kind == IV_OBJ && !is_union2 && dn != NODE_NONE && !is_enum {
                let mut fm3: ModuleId = 0;
                let mut ft3 = TYPE_NONE;
                if self.agg_field_type(dm, dn, nargs, &am[0], &at[0], i, &mut fm3, &mut ft3) {
                    cv = self.maybe_slice_wrap(fm3, ft3, cv);
                }
                self.failed = false;
            }
            self.obj_mut(id).slots.set(si, cv);
            if is_union2 {
                self.obj_mut(id).uactive = (si - base2) as i32;
            }
            si += 1;
        }
        return IVal { kind: IV_OBJ, tm: b.module, ty: self.vty(b, rv.target), i: id, f: 0.0 };
    }

    pub(module) fn vty(self: &Self, b: &ir::CoreBody, t: TypeId) TypeId {
        let mut g = t;
        if t != TYPE_NONE && !self.p().module_ast_const(b.module).type_concrete(t) && !self.ground_i(
            b.module,
            t,
            b.module,
            &mut g,
            0,
        ) {
            return t;
        }
        return g;
    }

    fn mark_uninit(self: &mut Self, mut v: IVal, depth: u32) IVal {
        if depth > 16 || v.kind == IV_NONE || v.kind == IV_UNIT {
            return v;
        }
        if v.kind != IV_OBJ {
            v.uninit = 1;
            return v;
        }
        let id = v.i as u32;
        let op = self.obj_ptr(id);
        if op == null {
            return v;
        }
        let n = unsafe (*op).slots.len();
        for k in 0..n {
            let sv = *self.obj_ref(id).slots.at(k);
            let mv = self.mark_uninit(sv, depth + 1);
            self.obj_mut(id).slots.set(k, mv);
        }
        return v;
    }

    fn zero_field(
        self: &mut Self,
        dm: ModuleId,
        dn: NodeId,
        nargs: u8,
        am: *const ModuleId,
        at: *const TypeId,
        ord: u32,
    ) IVal {
        let mut fm: ModuleId = 0;
        let mut ft = TYPE_NONE;
        if !self.agg_field_type(dm, dn, nargs, am, at, ord, &mut fm, &mut ft) {
            return none();
        }
        let da = self.p().module_ast_const(fm);
        if da.type_valid(ft) {
            let y = *da.type_at(ft);
            if y.arr_sym() || y.kind == TypeKind::TYPE_ARRAY && da.type_at(y.as_data.arr.elem).kind == TypeKind::TYPE_GENERIC {
                let a0 = self.p().module_ast_const(dm);
                let nlen = self.arr_count(fm, &y, dm, dn, nargs, am, at);
                if nlen <= 0 {
                    return none();
                }
                let lv = iv_int(0, Ast::builtin(BuiltinType::BT_USIZE), nlen);
                let mut em2: ModuleId = fm;
                let mut et2 = y.as_data.arr.elem;
                let ey = *da.type_at(et2);
                if ey.kind == TypeKind::TYPE_GENERIC {
                    let gi2 = gen_index(a0, dn, nargs, ey.as_data.decl);
                    if gi2 >= 0 {
                        em2 = unsafe am[gi2 as usize];
                        et2 = unsafe at[gi2 as usize];
                    }
                } else {
                    let _ = self.rty(fm, et2, &mut em2, &mut et2);
                }
                let id = self.obj_new(lv.i as u64);
                if id == 0 {
                    return none();
                }
                let ez = self.zero_of(em2, et2, 0);
                if ez.kind == IV_NONE {
                    return none();
                }
                let _ = self.obj_fill(id, 0, lv.i as u64, ez, 0);
                return IVal { kind: IV_OBJ, tm: fm, ty: ft, i: id, f: 0.0 };
            }
        }
        return self.zero_of(fm, ft, 0);
    }

    fn agg_field_type(
        self: &Self,
        dm: ModuleId,
        dn: NodeId,
        nargs: u8,
        am: *const ModuleId,
        at: *const TypeId,
        ord: u32,
        fm: &mut ModuleId,
        ft: &mut TypeId,
    ) bool {
        let da = self.p().module_ast_const(dm);
        if da.at_const(dn).kind != NodeKind::NODE_STRUCT {
            return false;
        }
        let ftn = field_type_node(da, dn, ord);
        if ftn == NODE_NONE {
            return false;
        }
        let t0 = self.tof(dm, da, ftn);
        if t0 == TYPE_NONE {
            return false;
        }
        let y = *da.type_at(t0);
        if y.kind == TypeKind::TYPE_GENERIC && nargs != 0 {
            let gi = gen_index(da, dn, nargs, y.as_data.decl);
            if gi < 0 {
                return false;
            }
            *fm = unsafe am[gi as usize];
            *ft = unsafe at[gi as usize];
            return true;
        }
        *fm = dm;
        *ft = t0;
        return true;
    }

    fn vshape(
        self: &Self,
        m: ModuleId,
        t: TypeId,
        n: &mut u64,
        em: &mut ModuleId,
        et: &mut TypeId,
        bt: &mut BuiltinType,
    ) bool {
        let mut rm: ModuleId = 0;
        let mut rt = TYPE_NONE;
        if t == TYPE_NONE || !self.rty(m, t, &mut rm, &mut rt) {
            return false;
        }
        let y = *self.p().module_ast_const(rm).type_at(rt);
        if !y.is_vec() {
            return false;
        }
        *n = self.arr_count(rm, &y, 0, NODE_NONE, 0, null, null) as u64;
        if y.kind == TypeKind::TYPE_SIMD && !(self.rty(rm, y.as_data.arr.elem, em, et) && self.bt_of(*em, *et, bt)) {
            return false;
        }
        return *n != 0;
    }

    const fn vop_ty(b: &ir::CoreBody, rv: &ir::Rvalue, k: u32) TypeId {
        let op = if rv.kind == ir::RV_SIMD {
            b.oper_arg((rv.a + k) as usize)
        } else {
            pick(k == 0, rv.a, rv.b)
        };
        return b.operand(op).ty;
    }

    const fn vlane(self: &Self, v: IVal, i: u64, em: ModuleId, et: TypeId) IVal {
        let oid = v.i as u32;
        if v.kind != IV_OBJ || !self.obj_valid(oid) || i >= self.obj_ref(oid).slots.len() as u64 {
            return none();
        }
        let mut x = self.obj_ref(oid).slots[i as usize];
        x.tm = em;
        x.ty = et;
        return x;
    }

    fn lane_trap(self: &mut Self, kind: u8, i: u64, msg: str) IVal {
        self.it_trap_text(kind, format("lane {}: {}", i, msg));
        return none();
    }

    const fn lane_fits(self: &Self, v: i64, vb: BuiltinType, rb: BuiltinType) bool {
        let pw = self.pw();
        let u64r = bt_unsigned(rb) && bt_bits(rb, pw) == 64;
        if bt_unsigned(vb) && v < 0 {
            return u64r;
        }
        return pick(u64r, v >= 0 || bt_unsigned(vb), fits(rb, v, pw));
    }

    fn lane_int(self: &mut Self, unary: bool, op: u8, a: i64, c: i64, bt: BuiltinType, i: u64) i64 {
        let pw = self.pw();
        let w = bt_bits(bt, pw) as i64;
        let sg = bt_signed(bt);
        let t = op as TokenType;
        let rk = pick(unary, ir::RV_UNARY, ir::RV_BINARY);
        if unary {
            if t == TokenType::Tilde {
                return wrap_to(bt, ~a, pw);
            }
            if sg && a == wrap_to(bt, (1u64 << (w - 1) as u64) as i64, pw) {
                let _ = self.lane_trap(IT_TRAP_UB_OVERFLOW, i, ir::lane_trap_msg(rk, op, false));
            }
            return wrap_to(bt, a.wrapping_neg(), pw);
        }
        if t == TokenType::Plus || t == TokenType::Minus || t == TokenType::Star {
            let mut o = false;
            let mut v: i64 = 0;
            if sg {
                let r = if t == TokenType::Plus {
                    add_ovf(a, c)
                } else if t == TokenType::Minus {
                    sub_ovf(a, c)
                } else {
                    mul_ovf(a, c)
                };
                o = r.ovf;
                v = r.v;
            } else {
                v = Interp::lane_uop(t, a, c, &mut o);
            }
            if o || !fits(bt, v, pw) {
                let _ = self.lane_trap(IT_TRAP_UB_OVERFLOW, i, ir::lane_trap_msg(rk, op, false));
            }
            return wrap_to(bt, v, pw);
        }
        if t == TokenType::Slash || t == TokenType::Percent {
            if c == 0 {
                let _ = self.lane_trap(IT_TRAP_UB_DIV_ZERO, i, ir::lane_trap_msg(rk, op, false));
                return 0;
            }
            if sg && c == -1 && a == wrap_to(bt, (1u64 << (w - 1) as u64) as i64, pw) {
                let _ = self.lane_trap(IT_TRAP_UB_OVERFLOW, i, ir::lane_trap_msg(rk, op, true));
                return 0;
            }
            if sg {
                return wrap_to(bt, pick(t == TokenType::Slash, a / c, a % c), pw);
            }
            return wrap_to(bt, pick(t == TokenType::Slash, a as u64 / c as u64, a as u64 % c as u64) as i64, pw);
        }
        if t == TokenType::LeftShift || t == TokenType::RightShift {
            if sg && c < 0 || c as u64 >= w as u64 {
                let _ = self.lane_trap(IT_TRAP_UB_SHIFT, i, ir::lane_trap_msg(rk, op, false));
                return 0;
            }
            if t == TokenType::LeftShift {
                return wrap_to(bt, (a as u64 << c as u64) as i64, pw);
            }
            return pick(sg, a >> c, (a as u64 >> c as u64) as i64);
        }
        return wrap_to(
            bt,
            if t == TokenType::Ampersand {
                a & c
            } else if t == TokenType::Pipe {
                a | c
            } else {
                a ^ c
            },
            pw,
        );
    }

    const fn lane_uop(op: TokenType, a: i64, c: i64, o: &mut bool) i64 {
        let ua = a as u64;
        let uc = c as u64;
        if op == TokenType::Plus {
            let (r, f) = ua.overflowing_add(uc);
            *o = f;
            return r as i64;
        }
        if op == TokenType::Minus {
            let (r, f) = ua.overflowing_sub(uc);
            *o = f;
            return r as i64;
        }
        let (r, f) = ua.overflowing_mul(uc);
        *o = f;
        return r as i64;
    }

    const fn fround(x: f64, bt: BuiltinType) f64 {
        return pick(bt == BuiltinType::BT_F32, x as f32, x);
    }

    const fn fsign(x: f64) bool {
        return f64_bits(x) >> 63 != 0;
    }

    const fn fminmax(a: f64, c: f64, min: bool, nan: bool) bool {
        if a != a || c != c {
            return pick(nan, a != a, c != c);
        }
        if a != c {
            return a < c == min;
        }
        return Interp::fsign(a) == min;
    }

    const fn lane_bits(x: IVal, bt: BuiltinType, pw: i32) u64 {
        if bt == BuiltinType::BT_F32 {
            if x.f != x.f && x.i >> 32 == 1 {
                return x.i as u64 & 0xFFFFFFFF;
            }
            return f32_bits(x.f as f32);
        }
        if bt == BuiltinType::BT_F64 {
            return f64_bits(x.f);
        }
        let w = bt_bits(bt, pw);
        if w == 64 {
            return x.i as u64;
        }
        return x.i as u64 & (1u64 << w as u64) - 1;
    }

    const fn bits_lane(u: u64, bt: BuiltinType, m: ModuleId, t: TypeId, pw: i32) IVal {
        if bt == BuiltinType::BT_F32 {
            let mut v = iv_float(m, t, f32_from_bits(u as u32));
            if v.f != v.f {
                v.i = 1i64 << 32 | (u & 0xFFFFFFFF) as i64;
            }
            return v;
        }
        if bt == BuiltinType::BT_F64 {
            return iv_float(m, t, f64_from_bits(u));
        }
        return iv_int(m, t, wrap_to(bt, u as i64, pw));
    }

    const fn fsign_lane(op: u8, a: IVal, s: IVal, bt: BuiltinType, m: ModuleId, t: TypeId, pw: i32) IVal {
        let sb = pick(bt == BuiltinType::BT_F32, 1u64 << 31, 1u64 << 63);
        let x = Interp::lane_bits(a, bt, pw);
        let r = if op == 0 {
            x & ~sb
        } else if op == 1 {
            x ^ sb
        } else {
            x & ~sb | Interp::lane_bits(s, bt, pw) & sb
        };
        return Interp::bits_lane(r, bt, m, t, pw);
    }

    fn lane_changed(self: &Self, a: IVal, bt: BuiltinType, d: IVal, rb: BuiltinType) bool {
        let ff = bt == BuiltinType::BT_F32 || bt == BuiltinType::BT_F64;
        let tf = rb == BuiltinType::BT_F32 || rb == BuiltinType::BT_F64;
        if ff && tf {
            return a.f != a.f || d.f != a.f;
        }
        let ib = pick(ff, rb, bt);
        let iw = bt_bits(ib, self.pw()) - pick(bt_signed(ib), 1i32, 0i32);
        let hi = math::ldexp(1.0, iw);
        let lo = pick(bt_signed(ib), 0.0 - hi, 0.0);
        if ff {
            return !(a.f >= lo && a.f < hi && math::trunc(a.f) == a.f);
        }
        if tf {
            return !(d.f >= lo && d.f < hi && pick(bt_unsigned(bt), (d.f as u64) as i64, d.f as i64) == a.i);
        }
        return !self.lane_fits(a.i, bt, rb);
    }

    fn simd_ptr_mem(
        self: &mut Self,
        b: &ir::CoreBody,
        p: IVal,
        at: i64,
        load: bool,
        v0: IVal,
        n: u64,
        em: ModuleId,
        et: TypeId,
        tm: ModuleId,
        tt: TypeId,
        target: TypeId,
        store_ret: IVal,
    ) IVal {
        let mut id: u32 = 0;
        if load {
            id = self.obj_new(n);
            if id == 0 {
                return none();
            }
        }
        for i in 0..n {
            let mut obj: u32 = 0;
            let mut slot: u32 = 0;
            let mut cur = none();
            if !self.ptr_elem(b, p, at + i as i64, et, &mut obj, &mut slot, &mut cur) {
                return none();
            }
            if !load {
                let vl = self.vlane(v0, i, em, et);
                self.obj_mut(obj).slots.set(slot as usize, vl);
            } else {
                let mut l = cur;
                l.tm = em;
                l.ty = et;
                self.obj_mut(id).slots.set(i as usize, l);
            }
        }
        if !load {
            return store_ret;
        }
        self.vec_tag(id, tm, target);
        return IVal { kind: IV_OBJ, tm: tm, ty: tt, i: id, f: 0.0 };
    }

    // Evaluate a SIMD vector rvalue (`RV_SIMD` or lane-wise `RV_UNARY`/`RV_BINARY`/`RV_CAST`) over `x0..x2`.
    // Handles memory loads/stores, byte-exact `SIMD_BITCAST`, lane-wise arithmetic/comparisons/blends/IEEE min-max,
    // and mask bit-packing while respecting platform-agnostic NaN restrictions (`self.pa_on`).
    fn vec_rvalue(self: &mut Self, b: &ir::CoreBody, rv: &ir::Rvalue, x0: IVal, x1: IVal, x2: IVal) IVal {
        // Phase 1: decode result/source vector shapes and fast-path slice/raw-pointer SIMD loads and stores.
        let pw = self.pw();
        let c = pick(rv.kind == ir::RV_SIMD, rv.c, 255u8);
        let tm = b.module;
        let tt = self.vty(b, rv.target);
        let mut rn: u64 = 0;
        let mut rem: ModuleId = 0;
        let mut ret = TYPE_NONE;
        let mut rbt = BuiltinType::BT_VOID;
        let rvec = self.vshape(tm, rv.target, &mut rn, &mut rem, &mut ret, &mut rbt);
        let mut n: u64 = 0;
        let mut em: ModuleId = 0;
        let mut et = TYPE_NONE;
        let mut bt = BuiltinType::BT_VOID;
        let vk = pick(c == ir::SIMD_CHOOSE || c == ir::SIMD_STORE_RAW, 1u32, pick(c == ir::SIMD_STORE, 2u32, 0u32));
        let v0 = pick(vk == 1, x1, pick(vk == 2, x2, x0));
        let ok0 = c == ir::SIMD_IOTA || c == ir::SIMD_LOAD || c == ir::SIMD_LOAD_RAW || self.vshape(
            tm,
            Interp::vop_ty(b, rv, vk),
            &mut n,
            &mut em,
            &mut et,
            &mut bt,
        );
        if c == ir::SIMD_IOTA || c == ir::SIMD_LOAD || c == ir::SIMD_LOAD_RAW {
            n = rn;
            em = rem;
            et = ret;
            bt = rbt;
        }
        if !ok0 || !rvec && c != ir::SIMD_STORE && c != ir::SIMD_STORE_RAW {
            return self.bail();
        }
        if c == ir::SIMD_LOAD || c == ir::SIMD_STORE || c == ir::SIMD_LOAD_RAW || c == ir::SIMD_STORE_RAW {
            let mut p = x0;
            let mut at: i64 = 0;
            if c == ir::SIMD_LOAD || c == ir::SIMD_STORE {
                let sid = x0.i as u32;
                if x0.kind != IV_OBJ || !self.obj_valid(sid) || x1.kind != IV_INT {
                    return self.bail();
                }
                let sdm = self.obj_ref(sid).dm;
                let sdn = self.obj_ref(sid).dn;
                let dv = self.decl_view(sdm, sdn);
                if dv.fp < 0 {
                    return self.bail();
                }
                p = self.obj_ref(sid).slots[dv.fp as usize];
                at = x1.i;
            }
            return self.simd_ptr_mem(
                b,
                p,
                at,
                c == ir::SIMD_LOAD || c == ir::SIMD_LOAD_RAW,
                v0,
                n,
                em,
                et,
                tm,
                tt,
                rv.target,
                iv_int(tm, tt, 0),
            );
        }
        // Phase 2: allocate output vector/mask and handle byte-reinterpreting `SIMD_BITCAST`.
        let fl = bt == BuiltinType::BT_F32 || bt == BuiltinType::BT_F64;
        if fl && self.fm_refused() {
            return self.bail();
        }
        let mask = c != 255u8 && (ir::simd_op(c).rule == ir::SR_MASK || ir::simd_op(c).rule == ir::SR_CHANGED);
        let mut bits: u64 = 0;
        let mut id: u32 = 0;
        if !mask {
            id = self.obj_new(rn);
            if id == 0 {
                return none();
            }
        }
        if c == ir::SIMD_BITCAST {
            let w = pick(bt == BuiltinType::BT_F32, 32u64, bt_bits(bt, pw) as u64);
            let rw = pick(rbt == BuiltinType::BT_F32, 32u64, bt_bits(rbt, pw) as u64);
            if n * w != rn * rw {
                return self.bail();
            }
            let mut acc: u64 = 0;
            let mut have: u64 = 0;
            let mut j: u64 = 0;
            for i in 0..n {
                let ln = self.vlane(x0, i, em, et);
                if ln.kind == IV_NONE {
                    return self.bail();
                }
                if self.pa_on && fl && ln.f != ln.f {
                    return self.bail();
                }
                let lb = Interp::lane_bits(ln, bt, pw);
                for k in 0..w / 8 {
                    acc = acc | (lb >> k * 8 & 0xFF) << have;
                    have += 8;
                    if have == rw {
                        self.obj_mut(id).slots.set(j as usize, Interp::bits_lane(acc, rbt, rem, ret, pw));
                        j += 1;
                        acc = 0;
                        have = 0;
                    }
                }
            }
            self.vec_tag(id, tm, rv.target);
            return IVal { kind: IV_OBJ, tm: tm, ty: tt, i: id, f: 0.0 };
        }
        let mut on: u64 = 0;
        let mut om: ModuleId = 0;
        let mut ot = TYPE_NONE;
        let mut obt = BuiltinType::BT_VOID;
        if c == ir::SIMD_CAST_CHANGED && !self.vshape(tm, Interp::vop_ty(b, rv, 1), &mut on, &mut om, &mut ot, &mut obt) {
            return self.bail();
        }
        // Phase 3: execute per-lane element operations (`rn` lanes) for casts, arithmetic, blends, comparisons, and float ops.
        for i in 0..rn {
            let second = c == ir::SIMD_CONCAT && i >= n;
            let li = if c == ir::SIMD_HIGH_HALF {
                i + rn
            } else if second {
                i - n
            } else {
                i
            };
            let a = self.vlane(pick(second, x1, v0), li, em, et);
            let cv = pick(x1.kind == IV_OBJ, self.vlane(x1, i, em, et), x1);
            let need_cv = c != ir::SIMD_IOTA && c != ir::SIMD_CONCAT && c != ir::SIMD_LOW_HALF && c != ir::SIMD_HIGH_HALF && c != ir::SIMD_CAST_CHANGED && (c != 255u8 || rv.kind == ir::RV_BINARY);
            if c != ir::SIMD_IOTA && a.kind == IV_NONE || need_cv && x1.kind == IV_OBJ && cv.kind == IV_NONE {
                return self.bail();
            }
            if c == 255u8 && rv.kind == ir::RV_BINARY && cv.kind == IV_NONE {
                return self.bail();
            }
            let mut r = a;
            if c == 255u8 && rv.kind == ir::RV_CAST {
                r = self.cast(a, rem, ret);
            } else if c == 255u8 && fl {
                r = if rv.kind == ir::RV_UNARY {
                    Interp::fsign_lane(1, a, a, bt, rem, ret, pw)
                } else {
                    self.float_op(a.f, cv.f, rv.c, bt, rem, ret)
                };
            } else if c == 255u8 {
                r = iv_int(
                    rem,
                    ret,
                    self.lane_int(
                        rv.kind == ir::RV_UNARY,
                        pick(rv.kind == ir::RV_UNARY, rv.b as u8, rv.c),
                        a.i,
                        cv.i,
                        bt,
                        i,
                    ),
                );
            } else if c == ir::SIMD_IOTA {
                r = pick(fl, iv_float(rem, ret, i as f64), iv_int(rem, ret, i as i64));
            } else if c >= ir::SIMD_CMP_EQ && c <= ir::SIMD_CMP_GE {
                if cv.kind == IV_NONE {
                    return self.bail();
                }
                r = self.binary(a, cv, CMP_TOKS[(c - ir::SIMD_CMP_EQ) as usize] as u8, tm, TYPE_NONE);
            } else if c == ir::SIMD_CHOOSE {
                let alt = self.vlane(x2, i, em, et);
                if x0.kind != IV_INT || alt.kind == IV_NONE {
                    return self.bail();
                }
                r = pick((x0.i as u64 >> i & 1) != 0, a, alt);
            } else if c == ir::SIMD_LOW_HALF || c == ir::SIMD_HIGH_HALF || c == ir::SIMD_CONCAT {} else if c == ir::SIMD_CAST_CHANGED {
                let ov = self.vlane(x1, i, om, ot);
                if ov.kind == IV_NONE {
                    return self.bail();
                }
                r = iv_bool(tm, TYPE_NONE, self.lane_changed(a, bt, ov, obt));
            } else if fl && c >= ir::SIMD_MIN && c <= ir::SIMD_MAX && a.f != a.f && cv.f != cv.f {
                if cv.kind == IV_NONE {
                    return self.bail();
                }
                let q = pick(bt == BuiltinType::BT_F32, 1u64 << 22, 1u64 << 51);
                r = Interp::bits_lane(Interp::lane_bits(a, bt, pw) | q, bt, rem, ret, pw);
            } else if fl && (c == ir::SIMD_MINIMUM || c == ir::SIMD_MAXIMUM) {
                if cv.kind == IV_NONE {
                    return self.bail();
                }
                r = pick(Interp::fminmax(a.f, cv.f, c == ir::SIMD_MINIMUM, true), a, cv);
                if r.f != r.f {
                    let q = pick(bt == BuiltinType::BT_F32, 1u64 << 22, 1u64 << 51);
                    r = Interp::bits_lane(Interp::lane_bits(r, bt, pw) | q, bt, rem, ret, pw);
                }
            } else if fl && c >= ir::SIMD_MIN && c <= ir::SIMD_MAX {
                if cv.kind == IV_NONE {
                    return self.bail();
                }
                r = pick(Interp::fminmax(a.f, cv.f, c == ir::SIMD_MIN, false), a, cv);
            } else if fl && (c == ir::SIMD_ABS || c == ir::SIMD_COPYSIGN) {
                if c == ir::SIMD_COPYSIGN && cv.kind == IV_NONE {
                    return self.bail();
                }
                if self.pa_on && c == ir::SIMD_COPYSIGN && cv.f != cv.f {
                    return self.bail();
                }
                r = Interp::fsign_lane(pick(c == ir::SIMD_ABS, 0u8, 2u8), a, cv, bt, rem, ret, pw);
            } else if fl {
                if self.pa_on && c == ir::SIMD_IS_SIGN_NEG && a.f != a.f {
                    return self.bail();
                }
                let mut bit = none();
                let x2l = self.vlane(x2, i, em, et);
                if x2.kind == IV_OBJ && x2l.kind == IV_NONE {
                    return self.bail();
                }
                let fv = self.lane_float(c, a.f, cv.f, x2l.f, bt, &mut bit);
                r = pick(mask, bit, iv_float(rem, ret, Interp::fround(fv, bt)));
            } else {
                r = self.lane_simd_int(c, a.i, cv.i, bt, rbt, i, rem, ret);
            }
            if self.failed {
                return none();
            }
            if mask {
                bits = bits | pick(r.i != 0, 1u64, 0u64) << i;
            } else {
                r.tm = rem;
                r.ty = ret;
                self.obj_mut(id).slots.set(i as usize, r);
            }
        }
        if mask {
            return iv_int(tm, tt, bits as i64);
        }
        self.vec_tag(id, tm, rv.target);
        return IVal { kind: IV_OBJ, tm: tm, ty: tt, i: id, f: 0.0 };
    }

    fn vec_lanes(self: &mut Self, b: &ir::CoreBody, rv: &ir::Rvalue, x: &[IVal; 4]) IVal {
        let c = rv.c;
        let tm = b.module;
        let tt = self.vty(b, rv.target);
        let op = ir::simd_op(c);
        let vk = if op.rule == ir::SR_MASKED || op.rule == ir::SR_MLOAD || op.rule == ir::SR_MSTORE {
            op.arity as u32 - 1
        } else if op.rule == ir::SR_DOT4 {
            1u32
        } else {
            0u32
        };
        let mut n: u64 = 0;
        let mut em: ModuleId = 0;
        let mut et = TYPE_NONE;
        let mut bt = BuiltinType::BT_VOID;
        if !self.vshape(tm, Interp::vop_ty(b, rv, vk), &mut n, &mut em, &mut et, &mut bt) {
            return self.bail();
        }
        let fl = bt == BuiltinType::BT_F32 || bt == BuiltinType::BT_F64;
        let mut rn: u64 = 0;
        let mut rem: ModuleId = 0;
        let mut ret = TYPE_NONE;
        let mut rbt = BuiltinType::BT_VOID;
        let rvec = self.vshape(tm, rv.target, &mut rn, &mut rem, &mut ret, &mut rbt);
        if op.rule == ir::SR_REDUCE || op.rule == ir::SR_DOT {
            return self.vec_reduce(b, rv, x, n, em, et, bt);
        }
        let mut bits: u64 = 0;
        let mut id: u32 = 0;
        let oob = c == ir::SIMD_SWIZZLE_OOB || c == ir::SIMD_SWIZZLE2_OOB;
        let swz2 = c == ir::SIMD_SWIZZLE2_ZERO || c == ir::SIMD_SWIZZLE2_OOB;
        if (op.rule == ir::SR_INDEX || op.rule == ir::SR_MASKED || op.rule == ir::SR_WIDEN_HALF || op.rule == ir::SR_DOT4 || c == ir::SIMD_SWIZZLE_ZERO || c == ir::SIMD_SWIZZLE2_ZERO || op.rule == ir::SR_MLOAD) && !rvec {
            return self.bail();
        }
        if rvec && !oob {
            id = self.obj_new(rn);
            if id == 0 {
                return none();
            }
        }
        if op.rule == ir::SR_INDEX && rv.item.node == ir::IR_NONE {
            return self.bail();
        }
        if op.rule == ir::SR_INDEX || op.rule == ir::SR_RT_INDEX {
            let mut cnt = rn;
            let mut im: ModuleId = 0;
            let mut it = TYPE_NONE;
            let mut ib = BuiltinType::BT_VOID;
            let iop = pick(swz2, 2u32, 1u32);
            if op.rule == ir::SR_RT_INDEX && !self.vshape(
                tm,
                Interp::vop_ty(b, rv, iop),
                &mut cnt,
                &mut im,
                &mut it,
                &mut ib,
            ) {
                return self.bail();
            }
            let lim = pick(swz2, 2 * n, n);
            for i in 0..cnt {
                let k = if op.rule == ir::SR_INDEX {
                    ir::aux_lane(b, rv.item.node, i) as u64
                } else {
                    self.vlane(x[iop as usize], i, tm, TYPE_NONE).i as u64
                };
                if oob {
                    bits = bits | pick(k >= lim, 1u64, 0u64) << i;
                    continue;
                }
                let l = if k < n {
                    self.vlane(x[0], k, em, et)
                } else if c == ir::SIMD_SHUFFLE || c == ir::SIMD_SWIZZLE2_ZERO && k < 2 * n {
                    self.vlane(x[1], k - n, em, et)
                } else {
                    pick(fl, iv_float(em, et, 0.0), iv_int(em, et, 0))
                };
                self.obj_mut(id).slots.set(i as usize, l);
            }
            if oob {
                return iv_int(tm, tt, bits as i64);
            }
        } else if op.rule == ir::SR_MASKED {
            let mut k: u64 = 0;
            for i in 0..n {
                let vl = self.vlane(x[2], i, em, et);
                self.obj_mut(id).slots.set(i as usize, vl);
            }
            for i in 0..n {
                if (x[0].i as u64 >> i & 1) != 0 {
                    let (to, from) = pick(c == ir::SIMD_COMPRESS, (k, i), (i, k));
                    let vl = self.vlane(x[1], from, em, et);
                    self.obj_mut(id).slots.set(to as usize, vl);
                    k += 1;
                }
            }
        } else if op.rule == ir::SR_WIDEN_HALF {
            let pw = self.pw();
            let off = pick(c == ir::SIMD_WIDEN_ADD_HI || c == ir::SIMD_WIDEN_MUL_HI, rn, 0u64);
            for i in 0..rn {
                let res = if c == ir::SIMD_WIDEN_ADD_LO || c == ir::SIMD_WIDEN_ADD_HI {
                    let a = self.vlane(x[0], off + i, em, et).i;
                    let bv = self.vlane(x[1], off + i, em, et).i;
                    wrap_to(rbt, a.wrapping_add(bv), pw)
                } else if c == ir::SIMD_WIDEN_MUL_LO || c == ir::SIMD_WIDEN_MUL_HI {
                    let a = self.vlane(x[0], off + i, em, et).i;
                    let bv = self.vlane(x[1], off + i, em, et).i;
                    wrap_to(rbt, a.wrapping_mul(bv), pw)
                } else if c == ir::SIMD_PAIRWISE_ADD_WIDEN {
                    let a0 = self.vlane(x[0], 2 * i, em, et).i;
                    let a1 = self.vlane(x[0], 2 * i + 1, em, et).i;
                    wrap_to(rbt, a0.wrapping_add(a1), pw)
                } else {
                    let a0 = self.vlane(x[0], 2 * i, em, et).i;
                    let b0 = self.vlane(x[1], 2 * i, em, et).i;
                    let a1 = self.vlane(x[0], 2 * i + 1, em, et).i;
                    let b1 = self.vlane(x[1], 2 * i + 1, em, et).i;
                    wrap_to(rbt, a0.wrapping_mul(b0).wrapping_add(a1.wrapping_mul(b1)), pw)
                };
                self.obj_mut(id).slots.set(i as usize, iv_int(rem, ret, res));
            }
        } else if op.rule == ir::SR_DOT4 {
            let pw = self.pw();
            let mut n2: u64 = 0;
            let mut em2: ModuleId = 0;
            let mut et2 = TYPE_NONE;
            let mut bt2 = BuiltinType::BT_VOID;
            if !self.vshape(tm, Interp::vop_ty(b, rv, 2), &mut n2, &mut em2, &mut et2, &mut bt2) {
                return self.bail();
            }
            for i in 0..rn {
                let mut acc = self.vlane(x[0], i, rem, ret).i;
                for k in 0..4u64 {
                    let av = self.vlane(x[1], 4 * i + k, em, et).i;
                    let bv = self.vlane(x[2], 4 * i + k, em2, et2).i;
                    acc = acc.wrapping_add(av.wrapping_mul(bv));
                }
                self.obj_mut(id).slots.set(i as usize, iv_int(rem, ret, wrap_to(rbt, acc, pw)));
            }
        } else {
            return self.vec_mem(b, rv, x, n, em, et, x[(op.arity - 2) as usize].i as u64, id);
        }
        self.vec_tag(id, tm, rv.target);
        return IVal { kind: IV_OBJ, tm: tm, ty: tt, i: id, f: 0.0 };
    }

    fn vec_mem(
        self: &mut Self,
        b: &ir::CoreBody,
        rv: &ir::Rvalue,
        x: &[IVal; 4],
        n: u64,
        em: ModuleId,
        et: TypeId,
        m: u64,
        id: u32,
    ) IVal {
        let c = rv.c;
        let tm = b.module;
        let tt = self.vty(b, rv.target);
        let op = ir::simd_op(c);
        let store = op.rule == ir::SR_MSTORE;
        let v = x[(op.arity - 1) as usize];
        let ptrs = c == ir::SIMD_GATHER_PTR || c == ir::SIMD_SCATTER_PTR;
        let gat = c == ir::SIMD_GATHER || c == ir::SIMD_SCATTER || c == ir::SIMD_GATHER_UNCHECKED;
        let mut p = x[0];
        let mut len: u64 = 0;
        if c < ir::SIMD_GATHER_PTR {
            let sid = x[0].i as u32;
            if x[0].kind != IV_OBJ || !self.obj_valid(sid) {
                return self.bail();
            }
            let sdm = self.obj_ref(sid).dm;
            let sdn = self.obj_ref(sid).dn;
            let dv = self.decl_view(sdm, sdn);
            if dv.fp < 0 || dv.fl < 0 {
                return self.bail();
            }
            p = self.obj_ref(sid).slots[dv.fp as usize];
            len = self.obj_ref(sid).slots[dv.fl as usize].i as u64;
        }
        let start = x[1].i as u64;
        let mut act = m;
        if c == ir::SIMD_LOAD_OR {
            act = 0;
            for i in 0..n {
                if start <= len && i < len - start {
                    act = act | 1u64 << i;
                }
            }
        }
        let count = act.count_ones() as u64;
        if c == ir::SIMD_COMPRESS_STORE && (start > len || count > len - start) {
            self.it_trap_text(
                IT_TRAP_UB_OOB,
                format("index out of bounds: {} lanes from {} but the length is {}", count, start, len),
            );
            return none();
        }
        if c < ir::SIMD_GATHER_PTR && c != ir::SIMD_COMPRESS_STORE {
            for i in 0..n {
                let ix = pick(gat, self.vlane(x[1], i, tm, TYPE_NONE).i as u64, start);
                let bad = pick(gat, ix >= len, start > len || i >= len - start);
                if (act >> i & 1) != 0 && bad {
                    if gat {
                        self.it_trap_text(
                            IT_TRAP_UB_OOB,
                            format("lane {}: index out of bounds: the index is {} but the length is {}", i, ix, len),
                        );
                    } else {
                        self.it_trap_text(
                            IT_TRAP_UB_OOB,
                            format(
                                "lane {}: index out of bounds: the index is {} + {} but the length is {}",
                                i,
                                start,
                                i,
                                len,
                            ),
                        );
                    }
                    return none();
                }
            }
        }
        let mut k: u64 = 0;
        for i in 0..n {
            if (act >> i & 1) == 0 {
                if !store {
                    let vl = self.vlane(v, i, em, et);
                    self.obj_mut(id).slots.set(i as usize, vl);
                }
                continue;
            }
            let mut base = p;
            let mut at: i64 = 0;
            if ptrs {
                base = self.vlane(x[0], i, tm, TYPE_NONE);
                at = 0;
            } else if gat {
                at = self.vlane(x[1], i, tm, TYPE_NONE).i;
            } else if c == ir::SIMD_COMPRESS_STORE {
                at = (start + k) as i64;
            } else if c >= ir::SIMD_GATHER_PTR {
                at = i as i64;
            } else {
                at = (start + i) as i64;
            }
            k += 1;
            let mut obj: u32 = 0;
            let mut slot: u32 = 0;
            let mut cur = none();
            if !self.ptr_elem(b, base, at, et, &mut obj, &mut slot, &mut cur) {
                return none();
            }
            if store {
                let vl = self.vlane(v, i, em, et);
                self.obj_mut(obj).slots.set(slot as usize, vl);
            } else {
                let mut l = cur;
                l.tm = em;
                l.ty = et;
                self.obj_mut(id).slots.set(i as usize, l);
            }
        }
        if c == ir::SIMD_COMPRESS_STORE {
            return iv_int(tm, tt, count as i64);
        }
        if store {
            return iv_int(tm, tt, 0);
        }
        self.vec_tag(id, tm, rv.target);
        return IVal { kind: IV_OBJ, tm: tm, ty: tt, i: id, f: 0.0 };
    }

    fn vec_reduce(
        self: &mut Self,
        b: &ir::CoreBody,
        rv: &ir::Rvalue,
        x: &[IVal; 4],
        n: u64,
        em: ModuleId,
        et: TypeId,
        bt: BuiltinType,
    ) IVal {
        let c = rv.c;
        let tm = b.module;
        let tt = self.vty(b, rv.target);
        let fl = bt == BuiltinType::BT_F32 || bt == BuiltinType::BT_F64;
        if c == ir::SIMD_REDUCE_ADD_OVF || c == ir::SIMD_REDUCE_MUL_OVF {
            return iv_bool(tm, tt, !self.exact_fits(c == ir::SIMD_REDUCE_ADD_OVF, x[0], n, em, et, bt));
        }
        if c >= ir::SIMD_ARG_MIN && c <= ir::SIMD_ARG_MAX_NUM {
            let min = c == ir::SIMD_ARG_MIN || c == ir::SIMD_ARG_MIN_NUM;
            let mut best = n;
            for i in 0..n {
                let l = self.vlane(x[0], i, em, et);
                if fl && l.f != l.f {
                    continue;
                }
                if best == n {
                    best = i;
                    continue;
                }
                let o = self.vlane(x[0], best, em, et);
                let beats = if fl {
                    l.f != o.f && l.f < o.f == min || l.f == o.f && Interp::fsign(l.f) != Interp::fsign(o.f) && Interp::fsign(
                        l.f,
                    ) == min
                } else {
                    l.i != o.i && pick(bt_unsigned(bt), l.i as u64 < o.i as u64, l.i < o.i) == min
                };
                if beats {
                    best = i;
                }
            }
            return iv_int(tm, tt, best as i64);
        }
        let mut abt = bt;
        if c == ir::SIMD_DOT && !self.bt_of(tm, tt, &mut abt) {
            return self.bail();
        }
        let mut l = Vector::<IVal>::new();
        for i in 0..n {
            let mut a = self.vlane(x[0], i, em, et);
            if c == ir::SIMD_DOT {
                let p = self.cast(a, tm, tt);
                let q = self.cast(self.vlane(x[1], i, em, et), tm, tt);
                a = if fl {
                    self.float_op(p.f, q.f, TokenType::Star as u32, abt, tm, tt)
                } else {
                    self.lane_simd_int(ir::SIMD_WRAP_MUL, p.i, q.i, abt, abt, i, tm, tt)
                };
            }
            l.push(a);
        }
        let add = c == ir::SIMD_REDUCE_ADD || c == ir::SIMD_REDUCE_ADD_ORD || c == ir::SIMD_REDUCE_ADD_TREE || c == ir::SIMD_DOT;
        let mul = c == ir::SIMD_REDUCE_MUL || c == ir::SIMD_REDUCE_MUL_ORD || c == ir::SIMD_REDUCE_MUL_TREE;
        if c == ir::SIMD_REDUCE_ADD_TREE || c == ir::SIMD_REDUCE_MUL_TREE {
            let mut h = n / 2;
            while h != 0 {
                for i in 0..h {
                    l.set(
                        i as usize,
                        self.float_op(
                            l[i as usize].f,
                            l[(i + h) as usize].f,
                            pick(add, TokenType::Plus, TokenType::Star) as u32,
                            abt,
                            tm,
                            tt,
                        ),
                    );
                }
                h = h / 2;
            }
            return l[0];
        }
        let mut acc = if fl && (add || mul) {
            iv_float(tm, tt, pick(add, -0.0, 1.0))
        } else if c == ir::SIMD_DOT {
            iv_int(tm, tt, 0)
        } else {
            l[0]
        };
        let from = pick(fl && (add || mul) || c == ir::SIMD_DOT, 0u64, 1u64);
        for i in from..n {
            let a = l[i as usize];
            if fl && (add || mul) {
                acc = self.float_op(acc.f, a.f, pick(add, TokenType::Plus, TokenType::Star) as u32, abt, tm, tt);
            } else if fl {
                let lo = c == ir::SIMD_REDUCE_MIN_NUM || c == ir::SIMD_REDUCE_MINIMUM;
                acc = pick(Interp::fminmax(acc.f, a.f, lo, c >= ir::SIMD_REDUCE_MINIMUM), acc, a);
            } else if c == ir::SIMD_REDUCE_AND || c == ir::SIMD_REDUCE_OR || c == ir::SIMD_REDUCE_XOR {
                acc.i = if c == ir::SIMD_REDUCE_AND {
                    acc.i & a.i
                } else if c == ir::SIMD_REDUCE_OR {
                    acc.i | a.i
                } else {
                    acc.i ^ a.i
                };
            } else {
                let lc = if add {
                    ir::SIMD_WRAP_ADD
                } else if mul {
                    ir::SIMD_WRAP_MUL
                } else {
                    pick(c == ir::SIMD_REDUCE_MIN, ir::SIMD_MIN, ir::SIMD_MAX)
                };
                acc = self.lane_simd_int(lc, acc.i, a.i, abt, abt, i, tm, tt);
            }
        }
        acc.tm = tm;
        acc.ty = tt;
        return acc;
    }

    const fn exact_fits(self: &Self, add: bool, v: IVal, n: u64, em: ModuleId, et: TypeId, bt: BuiltinType) bool {
        let pw = self.pw();
        let w = bt_bits(bt, pw) as u64;
        let sg = bt_signed(bt);
        let mut lo: u64 = pick(add, 0u64, 1u64);
        let mut hi: i64 = 0;
        let mut neg = false;
        let mut over = false;
        for i in 0..n {
            let a = self.vlane(v, i, em, et).i;
            if add {
                let s = lo.wrapping_add(a as u64);
                hi = hi + pick(sg && a < 0, -1i64, 0i64) + pick(s < lo, 1i64, 0i64);
                lo = s;
                continue;
            }
            let mag = pick(sg && a < 0, (a as u64).wrapping_neg(), a as u64);
            if mag == 0 {
                return true;
            }
            neg = neg != (sg && a < 0);
            over = over || lo > 0xFFFFFFFFFFFFFFFFu64 / mag;
            lo = lo.wrapping_mul(mag);
        }
        if add {
            return pick(sg, hi == lo as i64 >> 63 && fits(bt, lo as i64, pw), hi == 0 && (w == 64 || lo >> w == 0));
        }
        let mut lim = 1u64 << w - 1;
        if !sg {
            lim = lim - 1 + lim;
        }
        return !over && (!sg && lo <= lim || sg && (lo < lim || neg && lo == lim));
    }

    const fn lane_float(self: &Self, c: u8, a: f64, c2: f64, c3: f64, bt: BuiltinType, bit: &mut IVal) f64 {
        let f32l = bt == BuiltinType::BT_F32;
        let mut minn: f64 = 2.2250738585072014e-308;
        let mut maxf: f64 = F64_MAX;
        if f32l {
            minn = 1.1754943508222875e-38;
            maxf = 3.4028234663852886e38;
        }
        let ab = math::fabs(a);
        let set = switch c {
            ir::SIMD_IS_NAN => a != a,
            ir::SIMD_IS_INF => ab > maxf,
            ir::SIMD_IS_FINITE => ab <= maxf,
            ir::SIMD_IS_NORMAL => ab >= minn && ab <= maxf,
            ir::SIMD_IS_SUBNORMAL => ab != 0.0 && ab < minn,
            ir::SIMD_IS_SIGN_NEG => Interp::fsign(a),
            _ => false,
        };
        bit.i = pick(set, 1i64, 0i64);
        if c == ir::SIMD_FMA && f32l {
            let p = a * c2;
            let s = p + c3;
            let bb = s - p;
            let e = p - (s - bb) + (c3 - bb);
            let sb = f64_bits(s);
            if e != 0.0 && it_isfinite(s) && (sb & 1) == 0 {
                return f64_from_bits(pick(e > 0.0 == s > 0.0, sb + 1, sb - 1));
            }
            return s;
        }
        return switch c {
            ir::SIMD_SQRT => math::sqrt(a),
            ir::SIMD_CEIL => math::ceil(a),
            ir::SIMD_FLOOR => math::floor(a),
            ir::SIMD_TRUNC => math::trunc(a),
            ir::SIMD_ROUND_EVEN => math::nearbyint(a),
            ir::SIMD_FMA => math::fma(a, c2, c3),
            _ => 0.0,
        };
    }

    fn lane_simd_int(
        self: &mut Self,
        c: u8,
        a: i64,
        c2: i64,
        bt: BuiltinType,
        rb: BuiltinType,
        i: u64,
        m: ModuleId,
        t: TypeId,
    ) IVal {
        let pw = self.pw();
        let w = bt_bits(bt, pw) as u64;
        let sg = bt_signed(bt);
        let min = pick(sg, wrap_to(bt, (1u64 << w - 1) as i64, pw), 0i64);
        let max = pick(sg, wrap_to(bt, ((1u64 << w - 1) - 1) as i64, pw), wrap_to(bt, -1, pw));
        let u = Interp::lane_bits(iv_int(m, t, a), bt, pw);
        let k = c2 as u64 & w - 1;
        let lt = pick(sg, a < c2, a as u64 < c2 as u64);
        if c >= ir::SIMD_WRAP_ADD && c <= ir::SIMD_WRAP_MUL || c >= ir::SIMD_OVF_ADD && c <= ir::SIMD_SAT_SUB {
            let op = if c == ir::SIMD_WRAP_ADD || c == ir::SIMD_OVF_ADD || c == ir::SIMD_SAT_ADD {
                TokenType::Plus
            } else if c == ir::SIMD_WRAP_SUB || c == ir::SIMD_OVF_SUB || c == ir::SIMD_SAT_SUB {
                TokenType::Minus
            } else {
                TokenType::Star
            };
            let mut o = false;
            let mut v: i64 = 0;
            if sg {
                let r = if op == TokenType::Plus {
                    add_ovf(a, c2)
                } else if op == TokenType::Minus {
                    sub_ovf(a, c2)
                } else {
                    mul_ovf(a, c2)
                };
                o = r.ovf || !fits(bt, r.v, pw);
                v = r.v;
            } else {
                v = Interp::lane_uop(op, a, c2, &mut o);
                o = o || !fits(bt, v, pw);
            }
            if c >= ir::SIMD_OVF_ADD && c <= ir::SIMD_OVF_MUL {
                return iv_bool(m, TYPE_NONE, o);
            }
            if c == ir::SIMD_SAT_ADD && o {
                return iv_int(m, t, pick(sg && c2 < 0, min, max));
            }
            if c == ir::SIMD_SAT_SUB && o {
                return iv_int(m, t, pick(sg && c2 < 0, max, min));
            }
            return iv_int(m, t, wrap_to(bt, v, pw));
        }
        let v = switch c {
            ir::SIMD_WRAP_NEG => wrap_to(bt, a.wrapping_neg(), pw),
            ir::SIMD_WRAP_SHL => wrap_to(bt, (a as u64 << k) as i64, pw),
            ir::SIMD_WRAP_SHR => pick(sg, a >> k as i64, (u >> k) as i64),
            ir::SIMD_MIN => pick(lt, a, c2),
            ir::SIMD_MAX => pick(lt, c2, a),
            ir::SIMD_WRAP_ABS => pick(a < 0, wrap_to(bt, a.wrapping_neg(), pw), a),
            ir::SIMD_ABS_DIFF => wrap_to(
                rb,
                pick(
                    pick(sg, a > c2, a as u64 > c2 as u64),
                    (a as u64).wrapping_sub(c2 as u64),
                    (c2 as u64).wrapping_sub(a as u64),
                ) as i64,
                pw,
            ),
            ir::SIMD_CLZ => (u.leading_zeros() as u64 - (64 - w)) as i64,
            ir::SIMD_CTZ => pick(u == 0, w, u.trailing_zeros() as u64) as i64,
            ir::SIMD_POPCNT => u.count_ones() as i64,
            ir::SIMD_ROTL => wrap_to(bt, (u << k | u >> (w - k & w - 1)) as i64, pw),
            ir::SIMD_ROTR => wrap_to(bt, (u >> k | u << (w - k & w - 1)) as i64, pw),
            ir::SIMD_NARROW_SAT => pick(a < 0 && sg && !bt_signed(rb), 0i64, a),
            _ => a,
        };
        if c == ir::SIMD_ABS && sg {
            if a == min {
                return self.lane_trap(IT_TRAP_UB_OVERFLOW, i, ir::lane_trap_msg(ir::RV_SIMD, c, false));
            }
            return iv_int(m, t, pick(a < 0, a.wrapping_neg(), a));
        }
        if c == ir::SIMD_BITREV || c == ir::SIMD_BSWAP {
            let step = pick(c == ir::SIMD_BSWAP, 8u64, 1u64);
            let mut r: u64 = 0;
            let mut j: u64 = 0;
            while j < w {
                r = r | (u >> j & (1u64 << step) - 1) << w - step - j;
                j += step;
            }
            return iv_int(m, t, wrap_to(bt, r as i64, pw));
        }
        if c == ir::SIMD_NARROW_CHECKED {
            if !self.lane_fits(a, bt, rb) {
                return self.lane_trap(IT_TRAP_UB_OVERFLOW, i, ir::lane_trap_msg(ir::RV_SIMD, c, false));
            }
            return iv_int(m, t, wrap_to(rb, a, pw));
        }
        if c == ir::SIMD_NARROW_SAT {
            let rw = bt_bits(rb, pw) as u64;
            let rmax = pick(bt_signed(rb), (1u64 << rw - 1) - 1, (1u64 << rw) - 1) as i64;
            let rmin = pick(bt_signed(rb), 0 - (1u64 << rw - 1) as i64, 0i64);
            let big = pick(sg, v > rmax, v as u64 > rmax as u64);
            return iv_int(m, t, pick(big, rmax, pick(sg && v < rmin, rmin, v)));
        }
        return iv_int(m, t, v);
    }

    pub(module) fn binary(self: &mut Self, l: IVal, r: IVal, tok2: u8, m: ModuleId, target: TypeId) IVal {
        if l.kind == IV_INT && r.kind == IV_INT {
            let mut ob = BuiltinType::BT_COUNT;
            let _ = self.bt_of(l.tm, l.ty, &mut ob);
            let mut rb = BuiltinType::BT_COUNT;
            let _ = self.bt_of(m, target, &mut rb);
            let mut cb = BuiltinType::BT_COUNT;
            let _ = self.bt_of(r.tm, r.ty, &mut cb);
            return self.int_op(l.i, r.i, tok2, ob, rb, cb, m, target);
        }
        if l.kind == IV_BOOL && r.kind == IV_BOOL {
            return self.bool_op(l.i != 0, r.i != 0, tok2, m, target);
        }
        if l.kind == IV_FLOAT && r.kind == IV_FLOAT {
            let mut tb = BuiltinType::BT_F64;
            let _ = self.bt_of(l.tm, l.ty, &mut tb);
            return self.float_op(l.f, r.f, tok2, tb, m, target);
        }
        let teq0 = tok2 as TokenType;
        let eqop = teq0 == TokenType::EqualEqual || teq0 == TokenType::BangEqual;
        if l.kind == IV_PTR && r.kind == IV_PTR || eqop && (l.kind == IV_PTR && r.kind == IV_INT && r.i == 0 || l.kind == IV_INT && l.i == 0 && r.kind == IV_PTR) {
            if !eqop {
                return self.bail();
            }
            if self.pa_on && l.kind == IV_PTR && r.kind == IV_PTR && pv_obj(l) != pv_obj(r) && self.pa_ref(pv_obj(l)) && self.pa_ref(
                pv_obj(r),
            ) {
                return self.bail();
            }
            return iv_bool(m, target, l.i == r.i == (teq0 == TokenType::EqualEqual));
        }
        if l.kind == IV_PTR && r.kind == IV_INT {
            let t = tok2 as TokenType;
            let mut d = r.i;
            if t == TokenType::Minus {
                d = 0 - d;
            } else if t != TokenType::Plus {
                return self.bail();
            }
            let no = pv_off(l) as i64 + d;
            if no < 0 || no > 0xFFFFFFFF {
                return self.bail();
            }
            return iv_ptr(m, target, pv_obj(l), no as u32);
        }
        if eqop && (l.kind == IV_STR || r.kind == IV_STR || l.kind == IV_OBJ && r.kind == IV_OBJ) {
            let mut lb = Vector::<u8>::new();
            let mut rb2 = Vector::<u8>::new();
            let okl = self.str_bytes(l, &mut lb);
            let okr = okl && self.str_bytes(r, &mut rb2);
            if okl && okr {
                let mut eq = lb.len() == rb2.len();
                if eq {
                    for i in 0..lb.len() {
                        if lb[i] != rb2[i] {
                            eq = false;
                            break;
                        }
                    }
                }
                if teq0 == TokenType::BangEqual {
                    eq = !eq;
                }
                return iv_bool(m, target, eq);
            }
        }
        return self.bail();
    }

    const fn float_op(self: &mut Self, a: f64, c: f64, tok2: u32, tb: BuiltinType, m: ModuleId, target: TypeId) IVal {
        if self.fm_refused() {
            return self.bail();
        }
        let t = (tok2 as u8) as TokenType;
        if t == TokenType::EqualEqual {
            return iv_bool(m, target, a == c);
        }
        if t == TokenType::BangEqual {
            return iv_bool(m, target, a != c);
        }
        if t == TokenType::LessThan {
            return iv_bool(m, target, a < c);
        }
        if t == TokenType::LessThanEqual {
            return iv_bool(m, target, a <= c);
        }
        if t == TokenType::GreaterThan {
            return iv_bool(m, target, a > c);
        }
        if t == TokenType::GreaterThanEqual {
            return iv_bool(m, target, a >= c);
        }
        let mut v: f64 = 0.0;
        if t == TokenType::Plus {
            v = a + c;
        } else if t == TokenType::Minus {
            v = a - c;
        } else if t == TokenType::Star {
            v = a * c;
        } else if t == TokenType::Slash {
            v = a / c;
        } else if t == TokenType::Percent {
            v = math::fmod(a, c);
        } else {
            return self.bail();
        }
        if v != v {
            v = if a != a {
                f64_from_bits(f64_bits(a) | 0x8000000000000)
            } else if c != c {
                f64_from_bits(f64_bits(c) | 0x8000000000000)
            } else {
                f64_from_bits(0x7FF8000000000000)
            };
        }
        if tb == BuiltinType::BT_F32 {
            v = v as f32;
        }
        return iv_float(m, target, v);
    }

    const fn bool_op(self: &mut Self, a: bool, c: bool, tok2: u32, m: ModuleId, target: TypeId) IVal {
        let t = (tok2 as u8) as TokenType;
        if t == TokenType::AmpersandAmpersand || t == TokenType::Ampersand {
            return iv_bool(m, target, a && c);
        }
        if t == TokenType::PipePipe || t == TokenType::Pipe {
            return iv_bool(m, target, a || c);
        }
        if t == TokenType::EqualEqual {
            return iv_bool(m, target, a == c);
        }
        if t == TokenType::BangEqual {
            return iv_bool(m, target, a != c);
        }
        return self.bail();
    }

    const fn int_op(
        self: &mut Self,
        a: i64,
        c: i64,
        tok2: u32,
        lb: BuiltinType,
        rb: BuiltinType,
        cb: BuiltinType,
        m: ModuleId,
        target: TypeId,
    ) IVal {
        let t = (tok2 as u8) as TokenType;
        let ob = if t != TokenType::LeftShift && t != TokenType::RightShift && (bt_signed(rb) || bt_unsigned(rb)) {
            rb
        } else {
            lb
        };
        let uns = ob != BuiltinType::BT_COUNT && bt_unsigned(ob);
        let mut bits = 64;
        if ob != BuiltinType::BT_COUNT {
            bits = bt_bits(ob, self.pw());
        }
        if t == TokenType::EqualEqual || t == TokenType::BangEqual || t == TokenType::LessThan || t == TokenType::LessThanEqual || t == TokenType::GreaterThan || t == TokenType::GreaterThanEqual {
            let xa = cval_exact(a, pick(lb != BuiltinType::BT_COUNT, lb, cb));
            let xc = cval_exact(c, pick(cb != BuiltinType::BT_COUNT, cb, lb));
            let eq = xa == xc;
            let lt = xa < xc;
            let res = switch t {
                TokenType::EqualEqual => eq,
                TokenType::BangEqual => !eq,
                TokenType::LessThan => lt,
                TokenType::LessThanEqual => lt || eq,
                TokenType::GreaterThan => !lt && !eq,
                _ => !lt,
            };
            return iv_bool(m, target, res);
        }
        if t == TokenType::Ampersand || t == TokenType::Pipe || t == TokenType::Caret {
            let v = switch t {
                TokenType::Ampersand => a & c,
                TokenType::Pipe => a | c,
                _ => a ^ c,
            };
            if uns {
                return iv_int(m, target, wrap_to(ob, v, self.pw()));
            }
            return self.int_op_finish(v, rb, m, target);
        }
        if t == TokenType::LeftShift || t == TokenType::RightShift {
            if c < 0 || c >= bits as i64 {
                return self.trap_none(IT_TRAP_UB_SHIFT, "shift out of range");
            }
            if uns {
                let u = if t == TokenType::LeftShift {
                    a as u64 << c as u64
                } else {
                    let mask = if bits == 64 {
                        0xFFFFFFFFFFFFFFFFu64
                    } else {
                        (1u64 << bits as u64) - 1u64
                    };
                    (a as u64 & mask) >> c as u64
                };
                return iv_int(m, target, wrap_to(ob, u as i64, self.pw()));
            }
            let v = if t == TokenType::LeftShift {
                let sv = (a as u64 << c as u64) as i64;
                if ob == BuiltinType::BT_COUNT {
                    sv
                } else {
                    wrap_to(ob, sv, self.pw())
                }
            } else {
                a >> c
            };
            return self.int_op_finish(v, rb, m, target);
        }
        if uns {
            let ul = a as u64;
            let ur = c as u64;
            let mut u: u64 = 0;
            if t == TokenType::Plus || t == TokenType::Minus || t == TokenType::Star {
                let mut o = false;
                if t == TokenType::Plus {
                    u = ul.wrapping_add(ur);
                    o = u < ul;
                } else if t == TokenType::Minus {
                    u = ul.wrapping_sub(ur);
                    o = ur > ul;
                } else {
                    let (p, po) = ul.overflowing_mul(ur);
                    u = p;
                    o = po;
                }
                if o || !fits(ob, u as i64, self.pw()) {
                    if bt_unbounded(ob) {
                        return self.bail();
                    }
                    return self.trap_none(IT_TRAP_UB_OVERFLOW, "arithmetic overflow");
                }
            } else if t == TokenType::Slash || t == TokenType::Percent {
                if ur == 0 {
                    return self.trap_none(IT_TRAP_UB_DIV_ZERO, "division by zero");
                }
                u = pick(t == TokenType::Slash, ul / ur, ul % ur);
            } else {
                return self.bail();
            }
            return iv_int(m, target, wrap_to(ob, u as i64, self.pw()));
        }
        let type_min = pick(bits == 64, I64_MIN, (1u64 << (bits - 1) as u64).wrapping_neg() as i64);
        let mut v: i64 = 0;
        if t == TokenType::Plus || t == TokenType::Minus || t == TokenType::Star {
            let o = if t == TokenType::Plus {
                add_ovf(a, c)
            } else if t == TokenType::Minus {
                sub_ovf(a, c)
            } else {
                mul_ovf(a, c)
            };
            if o.ovf {
                if bt_unbounded(ob) {
                    return self.bail();
                }
                return self.trap_none(IT_TRAP_UB_OVERFLOW, "arithmetic overflow");
            }
            v = o.v;
        } else if t == TokenType::Slash || t == TokenType::Percent {
            if c == 0 {
                return self.trap_none(IT_TRAP_UB_DIV_ZERO, "division by zero");
            }
            if c == -1 && a == type_min {
                return self.trap_none(IT_TRAP_UB_OVERFLOW, "arithmetic overflow");
            }
            v = pick(t == TokenType::Slash, a / c, a % c);
        } else {
            return self.bail();
        }
        return self.int_op_finish(v, rb, m, target);
    }

    const fn int_op_finish(self: &mut Self, v: i64, rb: BuiltinType, m: ModuleId, target: TypeId) IVal {
        if rb == BuiltinType::BT_NAT && v < 0 {
            return self.trap_none(IT_TRAP_UB_OVERFLOW, "a nat below 0");
        }
        if rb != BuiltinType::BT_COUNT && !fits(rb, v, self.pw()) {
            if bt_signed(rb) {
                return self.trap_none(IT_TRAP_UB_OVERFLOW, "arithmetic overflow");
            }
            return self.bail();
        }
        return iv_int(m, target, v);
    }

    pub(module) const fn unary(self: &mut Self, v: IVal, tok2: u8, m: ModuleId, target: TypeId) IVal {
        let t = tok2 as TokenType;
        if v.kind == IV_BOOL && t == TokenType::Bang {
            return iv_bool(m, target, v.i == 0);
        }
        if v.kind == IV_FLOAT && t == TokenType::Minus {
            if self.fm_refused() {
                return self.bail();
            }
            let mut tb = BuiltinType::BT_F64;
            let _ = self.bt_of(v.tm, v.ty, &mut tb);
            let mut r = -v.f;
            if tb == BuiltinType::BT_F32 {
                r = r as f32;
            }
            return iv_float(m, target, r);
        }
        if v.kind != IV_INT {
            return self.bail();
        }
        let mut tb = BuiltinType::BT_COUNT;
        let _ = self.bt_of(m, target, &mut tb);
        if t == TokenType::Minus {
            if v.i == I64_MIN || tb != BuiltinType::BT_COUNT && !fits(tb, -v.i, self.pw()) {
                return self.trap_none(IT_TRAP_UB_OVERFLOW, "arithmetic overflow");
            }
            return iv_int(m, target, -v.i);
        }
        if t == TokenType::Tilde {
            if tb == BuiltinType::BT_COUNT {
                let _ = self.bt_of(v.tm, v.ty, &mut tb);
            }
            if tb == BuiltinType::BT_COUNT {
                return self.bail();
            }
            return iv_int(m, target, wrap_to(tb, ~v.i, self.pw()));
        }
        return self.bail();
    }

    fn cast_pointer(self: &mut Self, v: IVal, m: ModuleId, target: TypeId) IVal {
        if v.kind == IV_INT && v.i == 0 {
            return iv_ptr(m, target, 0, 0);
        }
        if v.kind == IV_INT && v.i > 0 && v.i <= 0xFFFFFFFF {
            return iv_ptr(m, target, 0, v.i as u32);
        }
        if v.kind != IV_PTR {
            return self.bail();
        }
        let mut out = v;
        out.tm = m;
        out.ty = target;
        if target == TYPE_NONE {
            return out;
        }
        let mut rm: ModuleId = 0;
        let mut rt = TYPE_NONE;
        if !self.rty(m, target, &mut rm, &mut rt) {
            return self.bail();
        }
        let a = self.p().module_ast_const(rm);
        let y = *a.type_at(rt);
        if y.kind != TypeKind::TYPE_POINTER && y.kind != TypeKind::TYPE_REFERENCE {
            return self.bail();
        }
        let mut em: ModuleId = 0;
        let mut et = TYPE_NONE;
        if !self.rty(rm, y.as_data.elem, &mut em, &mut et) {
            return self.bail();
        }
        let ey = *self.p().module_ast_const(em).type_at(et);
        if ey.kind == TypeKind::TYPE_BUILTIN && ey.builtin() == BuiltinType::BT_VOID {
            return out;
        }
        let bid = pv_obj(v);
        if !self.obj_valid(bid) {
            return out;
        }
        let mut sm: ModuleId = 0;
        let mut st = TYPE_NONE;
        if v.ty != TYPE_NONE && self.rty(v.tm, v.ty, &mut sm, &mut st) {
            let sy = *self.p().module_ast_const(sm).type_at(st);
            let mut am: ModuleId = 0;
            let mut at = TYPE_NONE;
            if (sy.kind == TypeKind::TYPE_POINTER || sy.kind == TypeKind::TYPE_REFERENCE) && self.rty(
                sm,
                sy.as_data.elem,
                &mut am,
                &mut at,
            ) {
                if self.teq(am, at, em, et) {
                    return out;
                }
                let ay = *self.p().module_ast_const(am).type_at(at);
                let seq = ay.kind == TypeKind::TYPE_ARRAY || ay.kind == TypeKind::TYPE_SIMD;
                if seq && self.teq(am, ay.as_data.arr.elem, em, et) {
                    let off = pv_off(v) as usize;
                    if off >= self.obj_ref(bid).slots.len() {
                        return self.bail();
                    }
                    let av = self.obj_ref(bid).slots[off];
                    if av.kind != IV_OBJ {
                        return self.bail();
                    }
                    return iv_ptr(m, target, av.i as u32, 0);
                }
                let agg = seq || ay.kind == TypeKind::TYPE_STRUCT || ay.kind == TypeKind::TYPE_INSTANCE;
                if agg && !self.teq(am, at, em, et) {
                    return self.bail();
                }
            }
        }
        if self.obj_ref(bid).heap == 0 && !self.scalar_view(v, self.obj_ref(bid), em, et) {
            return self.bail();
        }
        if self.obj_ref(bid).heap != 0 && self.obj_ref(bid).et == TYPE_NONE && pv_off(v) == 0 {
            let l = self.lsvc.layout(em, et);
            if !l.ok || l.size == 0 {
                return self.bail();
            }
            let bytes = self.obj_ref(bid).bytes;
            if bytes % l.size != 0 {
                return self.bail();
            }
            if !self.obj_resize(bid, bytes / l.size) {
                return none();
            }
            let b2 = self.obj_mut(bid);
            b2.em = em;
            b2.et = et;
            b2.esz = l.size;
            return out;
        }
        let bet = self.obj_ref(bid).et;
        let bem = self.obj_ref(bid).em;
        if bet != TYPE_NONE && !self.teq(bem, bet, em, et) && !(self.is_ubyte(bem, bet) && self.is_ubyte(em, et)) {
            return self.bail();
        }
        return out;
    }

    fn scalar_view(self: &Self, v: IVal, blk: &IObj, em: ModuleId, et: TypeId) bool {
        let off = pv_off(v) as usize;
        let mut sm: ModuleId = 0;
        let mut st = TYPE_NONE;
        if off < blk.slots.len() {
            let sv = blk.slots[off];
            if sv.kind == IV_INT || sv.kind == IV_FLOAT || sv.kind == IV_BOOL {
                sm = sv.tm;
                st = sv.ty;
            } else if sv.kind != IV_NONE {
                return true;
            }
        }
        if st == TYPE_NONE && v.ty != TYPE_NONE {
            let mut pm: ModuleId = 0;
            let mut pt = TYPE_NONE;
            if !self.rty(v.tm, v.ty, &mut pm, &mut pt) {
                return true;
            }
            let py = *self.p().module_ast_const(pm).type_at(pt);
            if py.kind != TypeKind::TYPE_POINTER && py.kind != TypeKind::TYPE_REFERENCE || !self.rty(
                pm,
                py.as_data.elem,
                &mut sm,
                &mut st,
            ) {
                return true;
            }
        }
        if st == TYPE_NONE {
            return true;
        }
        let sy = *self.p().module_ast_const(sm).type_at(st);
        if sy.kind != TypeKind::TYPE_BUILTIN || sy.builtin() == BuiltinType::BT_VOID {
            return true;
        }
        return self.teq(sm, st, em, et) || self.is_ubyte(sm, st) && self.is_ubyte(em, et);
    }

    pub(module) fn cast(self: &mut Self, v: IVal, m: ModuleId, target: TypeId) IVal {
        let mut rm: ModuleId = 0;
        let mut rt = TYPE_NONE;
        if self.rty(m, target, &mut rm, &mut rt) {
            let yk = self.p().module_ast_const(rm).type_at(rt).kind;
            if yk == TypeKind::TYPE_POINTER || yk == TypeKind::TYPE_REFERENCE {
                return self.cast_pointer(v, m, target);
            }
        }
        let mut tb = BuiltinType::BT_I64;
        if !self.bt_of(m, target, &mut tb) {
            return self.bail();
        }
        if tb == BuiltinType::BT_C32 || tb == BuiltinType::BT_C64 || tb == BuiltinType::BT_BOOL || tb == BuiltinType::BT_VALIST || tb == BuiltinType::BT_VOID {
            return self.bail();
        }
        if tb == BuiltinType::BT_F32 || tb == BuiltinType::BT_F64 {
            let mut fv: f64 = 0.0;
            if v.kind == IV_FLOAT {
                fv = v.f;
            } else if v.kind == IV_INT {
                let mut ob = BuiltinType::BT_I64;
                let _ = self.bt_of(v.tm, v.ty, &mut ob);
                if tb == BuiltinType::BT_F32 {
                    fv = pick(bt_unsigned(ob), (v.i as u64) as f32, v.i as f32);
                } else if bt_unsigned(ob) {
                    fv = (v.i as u64) as f64;
                } else {
                    fv = v.i as f64;
                }
            } else {
                return self.bail();
            }
            if tb == BuiltinType::BT_F32 {
                fv = fv as f32;
            }
            return iv_float(m, target, fv);
        }
        if v.kind == IV_FLOAT && bt_unbounded(tb) {
            let t = math::trunc(v.f);
            if v.f != v.f || t >= 9223372036854775808.0 || t < -9223372036854775808.0 || tb == BuiltinType::BT_NAT && t < 0.0 {
                return self.bail();
            }
            return iv_int(m, target, t as i64);
        }
        if v.kind == IV_FLOAT {
            let bits = bt_bits(tb, self.pw());
            let t = math::trunc(v.f);
            if v.f != v.f || bt_unsigned(tb) && t <= 0.0 {
                return iv_int(m, target, 0);
            }
            let half = (1u64 << (bits - 1) as u64) as f64;
            if bt_unsigned(tb) {
                if t >= 2.0 * half {
                    return iv_int(m, target, wrap_to(tb, -1, self.pw()));
                }
                return iv_int(m, target, wrap_to(tb, (t as u64) as i64, self.pw()));
            }
            if t >= half {
                return iv_int(m, target, wrap_to(tb, ((1u64 << (bits - 1) as u64) - 1) as i64, self.pw()));
            }
            if t <= 0.0 - half {
                return iv_int(m, target, wrap_to(tb, (1u64 << (bits - 1) as u64).wrapping_neg() as i64, self.pw()));
            }
            return iv_int(m, target, t as i64);
        }
        if v.kind == IV_INT && bt_unbounded(tb) {
            let mut sb = BuiltinType::BT_I64;
            let _ = self.bt_of(v.tm, v.ty, &mut sb);
            if bt_unsigned(sb) && v.i < 0 {
                return self.bail();
            }
            if tb == BuiltinType::BT_NAT && v.i < 0 {
                return self.trap_none(IT_TRAP_UB_OVERFLOW, "a nat below 0");
            }
            return iv_int(m, target, v.i);
        }
        if v.kind == IV_BOOL || v.kind == IV_INT {
            return iv_int(m, target, wrap_to(tb, v.i, self.pw()));
        }
        return self.bail();
    }
}
