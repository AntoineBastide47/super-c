// Bounds-check elimination stdlib, coalescing, IV, and edge analyses.
import ir::bce::core as *;
import ast::ast as *;
import lexer::token_type as tt;
import ir::core as ir;
import ir::facts as fx;
import ir::inline as inl;
import ir::layout as lay;
import module::loader as loader;

extend Bce {
    pub(module) const fn len_call_receiver(self: &Self, b: &ir::CoreBody, t: &ir::Terminator) u32 {
        let opid = b.oper_arg(t.args_start as usize);
        let op = b.operand(opid);
        if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE {
            return ir::IR_NONE;
        }
        let l = self.fx.whole_local(b, op.data);
        if l != ir::IR_NONE {
            let rb = *self.fx.refof.at(l as usize);
            if rb.ok && rb.my_v == self.fx.ver(l) {
                return rb.pl;
            }
        }
        return op.data;
    }

    pub(module) fn init_sbk(self: &mut Self, pkg: &loader::Package) {
        if self.sbk_pkg == pkg as *const loader::Package {
            return;
        }
        self.sbk_pkg = pkg;
        self.sbk_mod_off.clear();
        self.sbk_mod_len.clear();
        self.sbk_flat.clear();
        let pk = pkg;
        for m in 0..pk.modules.len() {
            let mut off = u32::MAX;
            let mut n: u32 = 0;
            if pk.modules.at(m).has_ast {
                let mp = pk.modules.at(m).path.as_str();
                if mp == "__std::vector" || mp == "std::vector" || mp == "__std::slice" || mp == "std::slice" || mp == "__std::str" || mp == "std::str" || mp == "__std::array" || mp == "std::array" {
                    let a = pk.module_ast_const(m as ModuleId);
                    off = self.sbk_flat.len() as u32;
                    n = a.nodes.len() as u32;
                    for _ in 0..n {
                        self.sbk_flat.push(254);
                    }
                }
            }
            self.sbk_mod_off.push(off);
            self.sbk_mod_len.push(n);
        }
    }

    pub(module) fn sbk_of(self: &mut Self, d: DefId, args_len: u32) u8 {
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || d.module as usize >= self.sbk_mod_off.len() {
            return ir::SBK_NONE;
        }
        let off = self.sbk_mod_off[d.module as usize];
        if off == u32::MAX || d.node >= self.sbk_mod_len[d.module as usize] {
            return ir::SBK_NONE;
        }
        let idx = (off + d.node) as usize;
        let cached = self.sbk_flat[idx];
        if cached != 254 {
            return cached;
        }
        let pk = self.fx.p();
        let mut k = inl::std_bounds_kind(pk, d, args_len);
        if k == ir::SBK_NONE && args_len == 1 {
            let md = pk.modules.at(d.module as usize);
            let a = pk.module_ast_const(d.module);
            if a.at_const(d.node).kind == NodeKind::NODE_FUNCTION {
                let sp = a.at_const(a.ext_name(d.node)).span;
                let nm = md.source.as_str().slice(sp.start as usize, sp.end as usize);
                if nm == "len" || nm == "is_empty" {
                    k = 255;
                }
            }
        }
        self.sbk_flat.set(idx, k);
        return k;
    }

    pub(module) fn sbk_site(self: &mut Self, b: &ir::CoreBody, blk: u32) bool {
        let t = &b.block_ref(blk).term;
        if t.kind != ir::TM_CALL || t.intr != ir::CI_NONE || t.proved == ir::CP_BOUNDS || t.callee.node == NODE_NONE || t.args_len < 2 {
            return false;
        }
        let k = self.sbk_of(t.callee, t.args_len);
        return k == ir::SBK_ELEM_PTR || k == ir::SBK_ARR_ELEM_PTR || k == ir::SBK_STR_BYTE_AT || k == ir::SBK_ELEM_SET || k == ir::SBK_SLICE_SET || k == ir::SBK_ARR_SET || k == ir::SBK_STR_SLICE;
    }

    const fn is_unsigned_op(self: &Self, b: &ir::CoreBody, opid: u32) bool {
        let ty = b.operand(opid).ty;
        if ty == TYPE_NONE {
            return false;
        }
        let y = *self.fx.p().module_ast_const(b.module).type_at(ty);
        return y.kind == TypeKind::TYPE_BUILTIN && bt_is_unsigned(y.builtin());
    }

    const fn sbk_array_len(self: &Self, b: &ir::CoreBody, opid: u32) i64 {
        let mut ty = b.operand(opid).ty;
        if ty == TYPE_NONE {
            return 0 - 1;
        }
        let pk = self.fx.p();
        let a = pk.module_ast_const(b.module);
        let mut y = *a.type_at(ty);
        if y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_POINTER {
            ty = y.as_data.elem;
            if ty == TYPE_NONE {
                return 0 - 1;
            }
            y = *a.type_at(ty);
        }
        if y.kind == TypeKind::TYPE_ARRAY && !y.arr_sym() && y.as_data.arr.len > 0 && y.as_data.arr.len <= CMAX {
            return y.as_data.arr.len;
        }
        if y.kind != TypeKind::TYPE_INSTANCE {
            return 0 - 1;
        }
        let inst = a.instance(y.as_data.inst);
        if inst.n < 2 {
            return 0 - 1;
        }
        let ay = *a.type_at(inst.args[1]);
        if ay.kind != TypeKind::TYPE_CONST {
            return 0 - 1;
        }
        let c = ay.cval();
        if c.is_negative() || c.limb(1) != 0 {
            return 0 - 1;
        }
        let n = c.limb(0);
        if n == 0 || n > CMAX as u64 {
            return 0 - 1;
        }
        return n as i64;
    }

    pub(module) fn check_sbk_call(
        self: &mut Self,
        b: &mut ir::CoreBody,
        blk: u32,
        t: &mut ir::Terminator,
        check_only: bool,
    ) {
        if t.kind != ir::TM_CALL || t.intr != ir::CI_NONE || t.callee.node == NODE_NONE || t.args_len < 2 {
            return;
        }
        let k = self.sbk_of(t.callee, t.args_len);
        if k == ir::SBK_NONE || k == ir::SBK_RANGE_SLICE || k == ir::SBK_ARR_RANGE_SLICE {
            return;
        }
        let iop = b.oper_arg((t.args_start + 1) as usize);
        if !self.is_unsigned_op(b, iop) {
            return;
        }
        let lp_none = lenbind_none();
        let lk_none = fx::vkey_none();
        if k == ir::SBK_ARR_ELEM_PTR || k == ir::SBK_ARR_SET {
            let n = self.sbk_array_len(b, b.oper_arg(t.args_start as usize));
            if n <= 0 {
                return;
            }
            let ik = self.vkey(b, iop);
            let lk = fx::VKey { is_const: true, c: n, is_local: false, l: 0, v: 0, off: 0 };
            if !check_only && t.proved != ir::CP_BOUNDS {
                let ok = ik.is_const && ik.c >= 0 && ik.c < n || self.narrow_below(b, &ik, n) || self.fold_proved(
                    b,
                    &ik,
                    &lk,
                    &lp_none,
                    false,
                );
                if ok {
                    b.set_term_proved(blk, ir::CP_BOUNDS);
                    t.proved = ir::CP_BOUNDS;
                }
            }
            if ik.is_const || ik.is_local {
                self.stmt_fact(0, &ik, &lk, &lp_none);
            }
            return;
        }
        let recv = self.len_call_receiver(b, t);
        if recv == ir::IR_NONE {
            return;
        }
        let lp = self.view_len_capture(b, recv, 0);
        if !lp.ok {
            return;
        }
        if k == ir::SBK_STR_SLICE {
            if t.args_len < 3 {
                return;
            }
            let hop = b.oper_arg((t.args_start + 2) as usize);
            if !self.is_unsigned_op(b, hop) {
                return;
            }
            let lok = self.vkey(b, iop);
            let hik = self.vkey(b, hop);
            if !check_only && t.proved != ir::CP_BOUNDS {
                let lo_le_hi = lok.is_const && hik.is_const && lok.c >= 0 && lok.c <= hik.c || self.fold_proved(
                    b,
                    &lok,
                    &hik,
                    &lp_none,
                    true,
                );
                let hi_le_len = self.fold_proved(b, &hik, &lk_none, &lp, true);
                if lo_le_hi && hi_le_len {
                    b.set_term_proved(blk, ir::CP_BOUNDS);
                    t.proved = ir::CP_BOUNDS;
                }
            }
            if lok.is_const || lok.is_local {
                self.stmt_fact(1, &lok, &hik, &lp_none);
            }
            if hik.is_const || hik.is_local {
                self.stmt_fact(1, &hik, &lk_none, &lp);
            }
            return;
        }
        let ik = self.vkey(b, iop);
        if !check_only && t.proved != ir::CP_BOUNDS && self.fold_proved(b, &ik, &lk_none, &lp, false) {
            b.set_term_proved(blk, ir::CP_BOUNDS);
            t.proved = ir::CP_BOUNDS;
        }
        if ik.is_const || ik.is_local {
            self.stmt_fact(0, &ik, &lk_none, &lp);
        }
    }

    const fn root_off(self: &mut Self, b: &ir::CoreBody, x: u32, opid: u32, ik: &fx::VKey, off: &mut i64) bool {
        if x != ir::IR_NONE {
            let mut q = self.la_dest.len();
            while q > 0 {
                q -= 1;
                if self.la_dest[q] == x {
                    *off = self.la_off[q];
                    return true;
                }
            }
        }
        let k = self.vkey_c(b, opid);
        if k.is_local && k.l == ik.l && k.v == ik.v {
            *off = k.off;
            return true;
        }
        return false;
    }

    const fn quiet_step(self: &Self, aff: bool, off: i64, root_off: i64) bool {
        return !self.traps || aff && off >= root_off && self.reach_ok(off - root_off);
    }

    const fn reach_ok(self: &Self, d: i64) bool {
        return d <= 1 || self.wsized && d < 8;
    }

    fn elem_step(self: &mut Self, b: &ir::CoreBody, pl: u32, ik: &fx::VKey) bool {
        let p = b.place(pl);
        for i in 0..p.proj_len {
            let pj = b.proj(p.proj_start + i);
            if pj.kind != ir::PJ_INDEX_OP {
                continue;
            }
            let o = b.operand(pj.data);
            let x = if o.kind == ir::OP_COPY || o.kind == ir::OP_MOVE {
                self.fx.whole_local(b, o.data)
            } else {
                ir::IR_NONE
            };
            let mut off: i64 = 0;
            if self.root_off(b, x, pj.data, ik, &mut off) && off == ik.off && pj.ty != TYPE_NONE {
                if !self.lay_used {
                    self.lay.reset();
                    self.lay_used = true;
                }
                let l = self.lay.layout(b.module, pj.ty);
                return l.ok && l.size > 0;
            }
        }
        return false;
    }

    // Scan up to 48 straight-line statements after an unproved `IN_BOUNDS(iop, lop)` to merge consecutive
    // same-length checks at non-negative constant offsets (`ik + 0 .. ik + w - 1`) into one `IN_BOUNDS_GROUP`.
    // Soundness: stops at any side effect, memory store, or write to index/length bases, and verifies wrap-free
    // reachability (`reach_ok`) before rewriting the leading check and asserting facts for all `w` offsets.
    pub(module) fn try_coalesce(
        self: &mut Self,
        b: &mut ir::CoreBody,
        bb: &ir::BasicBlock,
        si: u32,
        rid: usize,
        iop: u32,
        lop: u32,
    ) u32 {
        // Phase 1: resolve base index/length value keys and initialize bounded straight-line lookahead state.
        let ik = self.vkey(b, iop);
        if !ik.is_local {
            return 0;
        }
        let lk = self.vkey(b, lop);
        if !lk.is_const && !lk.is_local {
            return 0;
        }
        let mut lb = lenbind_none();
        if lk.is_local && lk.off == 0 {
            lb = self.len_place_of(lk.l);
        }
        self.cstamp += 1;
        self.la_dest.clear();
        self.la_off.clear();
        self.ll_dest.clear();
        self.ll_pl.clear();
        let mut maxoff = ik.off;
        let mut members: u32 = 0;
        let mut sj = si + 1;
        let ck0 = self.array_extent(b, &lk);
        self.wsized = ck0.is_const && ck0.c >= 0 && ck0.c <= CMAX;
        let scan_end = if bb.stmt_len > si + 48 {
            si + 48
        } else {
            bb.stmt_len
        };
        // Phase 2: walk following pure assignments, tracking affine index offsets and same-length reloads.
        while sj < scan_end {
            let s2 = b.stmt(bb.stmt_start + sj);
            if s2.kind == ir::ST_STORAGE_LIVE {
                sj += 1;
                continue;
            }
            if s2.kind != ir::ST_ASSIGN {
                break;
            }
            let p2 = b.place(s2.place);
            if p2.proj_len != 0 {
                break;
            }
            if p2.base == ik.l || lk.is_local && p2.base == lk.l || lb.ok && p2.base == b.place(lb.pl).base {
                break;
            }
            let rv2 = b.rvalue(s2.rvalue);
            let k2 = rv2.kind;
            let mut bind_aff = false;
            let mut bind_off: i64 = 0;
            let mut bind_len = false;
            let mut bind_pl: u32 = 0;
            if k2 == ir::RV_INTRINSIC && rv2.c == ir::IN_BOUNDS {
                if rv2.item.node == ir::CHECK_LANES {
                    break;
                }
                let iop2 = b.oper_arg(rv2.a as usize);
                let lop2 = b.oper_arg((rv2.a + 1) as usize);
                let mut off2: i64 = 0;
                let o2 = b.operand(iop2);
                let mut x = ir::IR_NONE;
                if o2.kind == ir::OP_COPY || o2.kind == ir::OP_MOVE {
                    x = self.fx.whole_local(b, o2.data);
                }
                let have2 = self.root_off(b, x, iop2, &ik, &mut off2);
                let mut same_len = false;
                let k3 = self.vkey_c(b, lop2);
                if lk.is_const {
                    same_len = k3.is_const && k3.c == lk.c;
                } else if k3.is_local && k3.l == lk.l && k3.v == lk.v && k3.off == lk.off {
                    same_len = true;
                } else if lb.ok {
                    let o3 = b.operand(lop2);
                    if o3.kind == ir::OP_COPY || o3.kind == ir::OP_MOVE {
                        let xl = self.fx.whole_local(b, o3.data);
                        if xl != ir::IR_NONE {
                            let mut q = self.ll_dest.len();
                            while q > 0 && !same_len {
                                q -= 1;
                                if self.ll_dest[q] == xl && self.fx.places_eq(b, self.ll_pl[q], lb.pl) {
                                    same_len = true;
                                }
                            }
                        }
                    }
                }
                if !have2 || !same_len || off2 < ik.off || !self.reach_ok(off2 - ik.off) {
                    break;
                }
                if off2 > maxoff {
                    maxoff = off2;
                }
                members += 1;
                bind_aff = true;
                bind_off = off2;
            } else if k2 == ir::RV_USE {
                let o2 = b.operand(rv2.a);
                if o2.kind == ir::OP_COPY || o2.kind == ir::OP_MOVE {
                    let x = self.fx.whole_local(b, o2.data);
                    if x != ir::IR_NONE {
                        bind_aff = self.root_off(b, x, rv2.a, &ik, &mut bind_off);
                        let mut q3 = self.ll_dest.len();
                        while q3 > 0 && !bind_len {
                            q3 -= 1;
                            if self.ll_dest[q3] == x {
                                bind_len = true;
                                bind_pl = self.ll_pl[q3];
                            }
                        }
                    }
                }
            } else if k2 == ir::RV_BINARY && (rv2.c == tt::TokenType::Plus as u8 || rv2.c == tt::TokenType::Minus as u8) {
                if !self.check_affine_step(b, &rv2, &ik, &mut bind_aff, &mut bind_off) {
                    break;
                }
            } else if k2 == ir::RV_BINARY && (rv2.c == tt::TokenType::LessThan as u8 || rv2.c == tt::TokenType::LessThanEqual as u8) {} else if k2 == ir::RV_INTRINSIC && rv2.c == ir::IN_BOUNDS_PROVEN {} else if k2 == ir::RV_LEN {
                if lb.ok && self.fx.places_eq(b, rv2.a, lb.pl) {
                    bind_len = true;
                    bind_pl = rv2.a;
                }
            } else if k2 == ir::RV_REF || k2 == ir::RV_ADDR || k2 == ir::RV_DISCRIMINANT {
                if !self.wsized && k2 != ir::RV_DISCRIMINANT && self.elem_step(b, rv2.a, &ik) {
                    self.wsized = true;
                }
            } else {
                break;
            }
            self.cwritten.set(p2.base as usize, self.cstamp);
            let mut q2: usize = 0;
            while q2 < self.la_dest.len() {
                if self.la_dest[q2] == p2.base {
                    self.la_dest.set(q2, ir::IR_NONE);
                }
                q2 += 1;
            }
            q2 = 0;
            while q2 < self.ll_dest.len() {
                if self.ll_dest[q2] == p2.base {
                    self.ll_dest.set(q2, ir::IR_NONE);
                }
                q2 += 1;
            }
            if bind_aff && self.la_dest.len() < 16 {
                self.la_dest.push(p2.base);
                self.la_off.push(bind_off);
            }
            if bind_len && self.ll_dest.len() < 16 {
                self.ll_dest.push(p2.base);
                self.ll_pl.push(bind_pl);
            }
            sj += 1;
        }
        // Phase 3: upgrade the leading `IN_BOUNDS` to `IN_BOUNDS_GROUP(iop, lop, w)` and seed proven offset facts.
        if members == 0 || maxoff <= ik.off {
            return 0;
        }
        let w = maxoff - ik.off + 1;
        let ut = b.rvalue(rid as u32).target;
        let start = b.push_group_ops(iop, lop, w, ut);
        let mut rv0 = b.rvalue(rid as u32);
        rv0.a = start;
        rv0.b = 3;
        rv0.c = ir::IN_BOUNDS_GROUP;
        b.set_rv(rid as u32, rv0);
        for k in 0..w {
            let mut ikk = ik;
            ikk.off = ik.off + k;
            self.fact_from_check(b, 0, ikk, lop);
        }
        return members;
    }

    const fn doomed_end(self: &Self, b: &ir::CoreBody, blk0: u32) u32 {
        let mut cur = blk0;
        for _h in 0..4 {
            let t = &b.block(cur).term;
            if t.kind != ir::TM_GOTO {
                return cur;
            }
            cur = t.t0;
        }
        return ir::IR_NONE;
    }

    const fn path_value(self: &Self, b: &ir::CoreBody, blk0: u32, opid: u32, is_rv: &mut bool) u32 {
        *is_rv = false;
        let op = b.operand(opid);
        if op.kind == ir::OP_CONST {
            return op.data;
        }
        if op.kind != ir::OP_COPY && op.kind != ir::OP_MOVE {
            return ir::IR_NONE;
        }
        let x = self.fx.whole_local(b, op.data);
        if x == ir::IR_NONE {
            return ir::IR_NONE;
        }
        let mut found = ir::IR_NONE;
        let mut cur = blk0;
        for _h in 0..4 {
            let bb = b.block(cur);
            for si in 0..bb.stmt_len {
                let s = b.stmt(bb.stmt_start + si);
                if s.kind != ir::ST_ASSIGN || self.fx.whole_local(b, s.place) != x {
                    continue;
                }
                let rv = b.rvalue(s.rvalue);
                found = ir::IR_NONE;
                *is_rv = false;
                if rv.kind == ir::RV_USE && b.operand(rv.a).kind == ir::OP_CONST {
                    found = b.operand(rv.a).data;
                } else if rv.kind == ir::RV_INTRINSIC && rv.c == ir::IN_TYPE_NAME {
                    found = s.rvalue;
                    *is_rv = true;
                }
            }
            if bb.term.kind != ir::TM_GOTO {
                break;
            }
            cur = bb.term.t0;
        }
        return found;
    }

    const fn same_panic(self: &Self, b: &ir::CoreBody, d1: u32, d2: u32) bool {
        let e1 = self.doomed_end(b, d1);
        let e2 = self.doomed_end(b, d2);
        if e1 == ir::IR_NONE || e2 == ir::IR_NONE {
            return false;
        }
        let t1 = b.block(e1).term;
        let t2 = b.block(e2).term;
        if t1.kind == ir::TM_UNREACHABLE && t2.kind == ir::TM_UNREACHABLE {
            return true;
        }
        if t1.kind != ir::TM_CALL || t2.kind != ir::TM_CALL || t1.callee.module != t2.callee.module || t1.callee.node != t2.callee.node || t1.args_len != t2.args_len {
            return false;
        }
        for k in 0..t1.args_len {
            let mut r1 = false;
            let mut r2 = false;
            let c1 = self.path_value(b, d1, b.oper_arg((t1.args_start + k) as usize), &mut r1);
            let c2 = self.path_value(b, d2, b.oper_arg((t2.args_start + k) as usize), &mut r2);
            if c1 == ir::IR_NONE || c2 == ir::IR_NONE || r1 != r2 {
                return false;
            }
            if r1 {
                if b.rvalue(c1).b != b.rvalue(c2).b {
                    return false;
                }
                continue;
            }
            let x = b.constant(c1);
            let y = b.constant(c2);
            if x.kind != y.kind || x.ty != y.ty || x.val != y.val {
                return false;
            }
            if x.kind == ir::CK_STR {
                if self.const_text(b, &x) != self.const_text(b, &y) {
                    return false;
                }
            } else if x.kind != ir::CK_INT && x.kind != ir::CK_BOOL && (x.raw.start != y.raw.start || x.raw.end != y.raw.end || x.item.module != y.item.module || x.item.node != y.item.node) {
                return false;
            }
        }
        return true;
    }

    const fn const_text(self: &Self, b: &ir::CoreBody, c: &ir::Constant) str {
        let m = pick(c.item.node != NODE_NONE, c.item.module, b.module);
        let src = self.fx.p().modules.at(m as usize).source.as_str();
        if c.raw.end < c.raw.start || c.raw.end as usize > src.len() {
            return "";
        }
        return src.slice(c.raw.start as usize, c.raw.end as usize);
    }

    const fn lp_base(self: &Self, b: &ir::CoreBody, lb: &LenBind) u32 {
        if (lb.pl & fx::SYNTH_PL) != 0 {
            return lb.pl & ~fx::SYNTH_PL;
        }
        return b.place(lb.pl).base;
    }

    const fn def_in(self: &Self, b: &ir::CoreBody, blk: u32, l: u32) u32 {
        let bb = b.block(blk);
        let mut si = bb.stmt_len;
        while si > 0 {
            si -= 1;
            let s = b.stmt(bb.stmt_start + si);
            if s.kind == ir::ST_ASSIGN && self.fx.whole_local(b, s.place) == l {
                return bb.stmt_start + si;
            }
        }
        return ir::IR_NONE;
    }

    const fn guard_shape(
        self: &Self,
        b: &ir::CoreBody,
        blk: u32,
        sid: u32,
        iop: &mut u32,
        lop: &mut u32,
        surv: &mut u32,
        doom: &mut u32,
        len_b: &mut bool,
    ) bool {
        let t = b.block(blk).term;
        let tt9 = (b.switch_pair(t.sw_start as usize) & 0xFFFFFFFFu64) as u32;
        let rv = b.rvalue(b.stmt(sid).rvalue);
        if rv.kind != ir::RV_BINARY {
            return false;
        }
        let swap = rv.c == tt::TokenType::GreaterThan as u8 || rv.c == tt::TokenType::GreaterThanEqual as u8;
        let le = rv.c == tt::TokenType::LessThanEqual as u8 || rv.c == tt::TokenType::GreaterThanEqual as u8;
        if !swap && !le && rv.c != tt::TokenType::LessThan as u8 {
            return false;
        }
        let ca = pick(swap, rv.b, rv.a);
        let cb = pick(swap, rv.a, rv.b);
        let d_false = self.doomed_panic(t.t0);
        let d_true = self.doomed_panic(tt9);
        if d_false && !d_true && !le {
            *iop = ca;
            *lop = cb;
            *surv = tt9;
            *doom = t.t0;
            *len_b = true;
            return true;
        }
        if d_true && !d_false && le {
            *iop = cb;
            *lop = ca;
            *surv = t.t0;
            *doom = tt9;
            *len_b = false;
            return true;
        }
        return false;
    }

    fn local_reads(self: &mut Self, b: &ir::CoreBody, l: u32) u32 {
        if self.reads.len() == 0 {
            self.reads.resize_default(b.locals_len());
            for i in 0..b.operands_len() {
                let op = b.operand(i as u32);
                if op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE {
                    let x = b.place(op.data).base as usize;
                    self.reads.set(x, self.reads[x] + 1);
                }
            }
        }
        return self.reads[l as usize];
    }

    const fn in_place_read(self: &Self, b: &ir::CoreBody, opid: u32) u32 {
        let op = b.operand(opid);
        if (op.kind == ir::OP_COPY || op.kind == ir::OP_MOVE) && b.place(op.data).proj_len != 0 {
            return op.data;
        }
        return ir::IR_NONE;
    }

    fn widen_step(self: &mut Self, b: &ir::CoreBody, s2: &ir::Statement, ik: &fx::VKey, lk: &fx::VKey, pr: &[u32; 3]) bool {
        if s2.kind == ir::ST_STORAGE_LIVE {
            return true;
        }
        let kept = |l: u32| l != ik.l && !(lk.is_local && l == lk.l) && l != pr[0] && l != pr[1] && l != pr[2];
        if s2.kind == ir::ST_STORAGE_DEAD {
            return kept(s2.a);
        }
        if s2.kind != ir::ST_ASSIGN {
            return false;
        }
        let p2 = b.place(s2.place);
        if p2.proj_len != 0 || !kept(p2.base) {
            return false;
        }
        let rv2 = b.rvalue(s2.rvalue);
        let k2 = rv2.kind;
        let mut bind_aff = false;
        let mut bind_off: i64 = 0;
        let mut bind_pl = ir::IR_NONE;
        let mut bind_rf = ir::IR_NONE;
        if k2 == ir::RV_USE {
            let o2 = b.operand(rv2.a);
            if o2.kind == ir::OP_COPY || o2.kind == ir::OP_MOVE {
                let x = self.fx.whole_local(b, o2.data);
                if x != ir::IR_NONE {
                    bind_aff = self.root_off(b, x, rv2.a, ik, &mut bind_off);
                    bind_pl = self.window_copy(&self.ll_dest, &self.ll_pl, x);
                    bind_rf = self.window_copy(&self.rf_dest, &self.rf_pl, x);
                } else {
                    bind_pl = o2.data;
                    if !self.wsized && self.elem_step(b, o2.data, ik) {
                        self.wsized = true;
                    }
                }
            }
        } else if k2 == ir::RV_REF {
            bind_rf = rv2.a;
            if !self.wsized && self.elem_step(b, rv2.a, ik) {
                self.wsized = true;
            }
        } else if k2 == ir::RV_BINARY && (rv2.c == tt::TokenType::Plus as u8 || rv2.c == tt::TokenType::Minus as u8) {
            if !self.check_affine_step(b, &rv2, ik, &mut bind_aff, &mut bind_off) {
                return false;
            }
        } else if k2 == ir::RV_BINARY && (rv2.c == tt::TokenType::LessThan as u8 || rv2.c == tt::TokenType::LessThanEqual as u8 || rv2.c == tt::TokenType::GreaterThan as u8 || rv2.c == tt::TokenType::GreaterThanEqual as u8) {} else if k2 == ir::RV_INTRINSIC && (rv2.c == ir::IN_BOUNDS_PROVEN || rv2.c == ir::IN_BOUNDS_GROUP_PROVEN || rv2.c == ir::IN_GROUP_FITS) {} else if k2 != ir::RV_ADDR && k2 != ir::RV_LEN && k2 != ir::RV_DISCRIMINANT {
            return false;
        }
        self.cwritten.set(p2.base as usize, self.cstamp);
        for q in 0..self.la_dest.len() {
            if self.la_dest[q] == p2.base {
                self.la_dest.set(q, ir::IR_NONE);
            }
        }
        for q in 0..self.ll_dest.len() {
            if self.ll_dest[q] == p2.base {
                self.ll_dest.set(q, ir::IR_NONE);
            }
        }
        for q in 0..self.rf_dest.len() {
            if self.rf_dest[q] == p2.base {
                self.rf_dest.set(q, ir::IR_NONE);
            }
        }
        if bind_aff && self.la_dest.len() < 16 {
            self.la_dest.push(p2.base);
            self.la_off.push(bind_off);
        }
        if bind_pl != ir::IR_NONE && self.ll_dest.len() < 16 {
            self.ll_dest.push(p2.base);
            self.ll_pl.push(bind_pl);
        }
        if bind_rf != ir::IR_NONE && self.rf_dest.len() < 16 {
            self.rf_dest.push(p2.base);
            self.rf_pl.push(bind_rf);
        }
        return true;
    }

    const fn check_affine_step(
        self: &mut Self,
        b: &ir::CoreBody,
        rv2: &ir::Rvalue,
        ik: &fx::VKey,
        bind_aff: &mut bool,
        bind_off: &mut i64,
    ) bool {
        let ka = self.vkey_c(b, rv2.a);
        let kb = self.vkey_c(b, rv2.b);
        let ao = b.operand(rv2.a);
        let bo = b.operand(rv2.b);
        let mut basex = ir::IR_NONE;
        let mut ck: i64 = 0;
        let mut side = rv2.a;
        if (ao.kind == ir::OP_COPY || ao.kind == ir::OP_MOVE) && kb.is_const {
            basex = self.fx.whole_local(b, ao.data);
            ck = pick(rv2.c == tt::TokenType::Plus as u8, kb.c, 0 - kb.c);
        } else if ka.is_const && rv2.c == tt::TokenType::Plus as u8 && (bo.kind == ir::OP_COPY || bo.kind == ir::OP_MOVE) {
            basex = self.fx.whole_local(b, bo.data);
            ck = ka.c;
            side = rv2.b;
        }
        let mut baseoff: i64 = 0;
        if basex != ir::IR_NONE && self.root_off(b, basex, side, ik, &mut baseoff) {
            *bind_aff = true;
            *bind_off = baseoff + ck;
        }
        return self.quiet_step(*bind_aff, *bind_off, ik.off);
    }

    const fn window_copy(self: &Self, dest: &Vector<u32>, pl: &Vector<u32>, x: u32) u32 {
        let mut q = dest.len();
        while q > 0 {
            q -= 1;
            if dest[q] == x {
                return pl[q];
            }
        }
        return ir::IR_NONE;
    }

    const fn read_root(self: &Self, b: &ir::CoreBody, pl: u32, skip: &mut u32) u32 {
        *skip = 0;
        let p = b.place(pl);
        if p.proj_len == 0 || b.proj(p.proj_start).kind != ir::PJ_DEREF {
            return ir::IR_NONE;
        }
        *skip = 1;
        let q = self.window_copy(&self.rf_dest, &self.rf_pl, p.base);
        if q != ir::IR_NONE {
            return q;
        }
        let rl = self.fx.copy_root(p.base);
        let rb = *self.fx.refof.at(rl as usize);
        if self.cwritten[p.base as usize] != self.cstamp && self.cwritten[rl as usize] != self.cstamp && rb.ok && rb.my_v == self.fx.ver(
            rl,
        ) && (rb.pl & fx::SYNTH_PL) == 0 {
            return rb.pl;
        }
        *skip = 0;
        return ir::IR_NONE;
    }

    const fn read_proj(self: &Self, b: &ir::CoreBody, root: u32, pl: u32, skip: u32, i: u32) ir::Projection {
        let n0 = if root == ir::IR_NONE {
            0u32
        } else {
            b.place(root).proj_len
        };
        if i < n0 {
            return b.proj(b.place(root).proj_start + i);
        }
        return b.proj(b.place(pl).proj_start + skip + i - n0);
    }

    const fn root_len(self: &Self, b: &ir::CoreBody, r: u32) u32 {
        if r == ir::IR_NONE {
            return 0;
        }
        return b.place(r).proj_len;
    }

    const fn same_read(self: &Self, b: &ir::CoreBody, p1: u32, p2: u32) bool {
        let mut s1: u32 = 0;
        let mut s2: u32 = 0;
        let r1 = self.read_root(b, p1, &mut s1);
        let r2 = self.read_root(b, p2, &mut s2);
        let base1 = b.place(pick(r1 == ir::IR_NONE, p1, r1)).base;
        let base2 = b.place(pick(r2 == ir::IR_NONE, p2, r2)).base;
        let n1 = self.root_len(b, r1) + b.place(p1).proj_len - s1;
        let n2 = self.root_len(b, r2) + b.place(p2).proj_len - s2;
        if base1 != base2 || n1 != n2 {
            return false;
        }
        for i in 0..n1 {
            let x = self.read_proj(b, r1, p1, s1, i);
            let y = self.read_proj(b, r2, p2, s2, i);
            if x.kind != y.kind || x.kind == ir::PJ_INDEX_OP || x.data != y.data || x.sub != y.sub {
                return false;
            }
        }
        return true;
    }

    const fn read_bases(self: &Self, b: &ir::CoreBody, pl: u32, pr: &mut [u32; 3]) {
        let mut sk: u32 = 0;
        let r = self.read_root(b, pl, &mut sk);
        pr[0] = b.place(pl).base;
        pr[1] = if r == ir::IR_NONE {
            ir::IR_NONE
        } else {
            b.place(r).base
        };
    }

    const fn window_read(self: &Self, b: &ir::CoreBody, lop: u32) u32 {
        let r = self.in_place_read(b, lop);
        if r != ir::IR_NONE {
            return r;
        }
        let o = b.operand(lop);
        if o.kind != ir::OP_COPY && o.kind != ir::OP_MOVE {
            return ir::IR_NONE;
        }
        let x = self.fx.whole_local(b, o.data);
        if x == ir::IR_NONE {
            return ir::IR_NONE;
        }
        return self.window_copy(&self.ll_dest, &self.ll_pl, x);
    }

    fn block_read(self: &Self, b: &ir::CoreBody, blk: u32, l: u32) u32 {
        let mut chain: [u32; 4] = [[0] = ir::IR_NONE];
        let mut nc: usize = 0;
        let mut cur = blk;
        let mut x = l;
        for _h in 0..8 {
            let sid = self.def_in(b, cur, x);
            if sid == ir::IR_NONE {
                if nc == 4 || self.fx.npred[cur as usize] != 1 {
                    return ir::IR_NONE;
                }
                let pb = self.fx.plist[self.fx.pstart[cur as usize] as usize];
                let pt = b.block(pb).term;
                if pt.kind != ir::TM_GOTO || pt.t0 != cur {
                    return ir::IR_NONE;
                }
                chain[nc] = cur;
                nc += 1;
                cur = pb;
                continue;
            }
            let rv = b.rvalue(b.stmt(sid).rvalue);
            if rv.kind != ir::RV_USE {
                return ir::IR_NONE;
            }
            let pl = self.in_place_read(b, rv.a);
            if pl == ir::IR_NONE {
                let o = b.operand(rv.a);
                if o.kind != ir::OP_COPY && o.kind != ir::OP_MOVE {
                    return ir::IR_NONE;
                }
                x = self.fx.whole_local(b, o.data);
                if x == ir::IR_NONE {
                    return ir::IR_NONE;
                }
                continue;
            }
            let mut pr: [u32; 3] = [[0] = ir::IR_NONE];
            self.read_bases(b, pl, &mut pr);
            let bb = b.block(cur);
            if !self.no_write_since(b, sid + 1, bb.stmt_start + bb.stmt_len, &pr) {
                return ir::IR_NONE;
            }
            for c in 0..nc {
                let cb = b.block(chain[c]);
                if !self.no_write_since(b, cb.stmt_start, cb.stmt_start + cb.stmt_len, &pr) {
                    return ir::IR_NONE;
                }
            }
            return pl;
        }
        return ir::IR_NONE;
    }

    const fn no_write_since(self: &Self, b: &ir::CoreBody, lo: u32, hi: u32, pr: &[u32; 3]) bool {
        for k in lo..hi {
            let s = b.stmt(k);
            if s.kind != ir::ST_ASSIGN {
                continue;
            }
            let wp = b.place(s.place);
            if wp.proj_len != 0 || wp.base == pr[0] || wp.base == pr[1] {
                return false;
            }
        }
        return true;
    }

    pub(module) fn try_widen(self: &mut Self, b: &mut ir::CoreBody, blk: u32, cl: u32, cb: &CmpBind) u32 {
        let sid = self.def_in(b, blk, cl);
        if sid == ir::IR_NONE || self.local_reads(b, cl) != 1 {
            return 0;
        }
        let mut iop = ir::IR_NONE;
        let mut lop = ir::IR_NONE;
        let mut surv = ir::IR_NONE;
        let mut doom = ir::IR_NONE;
        let mut len_b = false;
        if !self.guard_shape(b, blk, sid, &mut iop, &mut lop, &mut surv, &mut doom, &mut len_b) {
            return 0;
        }
        let ik = pick(len_b, cb.a, cb.b);
        let lk = pick(len_b, cb.b, cb.a);
        self.cstamp += 1;
        self.la_dest.clear();
        self.la_off.clear();
        self.ll_dest.clear();
        self.ll_pl.clear();
        self.rf_dest.clear();
        self.rf_pl.clear();
        let mut lread = self.in_place_read(b, lop);
        let lo = b.operand(lop);
        if lread == ir::IR_NONE && (lo.kind == ir::OP_COPY || lo.kind == ir::OP_MOVE) && self.fx.whole_local(b, lo.data) != ir::IR_NONE {
            lread = self.block_read(b, blk, self.fx.whole_local(b, lo.data));
        }
        if !ik.is_local || !lk.is_const && !lk.is_local && lread == ir::IR_NONE {
            return 0;
        }
        let lb = pick(len_b, cb.b_lp, cb.a_lp);
        let mut pr: [u32; 3] = [[0] = ir::IR_NONE];
        if lread != ir::IR_NONE {
            self.read_bases(b, lread, &mut pr);
        }
        if lb.ok {
            pr[2] = self.lp_base(b, &lb);
        }
        let mut maxoff = ik.off;
        let mut members: u32 = 0;
        let mut cur = surv;
        self.wsized = false;
        let mut nst: u32 = 0;
        for _h in 0..16 {
            if cur == blk || self.fx.npred[cur as usize] != 1 {
                break;
            }
            let bb = b.block(cur);
            let mut clean = true;
            for si in 0..bb.stmt_len {
                nst += 1;
                let s2 = b.stmt(bb.stmt_start + si);
                if nst > 64 || !self.widen_step(b, &s2, &ik, &lk, &pr) {
                    clean = false;
                    break;
                }
            }
            if !clean {
                break;
            }
            let t2 = bb.term;
            if t2.kind == ir::TM_GOTO {
                cur = t2.t0;
                continue;
            }
            if t2.kind != ir::TM_SWITCH || t2.sw_len != 1 || t2.a == ir::IR_NONE || b.switch_pair(t2.sw_start as usize) >> 32 != 1 {
                break;
            }
            let o2 = b.operand(t2.a);
            if o2.kind != ir::OP_COPY && o2.kind != ir::OP_MOVE {
                break;
            }
            let c2 = self.fx.whole_local(b, o2.data);
            let sid2 = if c2 == ir::IR_NONE {
                ir::IR_NONE
            } else {
                self.def_in(b, cur, c2)
            };
            let mut iop2 = ir::IR_NONE;
            let mut lop2 = ir::IR_NONE;
            let mut surv2 = ir::IR_NONE;
            let mut doom2 = ir::IR_NONE;
            let mut len_b2 = false;
            if sid2 == ir::IR_NONE || !self.guard_shape(
                b,
                cur,
                sid2,
                &mut iop2,
                &mut lop2,
                &mut surv2,
                &mut doom2,
                &mut len_b2,
            ) || !self.same_panic(b, doom, doom2) {
                break;
            }
            let mut off2: i64 = 0;
            let o3 = b.operand(iop2);
            let mut x = ir::IR_NONE;
            if o3.kind == ir::OP_COPY || o3.kind == ir::OP_MOVE {
                x = self.fx.whole_local(b, o3.data);
            }
            if !self.root_off(b, x, iop2, &ik, &mut off2) || off2 < ik.off || !self.reach_ok(off2 - ik.off) {
                break;
            }
            let k3 = self.vkey_c(b, lop2);
            let lread2 = self.window_read(b, lop2);
            let same_len = lk.is_const && k3.is_const && k3.c == lk.c || lk.is_local && k3.is_local && k3.l == lk.l && k3.v == lk.v && k3.off == lk.off || lread != ir::IR_NONE && lread2 != ir::IR_NONE && self.same_read(
                b,
                lread,
                lread2,
            );
            if !same_len {
                break;
            }
            if off2 > maxoff {
                maxoff = off2;
            }
            members += 1;
            cur = surv2;
        }
        if members == 0 || maxoff <= ik.off {
            return 0;
        }
        let w = maxoff - ik.off + 1;
        let start = b.push_group_ops(iop, lop, w, Ast::builtin(BuiltinType::BT_USIZE));
        let rid = b.stmt(sid).rvalue as usize;
        let tgt = b.rvalue(rid as u32).target;
        b.set_rv(rid as u32, ir::rv(ir::RV_INTRINSIC, start, 3, ir::IN_GROUP_FITS, tgt));
        let mut t = b.block(blk).term;
        t.t0 = doom;
        b.set_switch_pair(t.sw_start as usize, 1u64 << 32 | surv as u64);
        b.set_term(blk, t);
        self.cmpof.set(
            cl as usize,
            CmpBind {
                a: ik,
                b: lk,
                a_lp: lenbind_none(),
                b_lp: lb,
                le: false,
                my_v: cb.my_v,
                ok: true,
                w: w,
                ao: ir::IR_NONE,
                bo: ir::IR_NONE,
            },
        );
        return members;
    }
    pub(module) fn phi_facts(self: &mut Self, b: &ir::CoreBody, j: u32, d: u32) {
        let t = b.block(d).term;
        let tt9 = bool_target(b, &t, true);
        let ft9 = bool_target(b, &t, false);
        if self.fx.fwd[j as usize] != 2 || self.fx.npred[j as usize] != 2 || tt9 == ir::IR_NONE || ft9 == ir::IR_NONE {
            return;
        }
        let ck = self.vkey(b, t.a);
        if !ck.is_local || ck.off != 0 {
            return;
        }
        let cb = *self.cmpof.at(ck.l as usize);
        if !cb.ok || cb.my_v != ck.v || cb.w != 0 || !cb.a.is_local || !cb.b.is_local {
            return;
        }
        let p0 = self.fx.plist[self.fx.pstart[j as usize] as usize];
        let p1 = self.fx.plist[self.fx.pstart[j as usize] as usize + 1];
        let pt = pick(self.side_of(p0, tt9), p0, p1);
        let pf = pick(pt == p0, p1, p0);
        if !self.side_of(pt, tt9) || !self.side_of(pf, ft9) {
            return;
        }
        let mut x = pt;
        for _g in 0..SIDE_MAX {
            let bt = b.block(x);
            for si in 0..bt.stmt_len {
                let s9 = b.stmt(bt.stmt_start + si);
                if s9.kind == ir::ST_ASSIGN {
                    self.phi_local(&cb, pt, pf, self.fx.whole_local(b, s9.place));
                }
            }
            if x == tt9 {
                break;
            }
            x = self.fx.plist[self.fx.pstart[x as usize] as usize];
        }
    }

    fn phi_local(self: &mut Self, cb: &CmpBind, pt: u32, pf: u32, l: u32) {
        if l == ir::IR_NONE {
            return;
        }
        let kt = self.side_copy(pt, l);
        let kf = self.side_copy(pf, l);
        if !kt.is_local || !kf.is_local {
            return;
        }
        let lj = fx::VKey { is_const: false, c: 0, is_local: true, l: l, v: self.fx.ver(l), off: 0 };
        if same_key(&kt, &cb.a) && same_key(&kf, &cb.b) {
            self.stmt_fact(1, &lj, &cb.a, &cb.a_lp);
            self.stmt_fact(1, &lj, &cb.b, &cb.b_lp);
        } else if same_key(&kt, &cb.b) && same_key(&kf, &cb.a) {
            let nlp = lenbind_none();
            self.stmt_fact(1, &cb.a, &lj, &nlp);
            self.stmt_fact(1, &cb.b, &lj, &nlp);
        }
    }

    pub(module) fn window_fact(self: &Self, b: &ir::CoreBody, xo: u32, yo: u32, strict: &mut bool, out_lp: &mut LenBind) fx::VKey {
        *strict = false;
        *out_lp = lenbind_none();
        let nf = self.facts.len();
        if nf == 0 {
            return fx::vkey_none();
        }
        let mut best_a = fx::vkey_none();
        let mut best_lp = lenbind_none();
        for side in 0..2u32 {
            let xk = self.vkey(
                b,
                if side == 0 {
                    xo
                } else {
                    yo
                },
            );
            let yk = self.vkey(
                b,
                if side == 0 {
                    yo
                } else {
                    xo
                },
            );
            if !xk.is_local || !yk.is_local || xk.off != 0 {
                continue;
            }
            let yb = if yk.off == 0 {
                *self.diffof.at(yk.l as usize)
            } else {
                DiffBind { a: fx::vkey_none(), b: fx::vkey_none(), my_v: 0, ok: false }
            };
            let yb_ok = yb.ok && yb.my_v == yk.v && yb.b.is_local && yb.b.off == 0;
            let mut has_yoff = false;
            for i in 0..nf {
                let f = *self.facts.at(i);
                if !f.iconst && f.il == yk.l && f.iv == yk.v && f.ioff > 0 && f.ioff <= 64 && f.ln_off == 0 && (f.ln_ok || f.lp_ok) {
                    has_yoff = true;
                }
                if f.iconst || f.il != xk.l || f.iv != xk.v || f.ioff != 0 || !f.ln_ok {
                    continue;
                }
                let is_strict = f.kind == 0 && f.ln_off == 0;
                if !is_strict && !(f.kind == 1 && f.ln_off == 0 || f.kind == 0 && f.ln_off == 1) {
                    continue;
                }
                let db = *self.diffof.at(f.ln_l as usize);
                if db.ok && db.my_v == f.ln_v && same_key(&db.b, &yk) {
                    let alp = if db.a.off == 0 && self.fx.ver(db.a.l) == db.a.v {
                        self.len_place_of(db.a.l)
                    } else {
                        lenbind_none()
                    };
                    if self.traps || self.fold_proved(b, &db.b, &db.a, &alp, true) {
                        if is_strict {
                            *strict = true;
                            *out_lp = alp;
                            return db.a;
                        }
                        if !best_a.is_local && !best_lp.ok {
                            best_a = db.a;
                            best_lp = alp;
                        }
                    }
                }
                if yb_ok && yb.b.l == f.ln_l && yb.b.v == f.ln_v {
                    let alp = if yb.a.off == 0 && self.fx.ver(yb.a.l) == yb.a.v {
                        self.len_place_of(yb.a.l)
                    } else {
                        lenbind_none()
                    };
                    if self.traps || self.fold_proved(b, &yb.b, &yb.a, &alp, true) {
                        if is_strict {
                            *strict = true;
                            *out_lp = alp;
                            return yb.a;
                        }
                        if !best_a.is_local && !best_lp.ok {
                            best_a = yb.a;
                            best_lp = alp;
                        }
                    }
                }
            }
            if has_yoff && yk.off == 0 && self.uns_ty(b, b.local(xk.l).ty) && self.uns_ty(b, b.local(yk.l).ty) {
                let m = self.const_hi(b, xk.l, xk.v, 0, 1);
                if m >= 0 && m <= 63 {
                    for i in 0..nf {
                        let f = *self.facts.at(i);
                        if f.iconst || f.il != yk.l || f.iv != yk.v || f.ioff <= 0 || f.ioff > 64 || f.ln_off != 0 || !f.ln_ok && !f.lp_ok {
                            continue;
                        }
                        let is_strict = f.kind == 1 && f.ioff > m || f.kind == 0 && f.ioff >= m;
                        if !is_strict && !(f.kind == 1 && f.ioff == m) {
                            continue;
                        }
                        if !self.sum_ok(b, yk.l, yk.v, f.ioff) {
                            continue;
                        }
                        let lp = if f.lp_ok {
                            fact_lp(&f)
                        } else if f.ln_ok && self.fx.ver(f.ln_l) == f.ln_v {
                            self.len_place_of(f.ln_l)
                        } else {
                            lenbind_none()
                        };
                        let ka = if f.ln_ok {
                            fx::VKey { is_const: false, c: 0, is_local: true, l: f.ln_l, v: f.ln_v, off: 0 }
                        } else {
                            fx::vkey_none()
                        };
                        if is_strict {
                            *strict = true;
                            *out_lp = lp;
                            return ka;
                        }
                        if !best_a.is_local && !best_lp.ok {
                            best_a = ka;
                            best_lp = lp;
                        }
                    }
                }
            }
        }
        *out_lp = best_lp;
        return best_a;
    }

    pub(module) fn mid_shape(
        self: &Self,
        b: &ir::CoreBody,
        s0: u32,
        sid: u32,
        rv: &ir::Rvalue,
        lo: &mut u32,
        x: &mut u32,
        sym: &mut bool,
    ) bool {
        if rv.kind != ir::RV_BINARY || !self.uns_ty(b, rv.target) {
            return false;
        }
        let mut first = ir::IR_NONE;
        if fx::norm_op(rv.c) == tt::TokenType::Plus as u8 {
            for side in 0..2u32 {
                let a = self.op_local(
                    b,
                    if side == 0 {
                        rv.a
                    } else {
                        rv.b
                    },
                );
                let qs = self.part_def(
                    b,
                    self.op_local(
                        b,
                        if side == 0 {
                            rv.b
                        } else {
                            rv.a
                        },
                    ),
                    s0,
                    sid,
                );
                if a == ir::IR_NONE || qs == ir::IR_NONE {
                    continue;
                }
                let qrv = b.rvalue(b.stmt(qs).rvalue);
                let ds = if self.halves(b, &qrv) {
                    self.part_def(b, self.op_local(b, qrv.a), s0, qs)
                } else {
                    ir::IR_NONE
                };
                if ds == ir::IR_NONE {
                    continue;
                }
                let drv = b.rvalue(b.stmt(ds).rvalue);
                if drv.kind == ir::RV_BINARY && fx::norm_op(drv.c) == tt::TokenType::Minus as u8 && self.op_local(
                    b,
                    drv.b,
                ) == a {
                    *lo = a;
                    *x = self.op_local(b, drv.a);
                    *sym = false;
                    first = ds;
                    break;
                }
            }
        } else if self.halves(b, rv) {
            let ss = self.part_def(b, self.op_local(b, rv.a), s0, sid);
            if ss != ir::IR_NONE {
                let srv = b.rvalue(b.stmt(ss).rvalue);
                if srv.kind == ir::RV_BINARY && fx::norm_op(srv.c) == tt::TokenType::Plus as u8 {
                    *lo = self.op_local(b, srv.a);
                    *x = self.op_local(b, srv.b);
                    *sym = true;
                    first = ss;
                }
            }
        }
        if first == ir::IR_NONE || *lo == ir::IR_NONE || *x == ir::IR_NONE || *lo == *x || self.fx.exposed[(*lo) as usize] || self.fx.exposed[(*x) as usize] || !self.uns_ty(
            b,
            b.local(*lo).ty,
        ) || !self.uns_ty(b, b.local(*x).ty) {
            return false;
        }
        for k in first..sid {
            let s9 = b.stmt(k);
            let w = if s9.kind == ir::ST_ASSIGN {
                b.place(s9.place).base
            } else {
                s9.a
            };
            if w == *lo || w == *x {
                return false;
            }
        }
        return true;
    }

    const fn halves(self: &Self, b: &ir::CoreBody, rv: &ir::Rvalue) bool {
        if rv.kind != ir::RV_BINARY {
            return false;
        }
        let op = fx::norm_op(rv.c);
        let c = b.operand(rv.b);
        if c.kind != ir::OP_CONST || b.constant(c.data).kind != ir::CK_INT {
            return false;
        }
        let v = b.constant(c.data).val;
        return op == tt::TokenType::Slash as u8 && v >= 2 || op == tt::TokenType::RightShift as u8 && v >= 1 && v < 64;
    }

    const fn part_def(self: &Self, b: &ir::CoreBody, l: u32, s0: u32, before: u32) u32 {
        if l == ir::IR_NONE || l as usize >= self.fx.def1.len() {
            return ir::IR_NONE;
        }
        let d = self.fx.def1[l as usize];
        if d == ir::IR_NONE || d < s0 || d >= before || b.stmt(d).kind != ir::ST_ASSIGN {
            return ir::IR_NONE;
        }
        return d;
    }

    fn mid_try(self: &mut Self, b: &ir::CoreBody, e: u32, stay: u32, rel: u8, cs: u32, io: u32, yo: u32) {
        let x = self.op_local(b, io);
        let lo = self.op_local(b, yo);
        let st = self.iv_stamp;
        if x == ir::IR_NONE || lo == ir::IR_NONE || self.ivs.len() >= IV_MAX || self.ivw_s[x as usize] != st || self.ivw_n[x as usize] != 1 || rel != tt::TokenType::GreaterThan as u8 && rel != tt::TokenType::GreaterThanEqual as u8 {
            return;
        }
        let eb = b.block(e);
        if cs < eb.stmt_start || cs >= eb.stmt_start + eb.stmt_len {
            return;
        }
        let ws = self.ivw_i[x as usize];
        let wb = self.ivw_b[x as usize];
        let wrv = b.rvalue(b.stmt(ws).rvalue);
        let m = if wrv.kind == ir::RV_USE {
            self.op_local(b, wrv.a)
        } else {
            ir::IR_NONE
        };
        if m == ir::IR_NONE || m as usize >= self.fx.def1.len() || self.fx.def1[m as usize] == ir::IR_NONE {
            return;
        }
        let ms = self.fx.def1[m as usize];
        let mut mb = ir::IR_NONE;
        for q in 0..self.fx.lblocks.len() {
            let y = self.fx.lblocks[q];
            let yb = b.block(y);
            if ms >= yb.stmt_start && ms < yb.stmt_start + yb.stmt_len {
                mb = y;
                break;
            }
        }
        if mb == ir::IR_NONE || self.ivin[mb as usize] == st || self.ivin[wb as usize] == st || !self.fx.dominates(
            stay,
            mb,
        ) || !(mb != wb && self.fx.dominates(mb, wb) || mb == wb && ms < ws) {
            return;
        }
        if self.ivw_s[lo as usize] == st && (self.ivw_n[lo as usize] != 1 || self.ivw_b[lo as usize] == mb || !self.fx.dominates(
            mb,
            self.ivw_b[lo as usize],
        )) {
            return;
        }
        let mut l2 = ir::IR_NONE;
        let mut x2 = ir::IR_NONE;
        let mut sym = false;
        let mrv = b.rvalue(b.stmt(ms).rvalue);
        if !self.mid_shape(b, b.block(mb).stmt_start, ms, &mrv, &mut l2, &mut x2, &mut sym) || !(l2 == lo && x2 == x || sym && l2 == x && x2 == lo) {
            return;
        }
        let ek = self.vkey(b, io);
        self.ivs.push(
            IvCand {
                yk: fx::vkey_none(),
                ek: ek,
                ylp: lenbind_none(),
                yop: ir::IR_NONE,
                l: x,
                step: -1,
                after: false,
                up: false,
            },
        );
    }

    const fn side_of(self: &Self, p: u32, s: u32) bool {
        let mut x = p;
        for _g in 0..SIDE_MAX {
            if x == s {
                return true;
            }
            if self.fx.npred[x as usize] != 1 {
                return false;
            }
            x = self.fx.plist[self.fx.pstart[x as usize] as usize];
        }
        return x == s;
    }

    const fn side_copy(self: &Self, p: u32, l: u32) fx::VKey {
        let mut x = p;
        for _g in 0..SIDE_MAX {
            if self.cp1b[l as usize] == x {
                return self.cp1[l as usize];
            }
            if self.cp2b[l as usize] == x {
                return self.cp2[l as usize];
            }
            if self.fx.npred[x as usize] != 1 {
                break;
            }
            x = self.fx.plist[self.fx.pstart[x as usize] as usize];
        }
        return fx::vkey_none();
    }

    pub(module) fn iv_scan(self: &mut Self, b: &mut ir::CoreBody, h: u32) {
        self.ivs.clear();
        self.ivb.clear();
        self.ivm_list.clear();
        let nlb = self.fx.lblocks.len();
        if self.no_iv || nlb > IV_BLOCKS_MAX {
            return;
        }
        self.fx.build_doms(b);
        if !self.fx.dom_ok {
            return;
        }
        self.iv_stamp += 1;
        let st = self.iv_stamp;
        for q in 0..nlb {
            let x = self.fx.lblocks[q];
            let bb = b.block(x);
            for si in 0..bb.stmt_len {
                let s9 = b.stmt(bb.stmt_start + si);
                if s9.kind == ir::ST_ASSIGN {
                    self.iv_write(b, s9.place, 1, x, bb.stmt_start + si);
                    self.iv_bound_write(b, s9.place, s9.rvalue);
                }
            }
            if bb.term.kind == ir::TM_CALL {
                for k in 0..bb.term.dests_len {
                    self.iv_write(b, b.dest_arg((bb.term.dests_start + k) as usize), 2, x, 0);
                }
            }
        }
        for k in 0..self.fx.backs.len() {
            let e9 = self.fx.backs[k];
            let g = (e9 & 0xFFFFFFFFu64) as u32;
            if g == h || self.fx.lmark[g as usize] != self.fx.lstamp {
                continue;
            }
            self.ivin.set(g as usize, st);
            self.fx.dstk.clear();
            self.fx.dstk.push((e9 >> 32) as u32);
            for _s in 0..nlb {
                if self.fx.dstk.len() == 0 {
                    break;
                }
                let x = self.fx.dstk.pop().unwrap();
                if self.ivin[x as usize] == st || self.fx.lmark[x as usize] != self.fx.lstamp {
                    continue;
                }
                self.ivin.set(x as usize, st);
                for pk in self.fx.pstart[x as usize]..self.fx.pstart[x as usize + 1] {
                    self.fx.dstk.push(self.fx.plist[pk as usize]);
                }
            }
        }
        for i in 0..self.ivm_list.len() {
            let l = self.ivm_list[i];
            let nk = self.ivm_k[l as usize];
            if self.ivm_bad[l as usize] || self.ivm_n[l as usize] != self.ivw_n[l as usize] || self.fx.exposed[l as usize] || self.ivb.len() >= IV_MAX || self.ivw_s[nk.l as usize] == st || self.fx.exposed[nk.l as usize] {
                continue;
            }
            let ek = self.fx.local_key(l);
            let nlp = if nk.off == 0 {
                self.len_place_of(nk.l)
            } else {
                lenbind_none()
            };
            let strict = self.ivm_strict[l as usize];
            if self.fold_proved(b, &ek, &nk, &nlp, !strict) {
                self.ivb.push(IvBound { nk: nk, l: l, strict: strict });
            }
        }
        for q in 0..nlb {
            let e = self.fx.lblocks[q];
            let t = b.block(e).term;
            if t.kind != ir::TM_SWITCH || t.sw_len != 1 || t.a == ir::IR_NONE || b.switch_pair(t.sw_start as usize) >> 32 != 1 || self.ivin[e as usize] == st {
                continue;
            }
            let tt9 = (b.switch_pair(t.sw_start as usize) & 0xFFFFFFFFu64) as u32;
            let in_t = self.fx.lmark[tt9 as usize] == self.fx.lstamp;
            if in_t == (self.fx.lmark[t.t0 as usize] == self.fx.lstamp) {
                continue;
            }
            let stay = pick(in_t, tt9, t.t0);
            let c = self.op_local(b, t.a);
            if c == ir::IR_NONE || self.fx.npred[stay as usize] != 1 || c as usize >= self.fx.def1.len() || self.fx.def1[c as usize] == ir::IR_NONE {
                continue;
            }
            let rv = b.rvalue(b.stmt(self.fx.def1[c as usize]).rvalue);
            if rv.kind != ir::RV_BINARY || rv.c < tt::TokenType::EqualEqual as u8 || rv.c > tt::TokenType::GreaterThanEqual as u8 {
                continue;
            }
            for side in 0..2u32 {
                let io = pick(side == 0, rv.a, rv.b);
                let yo = pick(side == 0, rv.b, rv.a);
                self.iv_try(b, h, e, stay, stay_rel(rv.c, side, in_t), self.fx.def1[c as usize], io, yo);
                self.mid_try(b, e, stay, stay_rel(rv.c, side, in_t), self.fx.def1[c as usize], io, yo);
            }
        }
    }

    fn iv_bound_write(self: &mut Self, b: &ir::CoreBody, pl: u32, rvid: u32) {
        let d = self.fx.whole_local(b, pl);
        if d == ir::IR_NONE || !self.uns_ty(b, b.local(d).ty) {
            return;
        }
        let mut rv = b.rvalue(rvid);
        if rv.kind == ir::RV_USE {
            let t = self.op_local(b, rv.a);
            if t != ir::IR_NONE && t as usize < self.fx.def1.len() && self.fx.def1[t as usize] != ir::IR_NONE {
                rv = b.rvalue(b.stmt(self.fx.def1[t as usize]).rvalue);
            }
        }
        let op = fx::norm_op(rv.c);
        let strict = op == tt::TokenType::Percent as u8;
        let nk = if rv.kind == ir::RV_BINARY && (strict || op == tt::TokenType::Ampersand as u8) {
            self.vkey(b, rv.b)
        } else {
            fx::vkey_none()
        };
        let st = self.iv_stamp;
        if self.ivm_s[d as usize] != st {
            self.ivm_s.set(d as usize, st);
            self.ivm_k.set(d as usize, nk);
            self.ivm_n.set(d as usize, 0);
            self.ivm_strict.set(d as usize, strict);
            self.ivm_bad.set(d as usize, !nk.is_local);
            if self.ivm_list.len() < IV_BLOCKS_MAX {
                self.ivm_list.push(d);
            } else {
                self.ivm_bad.set(d as usize, true);
            }
        } else if !same_key(&self.ivm_k[d as usize], &nk) || self.ivm_strict[d as usize] != strict {
            self.ivm_bad.set(d as usize, true);
        }
        self.ivm_n.set(d as usize, self.ivm_n[d as usize] + 1);
    }

    const fn iv_write(self: &mut Self, b: &ir::CoreBody, pl: u32, n: u32, blk: u32, sid: u32) {
        let d = self.fx.whole_local(b, pl);
        if d == ir::IR_NONE {
            return;
        }
        if self.ivw_s[d as usize] != self.iv_stamp {
            self.ivw_s.set(d as usize, self.iv_stamp);
            self.ivw_n.set(d as usize, 0);
        }
        self.ivw_n.set(d as usize, self.ivw_n[d as usize] + n);
        self.ivw_b.set(d as usize, blk);
        self.ivw_i.set(d as usize, sid);
    }

    // Match a loop exit comparison `io rel yo` at block `e` (with `stay` continuing inside loop header `h`)
    // against a single-update unsigned induction variable `l` stepped by `+1`, `-1`, or wide stride `+k` (`k <= 64`).
    // Soundness: requires `l` unexposed with one in-loop update dominating all latches (or post-tested `after`),
    // a loop-invariant bound `yk`/`ylp`, and overflow-safe wide strides when `k > 1`.
    fn iv_try(self: &mut Self, b: &mut ir::CoreBody, h: u32, e: u32, stay: u32, rel: u8, cs: u32, io: u32, yo: u32) {
        // Phase 1: unwrap `l + dd` comparison scrutinees and validate single-definition unsigned IV update `l +/- k`.
        let mut l = self.op_local(b, io);
        let st = self.iv_stamp;
        let mut dd: i64 = 0;
        if l != ir::IR_NONE && l as usize < self.fx.def1.len() && self.fx.def1[l as usize] != ir::IR_NONE {
            let ts = self.fx.def1[l as usize];
            let mut tb = ir::IR_NONE;
            for q in 0..self.fx.lblocks.len() {
                let y = self.fx.lblocks[q];
                let yb = b.block(y);
                if ts >= yb.stmt_start && ts < yb.stmt_start + yb.stmt_len {
                    tb = y;
                    break;
                }
            }
            let trv = b.rvalue(b.stmt(ts).rvalue);
            if tb != ir::IR_NONE && self.ivin[tb as usize] != st && self.fx.dominates(tb, e) && trv.kind == ir::RV_BINARY && fx::norm_op(
                trv.c,
            ) == tt::TokenType::Plus as u8 {
                let x = self.op_local(b, trv.a);
                let dk = self.vkey(b, trv.b);
                if x != ir::IR_NONE && x != l && dk.is_const && dk.c >= 1 && dk.c <= 64 && self.ivw_s[x as usize] == st {
                    l = x;
                    dd = dk.c;
                }
            }
        }
        if l == ir::IR_NONE || self.ivs.len() >= IV_MAX || self.ivw_s[l as usize] != st || self.ivw_n[l as usize] != 1 || self.fx.exposed[l as usize] || !self.uns_ty(
            b,
            b.local(l).ty,
        ) {
            return;
        }
        let ib = self.ivw_b[l as usize];
        let mut srv = b.rvalue(b.stmt(self.ivw_i[l as usize]).rvalue);
        if srv.kind == ir::RV_USE {
            let t = self.op_local(b, srv.a);
            if t != ir::IR_NONE && t as usize < self.fx.def1.len() && self.fx.def1[t as usize] != ir::IR_NONE {
                srv = b.rvalue(b.stmt(self.fx.def1[t as usize]).rvalue);
            }
        }
        if self.ivin[ib as usize] == st || srv.kind != ir::RV_BINARY || self.op_local(b, srv.a) != l {
            return;
        }
        let one = b.operand(srv.b);
        if one.kind != ir::OP_CONST || b.constant(one.data).kind != ir::CK_INT {
            return;
        }
        let k = b.constant(one.data).val;
        let wide = k != 1 || dd != 0;
        if wide && (k < 1 || k > 64 || srv.c != tt::TokenType::Plus as u8 && srv.c != tt::TokenType::PlusEqual as u8 || !(rel == tt::TokenType::LessThan as u8 && dd >= k - 1 || rel == tt::TokenType::LessThanEqual as u8 && dd >= k)) {
            return;
        }
        let step: i64 = if srv.c == tt::TokenType::Plus as u8 || srv.c == tt::TokenType::PlusEqual as u8 {
            1
        } else if srv.c == tt::TokenType::Minus as u8 || srv.c == tt::TokenType::MinusEqual as u8 {
            -1
        } else {
            0
        };
        // Phase 2: resolve the loop-invariant bound operand `yo` (constant, invariant local, or reloaded length place).
        let mut yk = self.vkey(b, yo);
        let yl = self.op_local(b, yo);
        let mut ylp = lenbind_none();
        let mut yopid = ir::IR_NONE;
        if !yk.is_const && (yl == ir::IR_NONE || !yk.is_local || self.ivw_s[yl as usize] == st || self.fx.exposed[yl as usize]) {
            let mut use_b = ir::IR_NONE;
            let eb = b.block(e);
            if cs >= eb.stmt_start && cs < eb.stmt_start + eb.stmt_len {
                use_b = e;
            } else {
                for q in 0..self.fx.lblocks.len() {
                    let y = self.fx.lblocks[q];
                    let yb = b.block(y);
                    if cs >= yb.stmt_start && cs < yb.stmt_start + yb.stmt_len {
                        use_b = y;
                        break;
                    }
                }
            }
            if use_b == ir::IR_NONE {
                return;
            }
            let mut use_s = cs;
            let mut x = yl;
            let mut pop = ir::IR_NONE;
            for _g in 0..2 {
                if x == ir::IR_NONE || self.ivw_s[x as usize] != st || self.ivw_n[x as usize] != 1 || self.fx.exposed[x as usize] {
                    return;
                }
                let xb = self.ivw_b[x as usize];
                let xs = self.ivw_i[x as usize];
                if !self.fx.dominates(xb, use_b) || xb == use_b && xs >= use_s {
                    return;
                }
                use_b = xb;
                use_s = xs;
                let yrv = b.rvalue(b.stmt(xs).rvalue);
                let yop = b.operand(yrv.a);
                if yrv.kind != ir::RV_USE || yop.kind != ir::OP_COPY && yop.kind != ir::OP_MOVE {
                    return;
                }
                if b.place(yop.data).proj_len != 0 {
                    pop = yrv.a;
                    break;
                }
                x = self.fx.whole_local(b, yop.data);
            }
            if pop == ir::IR_NONE {
                return;
            }
            ylp = self.oper_len_lp(b, pop);
            if !ylp.ok {
                return;
            }
            yopid = pop;
            yk = fx::vkey_none();
        }
        // Phase 3: verify dominance between guard/step/latches, check entry bound `up`, and record `IvCand`.
        let before = self.fx.dominates(stay, ib) && self.dominates_latches(ib, h);
        let after = step == 1 && self.fx.dominates(ib, e) && self.dominates_latches(stay, h);
        let ne = rel == tt::TokenType::BangEqual as u8;
        let ok = if step == 1 {
            (before || after) && (rel == tt::TokenType::LessThan as u8 || ne && before || wide && before && rel == tt::TokenType::LessThanEqual as u8)
        } else if step == -1 {
            before && (rel == tt::TokenType::GreaterThan as u8 || ne && yk.is_const && yk.c == 0)
        } else {
            false
        };
        if !ok {
            return;
        }
        let ek = self.fx.local_key(l);
        let mut up = false;
        if step == 1 {
            let nlp = lenbind_none();
            up = ek.is_const && yk.is_const && ek.c >= 0 && (ek.c < yk.c || !after && ek.c == yk.c) || ek.is_const && ek.c == 0 && !after || self.fold_proved(
                b,
                &ek,
                &yk,
                if ylp.ok {
                    &ylp
                } else {
                    &nlp
                },
                !after,
            );
        }
        if wide {
            let ylp2 = if ylp.ok {
                ylp
            } else if yk.is_local && yk.off == 0 {
                self.len_place_of(yk.l)
            } else {
                lenbind_none()
            };
            if !before || !up || !(self.traps || yk.is_const && yk.c >= 0 && yk.c <= CMAX || ylp2.ok && self.sized_view(
                b,
                ylp2.pl,
            )) {
                return;
            }
        }
        self.ivs.push(
            IvCand { yk: yk, ek: ek, ylp: ylp, yop: yopid, l: l, step: step, after: after && !before, up: up },
        );
    }

    const fn dominates_latches(self: &Self, x: u32, h: u32) bool {
        for k in 0..self.fx.backs.len() {
            let e9 = self.fx.backs[k];
            if (e9 & 0xFFFFFFFFu64) as u32 == h && !self.fx.dominates(x, (e9 >> 32) as u32) {
                return false;
            }
        }
        return true;
    }

    pub(module) fn iv_facts(self: &mut Self, b: &mut ir::CoreBody) {
        if self.fx.lkilled {
            return;
        }
        for i in 0..self.ivb.len() {
            let c = self.ivb[i];
            let lh = fx::VKey { is_const: false, c: 0, is_local: true, l: c.l, v: self.fx.ver(c.l), off: 0 };
            let nlp = self.len_place_of(c.nk.l);
            let kind: u8 = pick(c.strict, 0, 1);
            self.stmt_fact(kind, &lh, &c.nk, &nlp);
        }
        for i in 0..self.ivs.len() {
            let c = self.ivs[i];
            let lh = fx::VKey { is_const: false, c: 0, is_local: true, l: c.l, v: self.fx.ver(c.l), off: 0 };
            if c.step == 1 {
                if c.ek.is_local || c.ek.is_const && c.ek.c > 0 && c.ek.c <= CMAX {
                    self.push_fact(key_fact(1, &c.ek, &lh));
                }
                let kind: u8 = pick(c.after, 0, 1);
                if c.up && c.yk.is_local {
                    self.push_fact(key_fact(kind, &lh, &c.yk));
                } else if c.up && c.ylp.ok {
                    let now = self.oper_len_lp(b, c.yop);
                    if self.lp_same(b, &now, &c.ylp) {
                        let none = fx::vkey_none();
                        let mut f = key_fact(kind, &lh, &none);
                        f.lp_ok = true;
                        f.lp = now.pl;
                        f.lp_hg = now.hg;
                        f.lp_bg = now.bg;
                        f.lp_pg = now.pg;
                        f.lp_fg = now.fg;
                        f.lp_xv = now.xv;
                        self.push_fact(f);
                    }
                }
            } else if c.ek.is_local {
                let mut f = key_fact(1, &lh, &c.ek);
                let lp = if c.ek.off == 0 && self.fx.ver(c.ek.l) == c.ek.v {
                    self.len_place_of(c.ek.l)
                } else {
                    lenbind_none()
                };
                if lp.ok {
                    f.lp_ok = true;
                    f.lp = lp.pl;
                    f.lp_hg = lp.hg;
                    f.lp_bg = lp.bg;
                    f.lp_pg = lp.pg;
                    f.lp_fg = lp.fg;
                    f.lp_xv = lp.xv;
                }
                self.push_fact(f);
            } else if c.ek.is_const && c.ek.c >= 0 && c.ek.c <= CMAX {
                self.push_fact(key_fact(1, &lh, &c.ek));
            }
        }
    }

    pub(module) fn cond_facts(self: &mut Self, b: &ir::CoreBody, opid: u32, val: bool, st0: usize, depth: u32) {
        let ck = self.vkey(b, opid);
        self.cond_key_facts(b, &ck, val, st0, depth);
    }

    pub(module) fn cond_key_facts(self: &mut Self, b: &ir::CoreBody, ck: &fx::VKey, val: bool, st0: usize, depth: u32) {
        if !ck.is_local || ck.off != 0 {
            return;
        }
        let cb = *self.cmpof.at(ck.l as usize);
        if cb.ok && cb.my_v == ck.v {
            if !val {
                if cb.w == 0 && (cb.b.is_const || cb.b.is_local) && (cb.a.is_local && self.int_local(b, cb.a.l) || !cb.a.is_local && cb.a_lp.ok || cb.a.is_const) {
                    self.edge_fact(!cb.le, cb.b, cb.a, cb.a_lp, st0);
                } else if cb.w == 0 && !cb.b.is_const && !cb.b.is_local && cb.b_lp.ok && (cb.a.is_local || cb.a_lp.ok || cb.a.is_const) {
                    self.place_fact(!cb.le, &cb.b_lp, &cb.a, &cb.a_lp, st0);
                }
            } else if cb.w > 0 && cb.a.is_local && (cb.b.is_local || cb.b_lp.ok) {
                for k in 0..cb.w {
                    let mut ak = cb.a;
                    ak.off = cb.a.off + k;
                    self.edge_fact(false, ak, cb.b, cb.b_lp, st0);
                }
            } else if cb.w == 0 && !cb.a.is_const && !cb.a.is_local && cb.a_lp.ok && (cb.b.is_local || cb.b_lp.ok || cb.b.is_const) {
                self.place_fact(cb.le, &cb.a_lp, &cb.b, &cb.b_lp, st0);
            } else if cb.w == 0 && (cb.a.is_const || cb.a.is_local) && (cb.b.is_local || cb.b_lp.ok || cb.b.is_const) {
                self.edge_fact(cb.le, cb.a, cb.b, cb.b_lp, st0);
                if cb.b.is_local && cb.b.off == 0 {
                    for ci in 0..self.chunks.len() {
                        let ch = self.chunks[ci];
                        if ch.l == cb.b.l && ch.my_v == cb.b.v && ch.e.is_local {
                            self.edge_fact(cb.le, cb.a, ch.e, ch.e_lp, st0);
                        }
                    }
                }
            }
            return;
        }
        let eb = *self.eqof.at(ck.l as usize);
        if eb.ok && eb.my_v == ck.v {
            if val != eb.ne {
                if (eb.a.is_const || eb.a.is_local) && (eb.b.is_local || eb.b_lp.ok || eb.b.is_const) {
                    self.edge_fact(true, eb.a, eb.b, eb.b_lp, st0);
                } else if !eb.a.is_const && !eb.a.is_local && eb.a_lp.ok && (eb.b.is_local || eb.b_lp.ok || eb.b.is_const) {
                    self.place_fact(true, &eb.a_lp, &eb.b, &eb.b_lp, st0);
                }
                if (eb.b.is_const || eb.b.is_local) && (eb.a.is_local || eb.a_lp.ok || eb.a.is_const) {
                    self.edge_fact(true, eb.b, eb.a, eb.a_lp, st0);
                } else if !eb.b.is_const && !eb.b.is_local && eb.b_lp.ok && (eb.a.is_local || eb.a_lp.ok || eb.a.is_const) {
                    self.place_fact(true, &eb.b_lp, &eb.a, &eb.a_lp, st0);
                }
            } else if eb.uns && eb.b.is_const && eb.b.c == 0 && (eb.a.is_local || eb.a_lp.ok) {
                self.edge_fact(false, eb.b, eb.a, eb.a_lp, st0);
            } else if eb.uns && eb.a.is_const && eb.a.c == 0 && (eb.b.is_local || eb.b_lp.ok) {
                self.edge_fact(false, eb.a, eb.b, eb.b_lp, st0);
            } else if eb.a.is_local && eb.b.is_local && self.fold_proved(b, &eb.a, &eb.b, &eb.b_lp, true) {
                self.edge_fact(false, eb.a, eb.b, eb.b_lp, st0);
            } else if eb.a.is_local && eb.b.is_local && self.fold_proved(b, &eb.b, &eb.a, &eb.a_lp, true) {
                self.edge_fact(false, eb.b, eb.a, eb.a_lp, st0);
            }
            return;
        }
        if depth == 0 && ck.l as usize < self.fx.def1.len() && self.fx.def1[ck.l as usize] != ir::IR_NONE {
            let rv = b.rvalue(b.stmt(self.fx.def1[ck.l as usize]).rvalue);
            if rv.kind == ir::RV_UNARY && rv.b == tt::TokenType::Bang as u32 {
                self.cond_facts(b, rv.a, !val, st0, 1);
            }
        }
    }

    fn edge_fact(self: &mut Self, le: bool, ik: fx::VKey, rk: fx::VKey, lp: LenBind, st0: usize) {
        if self.in_facts.len() - st0 >= MAX_EDGE_FACTS || ik.is_const && rk.is_const {
            return;
        }
        self.in_facts.push(key_fact_lp(le as u8, &ik, &rk, &lp));
    }

    pub(module) fn and_join(self: &Self, b: &ir::CoreBody, blk: u32, j: u32, tl: &mut u32, pol: bool) u32 {
        if self.fx.fwd[j as usize] < 2 || self.fx.npred[j as usize] != self.fx.fwd[j as usize] {
            return ir::IR_NONE;
        }
        let mut chain: [u32; 4] = [[0] = ir::IR_NONE];
        let mut nc: usize = 0;
        let mut cur = j;
        let mut found = false;
        for _h in 0..4 {
            chain[nc] = cur;
            nc += 1;
            let ct = b.block(cur).term;
            if ct.kind != ir::TM_GOTO {
                found = true;
                break;
            }
            if self.fx.npred[ct.t0 as usize] != 1 {
                return ir::IR_NONE;
            }
            cur = ct.t0;
        }
        if !found {
            return ir::IR_NONE;
        }
        let jt = b.block(cur).term;
        let tt9 = bool_target(b, &jt, pol);
        if tt9 == ir::IR_NONE || self.fx.npred[tt9 as usize] != 1 || self.in_set[tt9 as usize] {
            return ir::IR_NONE;
        }
        let op = b.operand(jt.a);
        if op.kind == ir::OP_CONST {
            return ir::IR_NONE;
        }
        let mut u = self.fx.whole_local(b, op.data);
        if u == ir::IR_NONE {
            return ir::IR_NONE;
        }
        let mut ci = nc;
        while ci > 0 {
            ci -= 1;
            let jb = b.block(chain[ci]);
            let mut si = jb.stmt_len;
            while si > 0 {
                si -= 1;
                let st = b.stmt(jb.stmt_start + si);
                if st.kind == ir::ST_STORAGE_LIVE || st.kind == ir::ST_STORAGE_DEAD && st.a != u {
                    continue;
                }
                if st.kind != ir::ST_ASSIGN || b.place(st.place).proj_len != 0 {
                    return ir::IR_NONE;
                }
                let rv = b.rvalue(st.rvalue);
                if rv.kind != ir::RV_USE {
                    return ir::IR_NONE;
                }
                if b.place(st.place).base != u {
                    continue;
                }
                let so = b.operand(rv.a);
                if so.kind == ir::OP_CONST || self.fx.whole_local(b, so.data) == ir::IR_NONE {
                    return ir::IR_NONE;
                }
                u = self.fx.whole_local(b, so.data);
            }
        }
        for c2 in 0..nc {
            let jb = b.block(chain[c2]);
            for k in 0..jb.stmt_len {
                let st = b.stmt(jb.stmt_start + k);
                if st.kind == ir::ST_ASSIGN && b.place(st.place).base == u {
                    return ir::IR_NONE;
                }
            }
        }
        let fx9 = &self.fx;
        let mut n9 = 0;
        for k in fx9.pstart[j as usize]..fx9.pstart[j as usize + 1] {
            let p = fx9.plist[k as usize];
            if p == blk {
                n9 += 1;
                continue;
            }
            let pt = b.block(p).term;
            if bool_target(b, &pt, !pol) != j || bool_target(b, &pt, pol) == j {
                return ir::IR_NONE;
            }
            let po = b.operand(pt.a);
            if po.kind == ir::OP_CONST || self.fx.whole_local(b, po.data) != u {
                return ir::IR_NONE;
            }
        }
        if n9 != 1 {
            return ir::IR_NONE;
        }
        *tl = u;
        return tt9;
    }
}
