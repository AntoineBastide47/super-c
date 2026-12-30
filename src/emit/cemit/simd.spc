// SIMD vector and mask lowering, lane/mask fusion prepasses, vector templates,
// and LIR SIMD entry helpers.
import emit::cemit::core as *;
import emit::cemit::expr as *;
import ast::ast as *;
import emit::mangle as mbe;
import emit::cflow as cfl;
import ir::layout as lay;
import ir::core as ir;
import lexer::token_type as tt;
import lexer::token as tok;
import emit::simd_plan as sp;
import ir::cpu_features as cf;
import lir::ir as lir_ir;
import build_system::ext as ext;

extend CEmit {
    pub(module) fn vec_fusion(self: &mut Self, b: &ir::CoreBody) {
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
                let p = *self.sx_coal.at(p0 as usize);
                let st = b.local(p).storage;
                if self.sx_uses[p as usize] != 1 || defs[p as usize] != 1 || p != p0 && (self.sx_uses[p0 as usize] != 1 || defs[p0 as usize] != 1) || st != ir::LS_TEMP && st != ir::LS_USER || *self.sx_addr.at(
                    p as usize,
                ) || *self.sx_inline.at(p as usize) != ir::IR_NONE || !cmp && !self.lane_value(b, &rv, true) {
                    continue;
                }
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
                let store = rr.kind == ir::RV_SIMD && rr.c == ir::SIMD_STORE && b.operand(
                    b.oper_arg((rr.a + 2) as usize),
                ).kind != ir::OP_CONST && b.place(b.operand(b.oper_arg((rr.a + 2) as usize)).data).base == p;
                if !store && !self.lane_value(b, &rr, false) {
                    continue;
                }
                if cmp && !(rr.kind == ir::RV_SIMD && rr.c == ir::SIMD_CHOOSE && b.operand(b.oper_arg(rr.a as usize)).kind != ir::OP_CONST && b.place(
                    b.operand(b.oper_arg(rr.a as usize)).data,
                ).base == p) {
                    continue;
                }
                let q = b.place(b.stmt(r as u32).place).base;
                let e = pick(
                    b.place(b.stmt(r as u32).place).proj_len == 0 && at[q as usize] != 0,
                    at[q as usize],
                    r as u32,
                );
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

    pub(module) fn gather_loads(self: &mut Self, b: &ir::CoreBody, cf: &cfl::CFlow) {
        self.sx_gload.clear();
        for _ in 0..b.rvalues_len() {
            self.sx_gload.push(ir::IR_NONE);
        }
        let mut path = self.uget();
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
                let mut cb = bi as u32;
                let mut j = k;
                while !stop && load == ir::IR_NONE && path.len() < 32 {
                    if j == 0 {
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

    const fn rv_reads(b: &ir::CoreBody, rv: &ir::Rvalue, l: u32) bool {
        let (st, len) = if ir::has_op_range(rv) {
            (rv.a, rv.b)
        } else if rv.kind == ir::RV_INTRINSIC {
            return false;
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
            "$d = $a ? $b : $c;"
        } else if rv.kind == ir::RV_SIMD {
            vec_simd_tpl(rv.c, bt, rbt)
        } else if rv.kind == ir::RV_CAST {
            vec_cast_tpl(bt, rbt)
        } else {
            vec_op_tpl(rv.kind == ir::RV_UNARY, pick(rv.kind == ir::RV_UNARY, rv.b as u8, rv.c), bt)
        };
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

    pub(module) fn vec_literals(self: &mut Self, b: &ir::CoreBody) {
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

    // Emit elementwise SIMD/Mask vector assignment `s` (`rv`) via either hardware SIMD intrinsics
    // (planned by `simd_plan`) or portable scalar C lane loops.
    pub(module) fn emit_vec_store(self: &mut Self, o: &mut String, b: &ir::CoreBody, s: &ir::Statement, rv: &ir::Rvalue) bool {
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
            let q = self.fused_local(b, opid);
            if q != ir::IR_NONE {
                ok = ok && self.fused_lanes(b, q, &mut pre);
                sp[i as usize].format_into("__sc_v{}", q);
                fz[i as usize] = true;
            } else {
                ok = ok && self.emit_operand(b, opid, &mut sp[i as usize]);
            }
        }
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

    // Emit complex SIMD/Mask operations (`rule >= SR_INDEX`: lane index/swizzle/shuffle, reductions,
    // masked load/store, compress/expand, dot products, and widening arithmetic) for statement `s`.
    // Prefers target-planned ISA intrinsics (`emit_vec_ops_planned`/`emit_vec_mem_planned`) and
    // falls back to portable C11 per-lane code preserving exact NaN/overflow semantics.
    fn emit_vec_ops(self: &mut Self, o: &mut String, b: &ir::CoreBody, s: &ir::Statement, rv: &ir::Rvalue) bool {
        let c = rv.c;
        let op = ir::simd_op(c);
        // Evaluate operand expressions and resolve operand/result vector shapes.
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
        // Try planned ISA vector/memory intrinsics before portable scalar-lane fallback.
        if self.simd_on && self.emit_vec_ops_planned(o, b, rv, &sp, n, bt, rn, rbt, &d) {
            self.sput(d);
            return true;
        }
        o.push_str("  {\n");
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
        // Portable C11 scalar-lane lowering switched by `SimdRule`.
        switch op.rule {
            ir::SR_INDEX => {
                if rv.item.node == ir::IR_NONE {
                    self.sput(d);
                    return self.fail("vector index list");
                }
                if rn <= 16 {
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

    // Emit C11 horizontal SIMD vector reduction `c` (overflow-checked/wrapping/saturating add,
    // mul, bitwise, min/max, and mask/index reductions) across `n` lanes of type `bt` into `d`.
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
        o.format_into("  if (__sc_a || {}.len == 0) {{\n", s);
        index_bits(o, n, m, x, s);
        o.push_str("  }\n");
        return ok;
    }

    fn compress_store_planned(self: &mut Self, o: &mut String, sp: &[String; 4], n: i64, bt: BuiltinType, ok: &mut bool) u8 {
        let (s, st, m, v) = (sp[0].as_str(), sp[1].as_str(), sp[2].as_str(), sp[3].as_str());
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
        let tok = pick(rv.kind == ir::RV_UNARY, rv.b as u8, rv.c);
        let traps = t.contains("__sc_f0");
        let two = t.contains("__sc_f1");
        let mask = c != 255u8 && (ir::simd_op(c).rule == ir::SR_MASK || ir::simd_op(c).rule == ir::SR_CHANGED);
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
            let pok = self.emit_planned(o, &vp, &psp, na, &pd);
            o.push_str("  }\n");
            return ok && pok;
        }
        o.format_into("  {} = __sc_r;\n  }}\n", d.as_str());
        return ok;
    }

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

    const fn vplan_quiet(self: &Self, op: u32, t: BuiltinType, r: BuiltinType, n: i64) sp::Plan {
        let pk = self.p();
        return sp::plan(&pk.simd_table, self.fs, op, t, r, n as u64, pk.simd_width);
    }

    const fn ventry(self: &Self, op: u32, t: BuiltinType, r: BuiltinType, n: u64) i64 {
        return sp::find(&self.p().simd_table, self.fs, op, t, r, n, sp::max_bits(self.fs, self.p().simd_width));
    }

    const fn ventry_whole(self: &Self, op: u32, t: BuiltinType, r: BuiltinType, n: u64) i64 {
        let e = self.ventry(op, t, r, n);
        return if e >= 0 {
            e
        } else {
            sp::find(&self.p().simd_table, self.fs, op, t, r, n, 512)
        };
    }

    fn entry_name(self: &mut Self, e: u32, out: &mut String) {
        let en = *self.p().simd_table.at(e as usize);
        let st = out.len();
        out.push_str("__sc_si_");
        let tg = self.mg.method_target(en.module, en.node);
        let _ = self.mg.fn_sym(en.module, en.node, tg, out);
        self.mg.need_name(fnv(out.as_str().slice(st, out.len())), true);
    }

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

    pub(package) const fn body_cpu(self: &Self) lir_ir::Cpu {
        if cf::contains(self.p().features, self.fs) {
            return lir_ir::Cpu::none();
        }
        let mut k = cpu_facts(self.p(), self.fs);
        k.own = true;
        return k;
    }

    pub(package) const fn minmax_exact(self: &Self) bool {
        let k = cf::find("avx10.2", self.p().arch);
        return k >= 0 && cf::has(self.fs, k as usize);
    }

    pub(package) fn lir_entry(self: &mut Self, c: u8, t: BuiltinType, r: BuiltinType, n: u64, out: &mut String) bool {
        let e = self.ventry(ir::simd_op_code(c), t, r, n);
        return self.simd_on && e >= 0 && self.lir_entry_sym(e as u32, out);
    }

    fn lir_entry_sym(self: &mut Self, e: u32, out: &mut String) bool {
        let en = *self.p().simd_table.at(e as usize);
        out.push_str("__sc_si_");
        let tg = self.mg.method_target(en.module, en.node);
        return self.mg.fn_sym(en.module, en.node, tg, out);
    }

    const fn chunk_halves(self: &Self, hb: u64, fused: bool) bool {
        return !fused && self.mg.vec_chunked(2 * hb, 16) && (hb == 16 || self.mg.vec_chunked(hb, 16));
    }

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

    const fn addressable(self: &Self, b: &ir::CoreBody, p: ir::PlaceId) bool {
        let pl = b.place(p);
        return pl.proj_len != 0 || *self.sx_addr.at(pl.base as usize) || b.local(pl.base).storage == ir::LS_STATIC_REF;
    }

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

    pub(module) fn entry_ty(self: &mut Self, e: u32, i: u32, name: str, o: &mut String) bool {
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

    fn emit_planned(self: &mut Self, o: &mut String, vp: &VPlan, sp: &[String; 3], na: u32, d: str) bool {
        let pl = vp.pl;
        let split = pl.form == sp::PF_SPLIT;
        let re = if vp.wres >= 0 {
            vp.wres as u32
        } else {
            pl.entry
        };
        let mut ok = true;
        let chunked = split && !vp.raw && self.mg.vec_chunked(pl.chunks * 16, 16);
        let mut inp: [bool; 3] = [false; 3];
        for i in 0..na {
            inp[i as usize] = chunked && vp.kinds[i as usize] == VK_VEC && self.entry_bytes(pl.entry, i) == 16;
        }
        let rin = chunked && vp.res == VR_VEC && vp.nsteps == 0 && self.entry_bytes(re, VP_RET) == 16;
        if vp.res == VR_LANES && !vp.top {
            let ne = pick(vp.nsteps > 0, vp.narrow[(vp.nsteps - pick(vp.nsteps > 0, 1u32, 0u32)) as usize], re);
            for k in 0..pl.chunks >> vp.npairs.count_ones() as u64 {
                o.push_str("  ");
                ok = ok && self.entry_ty(ne as u32, VP_RET, format("{}_{}", d, k).as_str(), o);
                o.push_str(";\n");
            }
        }
        o.push_str("  {\n");
        let mut calls = Vector::<String>::new();
        if split {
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
            if b.place(place).proj_len == 0 && self.count_kind(b, l) == CK_FOLD {
                let _ = self.count_plan(b, l, vp);
                vp.res = VR_FOLD;
                return true;
            }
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
        let whole = rule == ir::SR_RT_INDEX || rule == ir::SR_DOT || rule == ir::SR_MASKED || rule == ir::SR_WIDEN_HALF || rule == ir::SR_DOT4;
        if !whole && rule != ir::SR_REDUCE || rule == ir::SR_RT_INDEX && rn != n {
            return false;
        }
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
            let mut cn = String::new();
            self.entry_name(pl.combine, &mut cn);
            let mut levels: u64 = 0;
            while 1u64 << levels < pl.chunks && levels < 6 {
                levels += 1;
            }
            reduce_tree(&mut call, &cn, &sp[0], pl.chunks, levels, 0);
            call.push_byte(b')');
        } else {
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

    pub(module) const fn ml_src(self: &Self, l: u32) u32 {
        if self.ml_chunks.len() == 0 {
            return ir::IR_NONE;
        }
        let x = self.ml_root(l);
        return pick(self.ml_chunks[x as usize] != 0, x, ir::IR_NONE);
    }

    pub(module) const fn ml_root(self: &Self, l: u32) u32 {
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

    // Determine whether SIMD/Mask local `l` is used strictly via per-lane operations so `lf_scan`
    // can fuse its lane loops across statements without materializing intermediate vector temporaries.
    pub(module) fn lane_only(self: &mut Self, b: &ir::CoreBody, l: u32) u32 {
        if self.ml_ch.len() == 0 {
            let nl = b.locals_len();
            self.ml_cnt.resize_default(nl);
            self.ml_def.resize_default(nl);
            let mut cp = self.uget();
            cp.resize_default(nl);
            let mut sb = self.uget();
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
            // Safety: `self.ml_cf` is set to the active body's `CFlow` during lane-mask planning.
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

    fn lf_mask(self: &Self, b: &ir::CoreBody, l: u32) bool {
        let t = b.local(l).ty;
        return t != TYPE_NONE && self.rty_y(b, t).kind == TypeKind::TYPE_MASK;
    }

    fn lf_op(self: &Self, b: &ir::CoreBody, rv: &ir::Rvalue) bool {
        let t = (pick(rv.kind == ir::RV_UNARY, rv.b, rv.c) as u8) as tt::TokenType;
        let op = rv.kind == ir::RV_BINARY && (t == tt::TokenType::Ampersand || t == tt::TokenType::Pipe || t == tt::TokenType::Caret) || rv.kind == ir::RV_UNARY && t == tt::TokenType::Tilde;
        return op && rv.target != TYPE_NONE && self.rty_y(b, rv.target).kind == TypeKind::TYPE_MASK;
    }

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

    fn lf_takes(self: &Self, b: &ir::CoreBody, rv: &ir::Rvalue, f: &LfMask) bool {
        let mut cn: i64 = 0;
        let mut cbt = BuiltinType::BT_VOID;
        let _ = self.vec_ty(b, b.operand(b.oper_arg((rv.a + 1) as usize)).ty, &mut cn, &mut cbt);
        let cp = self.vplan_quiet(ir::OP_CHOOSE_LANES, cbt, cbt, cn);
        return lane_mask_bt(cbt) == f.u && cn == f.n && cp.form == f.pl.form && cp.chunk_lanes == f.pl.chunk_lanes;
    }

    fn lf_choose(self: &Self, b: &ir::CoreBody, rv: &ir::Rvalue, x: u32) bool {
        let r = self.ml_root(x);
        if self.ml_lf.len() == 0 || self.ml_lf[r as usize].state == LF_NONE {
            return true;
        }
        let f = self.ml_lf[r as usize];
        return self.lf_takes(b, rv, &f);
    }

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

    // Scan basic blocks for fusible SIMD mask/vector lane chains (`ml_lf`), grouping adjacent
    // lane-only vector definitions and reductions into single C loops to minimize register spills.
    pub(module) fn lf_scan(self: &mut Self, b: &ir::CoreBody, cf: &cfl::CFlow) {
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

    const fn lf_keep_bits(self: &mut Self, l: usize) {
        let f = self.ml_lf[l];
        self.ml_lf.set(l, LfMask { state: LF_BITS, u: f.u, n: f.n, pl: f.pl });
    }

    pub(module) fn emit_lf_op(self: &mut Self, o: &mut String, b: &ir::CoreBody, s: &ir::Statement, rv: &ir::Rvalue) bool {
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

    pub(module) fn ml_lanes(self: &mut Self, b: &ir::CoreBody, l: u32, to: &mut BuiltinType) bool {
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
        let mut vp = vplan_none();
        let mut cl: u64 = 0;
        let mut ch: u64 = 0;
        return lane_bytes(*to) < lane_bytes(u) && self.narrow_plan(u, *to, &pl, &mut vp, &mut cl, &mut ch) && cl == cp.chunk_lanes && ch == cp.chunks;
    }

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
        for s in 0..3u32 {
            if lane_bytes(t) == lane_bytes(to) {
                break;
            }
            let h = mask_bt_of(lane_bytes(t) / 2);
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

    fn mask_count(self: &mut Self, b: &ir::CoreBody, l: u32) u32 {
        return self.mask_walk(b, l, true).0;
    }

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

    pub(module) fn counted_call(self: &mut Self, b: &ir::CoreBody, t: &ir::Terminator) bool {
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
        let bits = mask || c == ir::SIMD_CHOOSE && !fz[0];
        let acc = lanes[0] && !fz[0] && sp[0].as_str() == d || lanes[1] && !fz[1] && sp[1].as_str() == d;
        let work = fz[0] || fz[1] || fz[2] || t.len() > 40;
        o.format_into(
            "  {}for (uint32_t __sc_i = 0; __sc_i < {}; __sc_i++) {{ {}",
            pick(n >= 8 && !bits && acc && work, "__SC_LANES ", ""),
            n,
            pre,
        );
        let mut a: [String; 3] = [String::new(), String::new(), String::new()];
        let lnames: [str; 3] = ["a", "b", "c"];
        for j in 0..3usize {
            if lanes[j] && fz[j] {
                a[j].push_string(&sp[j]);
            } else if lanes[j] {
                let ty = lane_c(pick(j == 1 && c == ir::SIMD_CAST_CHANGED, rbt, bt));
                o.format_into("{} __sc_{} = {}.l[__sc_i]; ", ty, lnames[j], sp[j].as_str());
                a[j].format_into("__sc_{}", lnames[j]);
            } else {
                a[j].push_string(&sp[j]);
            }
        }
        let dx = format("{}{}", d, pick(mask, "", ".l[__sc_i]"));
        let ct = pick(c == ir::SIMD_CHOOSE && fz[0], "$d = $a ? $b : $c;", t);
        self.tpl_expand(o, ct, &dx, &a, bt, rbt);
        o.push_str(" }\n");
    }

    fn tpl_expand(self: &Self, o: &mut String, t: str, dx: str, a: &[String; 3], bt: BuiltinType, rbt: BuiltinType) {
        let w = self.int_bits(bt);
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

    pub(module) fn emit_vec_cast_store(
        self: &mut Self,
        o: &mut String,
        b: &ir::CoreBody,
        s: &ir::Statement,
        rv: &ir::Rvalue,
    ) bool {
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
}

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

const fn vec_cast_tpl(bt: BuiltinType, rbt: BuiltinType) str<'static> {
    let ff = bt == BuiltinType::BT_F32 || bt == BuiltinType::BT_F64;
    let tf = rbt == BuiltinType::BT_F32 || rbt == BuiltinType::BT_F64;
    return mbe::if_s(ff && !tf, "$d = __sc_f2i_$N($a);", "$d = ($R)$a;");
}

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

// Lowered hardware SIMD execution plan for one vector operation (`sp::Plan` plus operand/result
// register classes, widening/narrowing widths, and step counts for `emit_vec_ops_planned`).
struct VPlan {
    pub(package) pl: sp::Plan,
    pub(package) kinds: [u8; 3],
    pub(package) res: u8,
    pub(package) wres: i64,
    pub(package) warg: i64,
    pub(package) ones: u64,
    pub(package) cadd: i64,
    pub(package) cred: i64,
    pub(package) narrow: [i64; 3],
    pub(package) nsteps: u32,
    pub(package) npairs: u32,
    pub(package) raw: bool,
    pub(package) top: bool,
}

const VK_VEC: u8 = 0;
const VK_MASK: u8 = 1;
const VK_SCALAR: u8 = 2;
const VK_LANES: u8 = 3;
const VK_PTR: u8 = 4;
const VR_VEC: u8 = 0;
const VR_MASK: u8 = 1;
const VR_LANES: u8 = 2;
const VR_UNIT: u8 = 3;
const VR_ANY: u8 = 4;
const VR_ALL: u8 = 5;
const VR_FOLD: u8 = 6;
const CK_BITS: u8 = 0;
const CK_FOLD: u8 = 1;
const CK_SUM: u8 = 2;
const ML_POP: u32 = ir::IR_NONE - 2;
pub(module) const VP_RET: u32 = 0xFFFFFFFF;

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

const fn lf_local(b: &ir::CoreBody, x: u32) u32 {
    let o = b.operand(x);
    if o.kind != ir::OP_COPY && o.kind != ir::OP_MOVE || b.place(o.data).proj_len != 0 {
        return ir::IR_NONE;
    }
    return b.place(o.data).base;
}

fn range_bits(o: &mut String, m: str, st: str, s: str, n: i64) {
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

const fn mask_bt_of(w: u64) BuiltinType {
    return switch w {
        1 => BT_U8,
        2 => BT_U16,
        4 => BT_U32,
        _ => BT_U64,
    };
}

const fn lane_bytes(bt: BuiltinType) u64 {
    return switch bt {
        BT_I8 | BT_U8 => 1,
        BT_I16 | BT_U16 => 2,
        BT_I32 | BT_U32 | BT_F32 => 4,
        _ => 8,
    };
}
