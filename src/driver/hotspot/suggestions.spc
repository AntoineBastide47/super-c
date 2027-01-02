// Hotspot loop purity, invariance, and rewrite suggestion detectors.
import driver::hotspot::core as *;
import ast::ast as ast;
import lexer::token as tok;
import lexer::token_type as tt;
import ir::core as ir;
import ir::lower as irl;
import module::loader as loader;

pub(module) fn body_locally_pure(p: &loader::Package, b: &ir::CoreBody, def_to_fn: &Map<u64, usize>) bool {
    if b.asms.len() != 0 || b.owner.node == ast::NODE_NONE || b.owner.module as usize >= p.modules.len() {
        return false;
    }
    let m = b.owner.module;
    let md = p.modules.at(m as usize);
    if !md.has_ast {
        return false;
    }
    let a = p.module_ast_const(m);
    let n = a.at_const(b.owner.node);
    if n.kind != ast::NodeKind::NODE_FUNCTION {
        return false;
    }
    let fd = a.ext(b.owner.node).function;
    if fd.is_extern() || fd.is_unsafe() {
        return false;
    }
    let is_const = fd.is_const();

    let nb = b.blocks_len();
    for blk in 0..nb {
        let bk = b.block(blk as u32);
        for k in 0..bk.stmt_len {
            let st = b.stmt(bk.stmt_start + k);
            if st.kind != ir::ST_ASSIGN {
                continue;
            }
            let dpl = b.place(st.place);
            if b.local(dpl.base).storage == ir::LS_STATIC_REF {
                return false;
            }
            for j in 0..dpl.proj_len {
                if b.proj(dpl.proj_start + j).kind == ir::PJ_DEREF {
                    return false;
                }
            }
            let rv = b.rvalue(st.rvalue);
            if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR {
                let rpl = b.place(rv.a);
                if b.local(rpl.base).storage == ir::LS_STATIC_REF {
                    return false;
                }
            }
        }
        let t = bk.term;
        if t.kind == ir::TM_CALL {
            if t.callee.node == ast::NODE_NONE {
                return false;
            }
            let ckey = t.callee.module as u64 << 32 | t.callee.node as u64;
            if !def_to_fn.contains_key(&ckey) && !is_const {
                return false;
            }
        }
    }
    return true;
}

fn span_snippet(src: str, sp: tok::Span, max_len: usize) String {
    if sp.end <= sp.start || sp.end as usize > src.len() {
        return String::new();
    }
    let raw = src.slice(sp.start as usize, sp.end as usize);
    let mut out = String::new();
    let mut prev_ws = false;
    for i in 0..raw.len() {
        let ch = raw.byte_at(i);
        if ch == b'\n' || ch == b'\r' || ch == b'\t' || ch == b' ' {
            if out.len() != 0 && !prev_ws {
                out.push_byte(b' ');
                prev_ws = true;
            }
        } else {
            out.push_byte(ch);
            prev_ws = false;
        }
        if out.len() >= max_len {
            out.push_str("...");
            break;
        }
    }
    while out.len() != 0 && out.as_str().byte_at(out.len() - 1) == b' ' {
        let _ = out.pop_byte();
    }
    return out;
}

const fn local_is_mut_ref_or_ptr(a: &ast::Ast, b: &ir::CoreBody, loc: ir::LocalId) bool {
    if loc == ir::IR_NONE || loc as usize >= b.locals_len() {
        return false;
    }
    let tid = b.local(loc).ty;
    if tid == ast::TYPE_NONE || tid == ast::TYPE_ERROR {
        return false;
    }
    let ty = a.type_at(tid);
    return (ty.kind == ast::TypeKind::TYPE_REFERENCE || ty.kind == ast::TypeKind::TYPE_POINTER) && ty.qualifier == ast::TypeQualifier::TYPE_QUAL_MUT as u8;
}

fn compute_loop_written(
    p: &loader::Package,
    b: &ir::CoreBody,
    members: &Vector<bool>,
    fns: &Vector<FnRecord>,
    def_to_fn: &Map<u64, usize>,
) Vector<bool> {
    let mut written = compute_loop_written_basic(b, members);
    let a = p.module_ast_const(b.owner.module);
    let nb = b.blocks_len();
    for blk in 0..nb {
        if !members[blk] {
            continue;
        }
        let t = b.block(blk as u32).term;
        if t.kind == ir::TM_CALL {
            let mut callee_pure = false;
            if t.callee.node != ast::NODE_NONE {
                let ckey = t.callee.module as u64 << 32 | t.callee.node as u64;
                if let Some(cidx) = def_to_fn.get(&ckey) {
                    callee_pure = fns.at(*cidx).is_pure;
                }
            }
            if !callee_pure {
                for ai in 0..t.args_len {
                    let op_id = b.oper_arg(t.args_start as usize + ai as usize);
                    let uloc = arg_underlying_local(b, op_id, blk as u32);
                    if uloc != ir::IR_NONE && (operand_is_mut_ref(b, op_id, blk as u32) || local_is_mut_ref_or_ptr(
                        a,
                        b,
                        uloc,
                    )) {
                        written.set(uloc as usize, true);
                    }
                }
            }
        }
    }
    return written;
}

fn operand_is_invariant(b: &ir::CoreBody, op_id: ir::OperandId, blk: u32, written: &Vector<bool>, depth: u32) bool {
    if op_id == ir::IR_NONE || op_id as usize >= b.operands_len() {
        return false;
    }
    let op = b.operand(op_id);
    if op.kind == ir::OP_CONST {
        return true;
    }
    let pl = b.place(op.data);
    for j in 0..pl.proj_len {
        if b.proj(pl.proj_start + j).kind == ir::PJ_DEREF {
            return false;
        }
    }
    if !written[pl.base as usize] {
        return true;
    }
    if depth >= 4 || pl.proj_len != 0 {
        return false;
    }
    if b.local(pl.base).name_len != 0 {
        return false;
    }
    let bk = b.block(blk);
    let mut def_count: u32 = 0;
    let mut def_rv: ir::RvalueId = ir::IR_NONE;
    for k in 0..bk.stmt_len {
        let st = b.stmt(bk.stmt_start + k);
        if st.kind == ir::ST_ASSIGN {
            let dpl = b.place(st.place);
            if dpl.proj_len == 0 && dpl.base == pl.base {
                def_count += 1;
                def_rv = st.rvalue;
            }
        }
    }
    if def_count != 1 || def_rv == ir::IR_NONE {
        return false;
    }
    let rv = b.rvalue(def_rv);
    if rv.kind == ir::RV_USE || rv.kind == ir::RV_UNARY || rv.kind == ir::RV_CAST {
        return operand_is_invariant(b, rv.a, blk, written, depth + 1);
    }
    if rv.kind == ir::RV_BINARY {
        return operand_is_invariant(b, rv.a, blk, written, depth + 1) && operand_is_invariant(
            b,
            rv.b,
            blk,
            written,
            depth + 1,
        );
    }
    if rv.kind == ir::RV_REF && rv.b == 0 {
        let rpl = b.place(rv.a);
        return rpl.proj_len == 0 && !written[rpl.base as usize];
    }
    if rv.kind == ir::RV_LEN {
        let rpl = b.place(rv.a);
        return rpl.proj_len == 0 && !written[rpl.base as usize];
    }
    return false;
}

const fn operand_is_mut_ref(b: &ir::CoreBody, op_id: ir::OperandId, blk: u32) bool {
    if op_id == ir::IR_NONE || op_id as usize >= b.operands_len() {
        return false;
    }
    let op = b.operand(op_id);
    if op.kind == ir::OP_CONST {
        return false;
    }
    let pl = b.place(op.data);
    if pl.proj_len != 0 {
        return false;
    }
    let bk = b.block(blk);
    let mut k = bk.stmt_len;
    while k > 0 {
        k -= 1;
        let st = b.stmt(bk.stmt_start + k);
        if st.kind == ir::ST_ASSIGN {
            let dpl = b.place(st.place);
            if dpl.proj_len == 0 && dpl.base == pl.base {
                let rv = b.rvalue(st.rvalue);
                if (rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR) && rv.b == 1 {
                    return true;
                }
                return false;
            }
        }
    }
    return false;
}

const fn arg_underlying_local(b: &ir::CoreBody, op_id: ir::OperandId, blk: u32) ir::LocalId {
    if op_id == ir::IR_NONE || op_id as usize >= b.operands_len() {
        return ir::IR_NONE;
    }
    let op = b.operand(op_id);
    if op.kind == ir::OP_CONST {
        return ir::IR_NONE;
    }
    let pl = b.place(op.data);
    if pl.proj_len != 0 {
        return ir::IR_NONE;
    }
    if b.local(pl.base).name_len != 0 {
        return pl.base;
    }
    let bk = b.block(blk);
    let mut k = bk.stmt_len;
    while k > 0 {
        k -= 1;
        let st = b.stmt(bk.stmt_start + k);
        if st.kind == ir::ST_ASSIGN {
            let dpl = b.place(st.place);
            if dpl.proj_len == 0 && dpl.base == pl.base {
                let rv = b.rvalue(st.rvalue);
                if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR {
                    let rpl = b.place(rv.a);
                    if rpl.proj_len == 0 {
                        return rpl.base;
                    }
                } else if rv.kind == ir::RV_USE {
                    let inner = b.operand(rv.a);
                    if inner.kind != ir::OP_CONST {
                        let ipl = b.place(inner.data);
                        if ipl.proj_len == 0 {
                            return ipl.base;
                        }
                    }
                }
                return ir::IR_NONE;
            }
        }
    }
    return pl.base;
}

// Recompute `fn_idx`'s inclusive polynomial with edge `override_ei` weighted by `new_mult`.
// Callers must NOT compare against `f.incl_poly` for recursive SCCs (`f.recursion != REC_NONE`),
// because intra-SCC edges and `rec_factor` are excluded.
fn recompute_incl_with_edge(
    fns: &Vector<FnRecord>,
    edges: &Vector<CallEdge>,
    comp: &Vector<u32>,
    fn_idx: usize,
    override_ei: usize,
    new_mult: &Poly,
    new_callee_poly: *const Poly,
    extra_cost: &Poly,
) Poly {
    let f = fns.at(fn_idx);
    let mut inc = f.self_poly.clone_poly();
    for j in 0..f.out_edges.len() {
        let ei = f.out_edges[j];
        let e = edges.at(ei);
        if comp[e.callee] == comp[fn_idx] {
            continue;
        }
        let child_cost = if ei == override_ei {
            let cp = if new_callee_poly != null {
                unsafe &*new_callee_poly
            } else {
                &fns.at(e.callee).incl_poly
            };
            new_mult.mul_interproc(cp)
        } else {
            e.site_mult.mul_interproc(&fns.at(e.callee).incl_poly)
        };
        inc = inc.add(&child_cost);
    }
    if extra_cost.terms.len() != 0 {
        inc = inc.add(extra_cost);
    }
    return inc;
}

fn poly_reduce_coeff(p: &Poly, mult: &Poly, delta: u64) Poly {
    let md = mult.dominant();
    let mut out = Vector::<Term>::with_capacity(p.terms.len());
    for i in 0..p.terms.len() {
        let mut t = p.terms[i];
        if term_same_key(t, md) && t.coef > delta {
            t.coef -= delta;
        } else if term_same_key(t, md) && t.coef > 1 {
            t.coef = 1;
        }
        out.push(t);
    }
    return Poly { terms: out };
}

fn container_preallocated_outside_loop(p: &loader::Package, b: &ir::CoreBody, members: &Vector<bool>, recv: ir::LocalId) bool {
    let nb = b.blocks_len();
    for blk in 0..nb {
        if members[blk] {
            continue;
        }
        let bk = b.block(blk as u32);
        let t = bk.term;
        if t.kind != ir::TM_CALL || t.callee.node == ast::NODE_NONE {
            continue;
        }
        let cn = def_callee_short_name(p, t.callee);
        let cs = cn.as_str();
        if cs == "reserve" || cs == "reserve_exact" || cs == "clear" || cs == "clear_copy" || cs == "truncate" || cs == "truncate_copy" {
            if t.args_len > 0 {
                let r0 = arg_underlying_local(b, b.oper_arg(t.args_start as usize), blk as u32);
                if r0 == recv {
                    return true;
                }
            }
        } else if cs == "with_capacity" || cs == "with_capacity_in" || cs == "replace" || cs == "take" {
            for di in 0..t.dests_len {
                let dp = b.dest_arg(t.dests_start as usize + di as usize);
                if dp != ir::IR_NONE && b.place(dp).base == recv {
                    return true;
                }
            }
        }
    }
    return false;
}

const fn is_linear_lookup_name(name: str) bool {
    return name == "contains" || name == "find" || name == "position" || name == "index_of" || name == "linear_search";
}

const fn is_assoc_container_file(f: str) bool {
    return f.contains("set.spc") || f.contains("map.spc") || f.contains("btree") || f.contains("hash") || f.contains(
        "cpu.spc",
    ) || f.contains("topology.spc");
}

pub(module) const fn is_fixed_width_int_file(f: str) bool {
    return f.ends_with("/int.spc") || f == "int.spc" || f.ends_with("\\int.spc") || f.contains("/int_bits_") || f.contains(
        "\\int_bits_",
    ) || f.starts_with("int_bits_");
}

const fn is_str_file(f: str) bool {
    return f.ends_with("/str.spc") || f == "str.spc" || f.ends_with("/string.spc") || f == "string.spc" || f.ends_with(
        "\\str.spc",
    ) || f.ends_with("\\string.spc");
}

const fn is_trivial_std_getter(name: str) bool {
    return name == "len" || name == "is_empty" || name == "capacity" || name == "as_ptr" || name == "as_mut_ptr" || name == "ptr" || name == "as_str" || name == "as_slice" || name == "byte_len" || name == "get_ref" || name == "is_none" || name == "is_some" || name == "is_ok" || name == "is_err";
}

const fn is_innermost_loop_for_block(ba: &BodyAnalysis, li: usize, blk: usize) bool {
    let my_lp = ba.loops.at(li);
    let mut my_sz: usize = 0;
    for k in 0..ba.nb {
        if my_lp.members[k] {
            my_sz += 1;
        }
    }
    for lj in 0..ba.loops.len() {
        if lj == li {
            continue;
        }
        let other = ba.loops.at(lj);
        if !other.members[blk] {
            continue;
        }
        let mut osz: usize = 0;
        for k in 0..ba.nb {
            if other.members[k] {
                osz += 1;
            }
        }
        if osz < my_sz {
            return false;
        }
    }
    return true;
}

const fn local_defined_outside_loop(b: &ir::CoreBody, members: &Vector<bool>, loc: ir::LocalId) bool {
    if loc == ir::IR_NONE || loc as usize >= b.locals_len() {
        return false;
    }
    if loc >= 1 && loc as usize <= b.args as usize {
        return true;
    }
    let nb = b.blocks_len();
    for blk in 0..nb {
        if members[blk] {
            continue;
        }
        let bk = b.block(blk as u32);
        for k in 0..bk.stmt_len {
            let st = b.stmt(bk.stmt_start + k);
            if st.kind == ir::ST_ASSIGN && b.place(st.place).base == loc {
                return true;
            }
        }
        let t = bk.term;
        if t.kind == ir::TM_CALL {
            for di in 0..t.dests_len {
                let dp = b.dest_arg(t.dests_start as usize + di as usize);
                if dp != ir::IR_NONE && b.place(dp).base == loc {
                    return true;
                }
            }
        }
    }
    return false;
}

fn container_cleared_in_loop(p: &loader::Package, b: &ir::CoreBody, members: &Vector<bool>, recv: ir::LocalId) bool {
    let nb = b.blocks_len();
    for blk in 0..nb {
        if !members[blk] {
            continue;
        }
        let t = b.block(blk as u32).term;
        if t.kind != ir::TM_CALL || t.callee.node == ast::NODE_NONE || t.args_len == 0 {
            continue;
        }
        let cn = def_callee_short_name(p, t.callee);
        let cs = cn.as_str();
        if cs == "clear" || cs == "clear_copy" || cs == "truncate" || cs == "truncate_copy" {
            let r0 = arg_underlying_local(b, b.oper_arg(t.args_start as usize), blk as u32);
            if r0 == recv {
                return true;
            }
        }
    }
    return false;
}

fn block_is_unconditional_in_loop(b: &ir::CoreBody, lp: &LoopInfo, blk: usize) bool {
    if blk == lp.header as usize {
        return true;
    }
    let mut succs = Vector::<u32>::with_capacity(4);
    collect_succs(b, lp.header, &mut succs);
    let mut cur: i64 = -1;
    for si in 0..succs.len() {
        let s = succs[si] as usize;
        if s < lp.members.len() && lp.members[s] && s != lp.header as usize {
            if cur >= 0 {
                return false;
            }
            cur = s as i64;
        }
    }
    let mut steps: u32 = 0;
    while cur >= 0 && steps < 32 {
        if cur as usize == blk {
            return true;
        }
        let bt = b.block(cur as u32).term;
        if bt.kind == ir::TM_GOTO || bt.kind == ir::TM_CALL || bt.kind == ir::TM_DROP || bt.kind == ir::TM_ASSERT {
            let nxt = bt.t0 as usize;
            if nxt == lp.header as usize || nxt >= lp.members.len() || !lp.members[nxt] {
                return false;
            }
            cur = nxt as i64;
        } else {
            return false;
        }
        steps += 1;
    }
    return false;
}

const fn is_reservable_container_file(f: str) bool {
    return f.ends_with("/vector.spc") || f == "vector.spc" || f.ends_with("\\vector.spc") || f.ends_with("/string.spc") || f == "string.spc" || f.ends_with(
        "\\string.spc",
    ) || f.ends_with("/map.spc") || f == "map.spc" || f.ends_with("\\map.spc") || f.ends_with("/set.spc") || f == "set.spc" || f.ends_with(
        "\\set.spc",
    ) || f.ends_with("/deque.spc") || f == "deque.spc" || f.ends_with("\\deque.spc");
}

const fn is_push_grow_name(name: str) bool {
    return name == "push" || name == "push_byte" || name == "push_str" || name == "push_string" || name == "insert";
}

const fn is_pure_index_read_name(name: str) bool {
    return name == "index" || name == "at" || name == "get_unchecked";
}

const fn is_pure_std_read_name(name: str) bool {
    return is_pure_index_read_name(name) || name == "len" || name == "is_empty" || name == "get" || name == "min" || name == "max" || name == "abs";
}

fn poly_replace_exp_base(p: &Poly, from_b: u16, to_b: u16) Poly {
    if p.terms.len() == 0 {
        return Poly::constant(1);
    }
    let mut out = Vector::<Term>::with_capacity(p.terms.len());
    for i in 0..p.terms.len() {
        let mut t = p.terms[i];
        if t.exp_base == from_b {
            t.exp_base = to_b;
        }
        out.push(t);
    }
    let mut res = Poly { terms: out };
    res.normalize();
    return res;
}

fn is_pure_linear_recurrence(
    b: &ir::CoreBody,
    src: str,
    f: &FnRecord,
    edges: &Vector<CallEdge>,
    fi: usize,
    out_order: &mut u64,
) bool {
    if f.recursion != REC_BRANCH || !f.is_pure || b.args != 1 || f.max_loop_depth != 0 {
        return false;
    }
    let mut self_calls: u32 = 0;
    let mut max_k: u64 = 0;
    let mut tainted = Vector::<bool>::new();
    tainted.resize_default(b.locals_len());

    for j in 0..f.out_edges.len() {
        let e = edges.at(f.out_edges[j]);
        if e.callee != fi {
            return false;
        }
        let bk = b.block(e.block);
        let t = bk.term;
        if t.kind != ir::TM_CALL || t.args_len != 1 {
            return false;
        }
        let mut base = ir::IR_NONE;
        let mut delta: i64 = 0;
        let mut is_bitor = false;
        trace_call_arg_pattern(b, src, b.oper_arg(t.args_start as usize), e.block, &mut base, &mut delta, &mut is_bitor);
        if is_bitor || base != 1 || delta >= 0 || -delta > 16 {
            return false;
        }
        let k = (-delta) as u64;
        if k > max_k {
            max_k = k;
        }
        for di in 0..t.dests_len {
            let dp = b.dest_arg(t.dests_start as usize + di as usize);
            if dp != ir::IR_NONE {
                tainted.set(b.place(dp).base as usize, true);
            }
        }
        self_calls += 1;
    }
    if self_calls < 2 || max_k < 2 {
        return false;
    }

    let nb = b.blocks_len();
    for _pass in 0..4 {
        let mut changed = false;
        for blk in 0..nb {
            let bk = b.block(blk as u32);
            for k in 0..bk.stmt_len {
                let st = b.stmt(bk.stmt_start + k);
                if st.kind != ir::ST_ASSIGN {
                    continue;
                }
                let dpl = b.place(st.place);
                if dpl.proj_len != 0 {
                    continue;
                }
                let rv = b.rvalue(st.rvalue);
                if rv.kind == ir::RV_USE || rv.kind == ir::RV_CAST || rv.kind == ir::RV_UNARY {
                    let la = unwrap_local_in_block(b, rv.a, blk as u32, 0);
                    if la != ir::IR_NONE && tainted[la as usize] {
                        if rv.kind == ir::RV_UNARY && rv.c != tt::TokenType::Minus as u8 {
                            return false;
                        }
                        if !tainted[dpl.base as usize] {
                            tainted.set(dpl.base as usize, true);
                            changed = true;
                        }
                    }
                } else if rv.kind == ir::RV_BINARY {
                    let la = unwrap_local_in_block(b, rv.a, blk as u32, 0);
                    let lb = unwrap_local_in_block(b, rv.b, blk as u32, 0);
                    let ta = la != ir::IR_NONE && tainted[la as usize];
                    let tb = lb != ir::IR_NONE && tainted[lb as usize];
                    if ta || tb {
                        let is_add_sub = rv.c == tt::TokenType::Plus as u8 || rv.c == tt::TokenType::Minus as u8;
                        let mut dummy_c: i64 = 0;
                        let is_const_mul = rv.c == tt::TokenType::Star as u8 && (!ta && operand_const_int(
                            b,
                            src,
                            rv.a,
                            blk as u32,
                            &mut dummy_c,
                        ) || !tb && operand_const_int(b, src, rv.b, blk as u32, &mut dummy_c));
                        if !is_add_sub && !is_const_mul {
                            return false;
                        }
                        if !tainted[dpl.base as usize] {
                            tainted.set(dpl.base as usize, true);
                            changed = true;
                        }
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    if !tainted[0] {
        return false;
    }
    *out_order = max_k;
    return true;
}

fn loop_has_submask_guard(b: &ir::CoreBody, ba: &BodyAnalysis, lp_in: &LoopInfo, m1: ir::LocalId, m2: ir::LocalId) bool {
    if m1 == ir::IR_NONE || m2 == ir::IR_NONE || m1 == m2 {
        return false;
    }
    for blk in 0..ba.nb {
        if !lp_in.members[blk] || ba.cold[blk] {
            continue;
        }
        let bk = b.block(blk as u32);
        let mut bit_dsts = Vector::<ir::LocalId>::new();
        for k in 0..bk.stmt_len {
            let st = b.stmt(bk.stmt_start + k);
            if st.kind != ir::ST_ASSIGN {
                continue;
            }
            let dpl = b.place(st.place);
            if dpl.proj_len != 0 {
                continue;
            }
            let rv = b.rvalue(st.rvalue);
            if rv.kind == ir::RV_BINARY && (rv.c == tt::TokenType::Ampersand as u8 || rv.c == tt::TokenType::Pipe as u8) {
                let la = unwrap_local_in_block(b, rv.a, blk as u32, 0);
                let lb = unwrap_local_in_block(b, rv.b, blk as u32, 0);
                if la == m1 && lb == m2 || la == m2 && lb == m1 {
                    bit_dsts.push(dpl.base);
                }
            } else if rv.kind == ir::RV_BINARY && (rv.c == tt::TokenType::EqualEqual as u8 || rv.c == tt::TokenType::BangEqual as u8) && bit_dsts.len() != 0 {
                let la = unwrap_local_in_block(b, rv.a, blk as u32, 0);
                let lb = unwrap_local_in_block(b, rv.b, blk as u32, 0);
                for bi in 0..bit_dsts.len() {
                    let bd = bit_dsts[bi];
                    if la == bd && (lb == m1 || lb == m2) || lb == bd && (la == m1 || la == m2) {
                        return true;
                    }
                }
            }
        }
    }
    return false;
}

fn loop_has_impure_call(
    p: &loader::Package,
    b: &ir::CoreBody,
    fns: &Vector<FnRecord>,
    def_to_fn: &Map<u64, usize>,
    ba: &BodyAnalysis,
    members: &Vector<bool>,
) bool {
    for blk in 0..ba.nb {
        if !members[blk] || ba.cold[blk] {
            continue;
        }
        let t = b.block(blk as u32).term;
        if t.kind != ir::TM_CALL {
            continue;
        }
        if t.callee.node == ast::NODE_NONE {
            return true;
        }
        for ai in 0..t.args_len {
            if operand_is_mut_ref(b, b.oper_arg(t.args_start as usize + ai as usize), blk as u32) {
                return true;
            }
        }
        let ckey = t.callee.module as u64 << 32 | t.callee.node as u64;
        switch def_to_fn.get(&ckey) {
            Some(ci) => {
                if !fns.at(*ci).is_pure {
                    let cn = def_callee_short_name(p, t.callee);
                    if !(fns.at(*ci).pkg_kind == PKG_STD && is_pure_std_read_name(&cn)) {
                        return true;
                    }
                }
            },
            None => {
                let cn = def_callee_short_name(p, t.callee);
                if !is_pure_std_read_name(&cn) {
                    return true;
                }
            },
        }
    }
    return false;
}

const fn region_mutates_memory(b: &ir::CoreBody, ba: &BodyAnalysis, region: &Vector<bool>) bool {
    for blk in 0..ba.nb {
        if !region[blk] || ba.cold[blk] {
            continue;
        }
        let bk = b.block(blk as u32);
        for k in 0..bk.stmt_len {
            let st = b.stmt(bk.stmt_start + k);
            if st.kind != ir::ST_ASSIGN {
                continue;
            }
            let dpl = b.place(st.place);
            if b.local(dpl.base).storage == ir::LS_STATIC_REF {
                return true;
            }
            for pj in 0..dpl.proj_len {
                let pk = b.proj(dpl.proj_start + pj).kind;
                if pk == ir::PJ_DEREF || pk == ir::PJ_INDEX_OP || pk == ir::PJ_INDEX_CONST {
                    return true;
                }
            }
            let rv = b.rvalue(st.rvalue);
            if (rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR) && rv.b == 1 {
                return true;
            }
        }
        let t = bk.term;
        if t.kind == ir::TM_CALL {
            for ai in 0..t.args_len {
                if operand_is_mut_ref(b, b.oper_arg(t.args_start as usize + ai as usize), blk as u32) {
                    return true;
                }
            }
        }
    }
    return false;
}

fn operand_uses_any(b: &ir::CoreBody, op_id: ir::OperandId, set: &Vector<bool>) bool {
    if op_id == ir::IR_NONE || op_id as usize >= b.operands_len() {
        return false;
    }
    let op = b.operand(op_id);
    if op.kind == ir::OP_CONST {
        return false;
    }
    return place_uses_any(b, op.data, set);
}

fn place_uses_any(b: &ir::CoreBody, pl_id: ir::PlaceId, set: &Vector<bool>) bool {
    if pl_id == ir::IR_NONE || pl_id as usize >= b.places_len() {
        return false;
    }
    let pl = b.place(pl_id);
    if set[pl.base as usize] {
        return true;
    }
    for pj in 0..pl.proj_len {
        let pr = b.proj(pl.proj_start + pj);
        if pr.kind == ir::PJ_INDEX_OP && operand_uses_any(b, pr.data, set) {
            return true;
        }
    }
    return false;
}

fn rvalue_uses_any(b: &ir::CoreBody, rv_id: ir::RvalueId, set: &Vector<bool>) bool {
    if rv_id == ir::IR_NONE || rv_id as usize >= b.rvalues_len() {
        return false;
    }
    let rv = b.rvalue(rv_id);
    if rv.kind == ir::RV_USE || rv.kind == ir::RV_UNARY || rv.kind == ir::RV_CAST {
        return operand_uses_any(b, rv.a, set);
    }
    if rv.kind == ir::RV_BINARY || rv.kind == ir::RV_REPEAT {
        return operand_uses_any(b, rv.a, set) || operand_uses_any(b, rv.b, set);
    }
    if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR || rv.kind == ir::RV_LEN || rv.kind == ir::RV_DISCRIMINANT {
        return place_uses_any(b, rv.a, set);
    }
    if rv.kind == ir::RV_AGGREGATE || rv.kind == ir::RV_INTRINSIC {
        for i in 0..rv.b {
            if operand_uses_any(b, b.oper_arg(rv.a as usize + i as usize), set) {
                return true;
            }
        }
    }
    return false;
}

fn compute_outer_variant_locals(
    b: &ir::CoreBody,
    ba: &BodyAnalysis,
    lp_out: &LoopInfo,
    lp_in: &LoopInfo,
    inner_written: &Vector<bool>,
) Vector<bool> {
    let nl = b.locals_len();
    let mut variant = Vector::<bool>::new();
    variant.resize_default(nl);
    if lp_out.ind_local != ir::IR_NONE && lp_out.ind_local as usize < nl {
        variant.set(lp_out.ind_local as usize, true);
    }
    for blk in 0..ba.nb {
        if !lp_out.members[blk] || lp_in.members[blk] || ba.cold[blk] {
            continue;
        }
        let bk = b.block(blk as u32);
        for k in 0..bk.stmt_len {
            let st = b.stmt(bk.stmt_start + k);
            if st.kind == ir::ST_ASSIGN {
                let dpl = b.place(st.place);
                if dpl.proj_len != 0 {
                    variant.set(dpl.base as usize, true);
                }
            }
        }
        let t = bk.term;
        if t.kind == ir::TM_CALL {
            for di in 0..t.dests_len {
                let dp = b.dest_arg(t.dests_start as usize + di as usize);
                if dp != ir::IR_NONE {
                    variant.set(b.place(dp).base as usize, true);
                }
            }
        }
    }
    for _pass in 0..8 {
        let mut changed = false;
        for blk in 0..ba.nb {
            if !lp_out.members[blk] || lp_in.members[blk] || ba.cold[blk] {
                continue;
            }
            let bk = b.block(blk as u32);
            for k in 0..bk.stmt_len {
                let st = b.stmt(bk.stmt_start + k);
                if st.kind != ir::ST_ASSIGN {
                    continue;
                }
                let dpl = b.place(st.place);
                let dst = dpl.base;
                if variant[dst as usize] {
                    continue;
                }
                if rvalue_uses_any(b, st.rvalue, &variant) || rvalue_uses_any(b, st.rvalue, inner_written) {
                    variant.set(dst as usize, true);
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    return variant;
}

fn check_invariant_inner_loop(
    p: &loader::Package,
    b: &ir::CoreBody,
    fns: &Vector<FnRecord>,
    def_to_fn: &Map<u64, usize>,
    ba: &BodyAnalysis,
    lp_out: &LoopInfo,
    lp_in: &LoopInfo,
    inner_written: &Vector<bool>,
) bool {
    if !block_is_unconditional_in_loop(b, lp_out, lp_in.header as usize) {
        return false;
    }
    let mut outer_only = Vector::<bool>::new();
    outer_only.resize_default(ba.nb);
    for blk in 0..ba.nb {
        if lp_out.members[blk] && !lp_in.members[blk] {
            outer_only.set(blk, true);
        }
    }
    if region_mutates_memory(b, ba, &outer_only) || region_mutates_memory(b, ba, &lp_in.members) {
        return false;
    }
    if loop_has_impure_call(p, b, fns, def_to_fn, ba, &outer_only) || loop_has_impure_call(
        p,
        b,
        fns,
        def_to_fn,
        ba,
        &lp_in.members,
    ) {
        return false;
    }

    let outer_var = compute_outer_variant_locals(b, ba, lp_out, lp_in, inner_written);

    if lp_in.bound_local != ir::IR_NONE && outer_var[lp_in.bound_local as usize] {
        return false;
    }
    let init_loc = find_init_local_before_loop(
        b,
        lp_in.header,
        lp_in.ind_local,
        &lp_in.members,
        &ba.preds_off,
        &ba.preds,
    );
    if init_loc != ir::IR_NONE && outer_var[init_loc as usize] {
        return false;
    }

    let mut stmt_count: u32 = 0;
    for blk in 0..ba.nb {
        if !lp_in.members[blk] || ba.cold[blk] {
            continue;
        }
        let bk = b.block(blk as u32);
        for k in 0..bk.stmt_len {
            let st = b.stmt(bk.stmt_start + k);
            if st.kind != ir::ST_ASSIGN {
                continue;
            }
            stmt_count += 1;
            if place_uses_any(b, st.place, &outer_var) || rvalue_uses_any(b, st.rvalue, &outer_var) {
                return false;
            }
        }
        let t = bk.term;
        if t.kind == ir::TM_RETURN {
            return false;
        }
        if t.kind == ir::TM_SWITCH && operand_uses_any(b, t.a, &outer_var) {
            return false;
        }
        if t.kind == ir::TM_CALL {
            for ai in 0..t.args_len {
                if operand_uses_any(b, b.oper_arg(t.args_start as usize + ai as usize), &outer_var) {
                    return false;
                }
            }
            for di in 0..t.dests_len {
                let dp = b.dest_arg(t.dests_start as usize + di as usize);
                if dp != ir::IR_NONE && place_uses_any(b, dp, &outer_var) {
                    return false;
                }
            }
        }
    }
    return stmt_count >= 2;
}

// Detect a nested `O(N^2)` range-summation loop pair (`lp_out` containing `lp_in`) reducible to a
// prefix-sum table, populating `out_arr_name` with the summed slice/array name on match.
fn check_prefix_sum_loop(
    p: &loader::Package,
    b: &ir::CoreBody,
    fns: &Vector<FnRecord>,
    def_to_fn: &Map<u64, usize>,
    ba: &BodyAnalysis,
    lp_out: &LoopInfo,
    lp_in: &LoopInfo,
    outer_written: &Vector<bool>,
    inner_written: &Vector<bool>,
    src: str,
    out_arr_name: &mut String,
) bool {
    if lp_out.kind != LOOP_LINEAR || lp_in.kind != LOOP_LINEAR || !lp_in.is_range || lp_in.ind_local == ir::IR_NONE {
        return false;
    }
    let mut outer_only = Vector::<bool>::new();
    outer_only.resize_default(ba.nb);
    for blk in 0..ba.nb {
        if lp_out.members[blk] && !lp_in.members[blk] {
            outer_only.set(blk, true);
        }
    }
    if region_mutates_memory(b, ba, &outer_only) || region_mutates_memory(b, ba, &lp_in.members) {
        return false;
    }
    if loop_has_impure_call(p, b, fns, def_to_fn, ba, &lp_in.members) {
        return false;
    }

    let outer_var = compute_outer_variant_locals(b, ba, lp_out, lp_in, inner_written);
    let init_loc = find_init_local_before_loop(
        b,
        lp_in.header,
        lp_in.ind_local,
        &lp_in.members,
        &ba.preds_off,
        &ba.preds,
    );
    let bound_is_var = lp_in.bound_local != ir::IR_NONE && outer_var[lp_in.bound_local as usize];
    let start_is_var = init_loc != ir::IR_NONE && outer_var[init_loc as usize];
    if !bound_is_var && !start_is_var {
        return false;
    }

    let mut idx_call_dst = Vector::<ir::LocalId>::new();
    let mut idx_call_arr = Vector::<ir::LocalId>::new();
    for blk in 0..ba.nb {
        if !lp_in.members[blk] || ba.cold[blk] {
            continue;
        }
        let t = b.block(blk as u32).term;
        if t.kind == ir::TM_RETURN {
            return false;
        }
        if t.kind == ir::TM_SWITCH && blk as u32 != lp_in.header {
            return false;
        }
        if t.kind == ir::TM_CALL {
            if t.callee.node == ast::NODE_NONE || t.args_len < 2 || t.dests_len == 0 {
                return false;
            }
            let cn = def_callee_short_name(p, t.callee);
            if !is_pure_index_read_name(&cn) {
                return false;
            }
            let recv = arg_underlying_local(b, b.oper_arg(t.args_start as usize), blk as u32);
            let idx_loc = unwrap_local_in_block(b, b.oper_arg(t.args_start as usize + 1), blk as u32, 0);
            if recv == ir::IR_NONE || outer_written[recv as usize] || idx_loc != lp_in.ind_local {
                return false;
            }
            let dp = b.dest_arg(t.dests_start as usize);
            if dp != ir::IR_NONE {
                idx_call_dst.push(b.place(dp).base);
                idx_call_arr.push(recv);
            }
        }
    }

    let mut found_sum = false;
    let mut arr_loc = ir::IR_NONE;
    for blk in 0..ba.nb {
        if !lp_in.members[blk] || ba.cold[blk] || blk as u32 == lp_in.header {
            continue;
        }
        let bk = b.block(blk as u32);
        let mut elem_locs = Vector::<ir::LocalId>::new();
        let mut elem_arrs = Vector::<ir::LocalId>::new();
        for ci in 0..idx_call_dst.len() {
            elem_locs.push(idx_call_dst[ci]);
            elem_arrs.push(idx_call_arr[ci]);
        }

        for k in 0..bk.stmt_len {
            let st = b.stmt(bk.stmt_start + k);
            if st.kind != ir::ST_ASSIGN {
                continue;
            }
            let dpl = b.place(st.place);
            if dpl.proj_len != 0 {
                return false;
            }
            let dst = dpl.base;
            let rv = b.rvalue(st.rvalue);

            if rv.kind == ir::RV_INTRINSIC || rv.kind == ir::RV_LEN || rv.kind == ir::RV_REF && rv.b == 0 {
                continue;
            }
            if rv.kind == ir::RV_USE || rv.kind == ir::RV_CAST {
                let op = b.operand(rv.a);
                if op.kind != ir::OP_CONST {
                    let pl = b.place(op.data);
                    let mut is_elem_read = false;
                    let mut src_arr = ir::IR_NONE;
                    for pj in 0..pl.proj_len {
                        let pr = b.proj(pl.proj_start + pj);
                        if pr.kind == ir::PJ_INDEX_OP {
                            let ix = unwrap_local_in_block(b, pr.data, blk as u32, 0);
                            if ix == lp_in.ind_local && !outer_written[pl.base as usize] {
                                is_elem_read = true;
                                src_arr = pl.base;
                            }
                        }
                    }
                    if !is_elem_read {
                        for ei in 0..elem_locs.len() {
                            if pl.base == elem_locs[ei] {
                                is_elem_read = true;
                                src_arr = elem_arrs[ei];
                                break;
                            }
                        }
                    }
                    if is_elem_read {
                        elem_locs.push(dst);
                        elem_arrs.push(src_arr);
                    } else if place_uses_any(b, op.data, &outer_var) {
                        return false;
                    }
                }
                continue;
            }
            if rv.kind == ir::RV_BINARY {
                if rv.c == tt::TokenType::Plus as u8 {
                    let la = unwrap_local_in_block(b, rv.a, blk as u32, 0);
                    let lb = unwrap_local_in_block(b, rv.b, blk as u32, 0);
                    if la == lp_in.ind_local || lb == lp_in.ind_local {
                        continue;
                    }
                    let mut elem_arr = ir::IR_NONE;
                    let mut acc_loc = ir::IR_NONE;
                    for ei in 0..elem_locs.len() {
                        if lb == elem_locs[ei] && la != ir::IR_NONE {
                            elem_arr = elem_arrs[ei];
                            acc_loc = la;
                            break;
                        }
                        if la == elem_locs[ei] && lb != ir::IR_NONE {
                            elem_arr = elem_arrs[ei];
                            acc_loc = lb;
                            break;
                        }
                    }
                    if elem_arr != ir::IR_NONE && (dst == acc_loc || b.local(dst).name_len == 0) {
                        found_sum = true;
                        arr_loc = elem_arr;
                        continue;
                    }
                }
                return false;
            }
        }
    }

    if !found_sum || arr_loc == ir::IR_NONE {
        return false;
    }
    let aname = local_name_text(b, src, arr_loc);
    *out_arr_name = if aname.len() != 0 {
        aname
    } else {
        String::from_str("arr")
    };
    return true;
}

// Pattern-match ranked functions for algorithmic and loop-level rewrite opportunities (matrix
// exponentiation, memoization, submask iteration, prefix sums, loop-invariant calls/allocations,
// and quadratic container scans), capped at 2048 (4096 with `include_std`) and sorted by rank score.
pub(module) fn collect_rewrite_suggestions(
    p: &loader::Package,
    keep: &irl::Keep,
    fns: &Vector<FnRecord>,
    ranked: &Vector<usize>,
    analyses: &Vector<BodyAnalysis>,
    edges: &Vector<CallEdge>,
    comp: &Vector<u32>,
    def_to_fn: &Map<u64, usize>,
    mod_lines: &Vector<Vector<u32>>,
    include_std: bool,
) Vector<RewriteSuggestion> {
    let mut out = Vector::<RewriteSuggestion>::new();
    let max_total: usize = if include_std {
        4096
    } else {
        2048
    };
    let mut s_raw = Vector::<u8>::new();
    let mut s_body = ir::CoreBody::new(ast::DefId { module: 0, node: ast::NODE_NONE }, 0);

    for ri in 0..ranked.len() {
        let fi = ranked[ri];
        let f = fns.at(fi);
        if !visible_fn(f, include_std) || f.nb == 0 || f.nb > 8000 {
            continue;
        }
        let ki = f.kept_idx;
        let b = keep.body_or_unpack(ki, &mut s_raw, &mut s_body);
        let ba = analyses.at(fi);
        let m = b.owner.module;
        let md = p.modules.at(m as usize);
        let src = md.source.as_str();
        let ml = mod_lines.at(m as usize);
        let fn_src_line = source_line_text(ml, src, f.line);
        let (fn_col, fn_slen) = span_col_and_len(ml, src, f.line, tok::Span {});
        let mut fn_sugs: usize = 0;

        // Pattern 1: pure branching linear recurrence reducible via O(k^3 log N) matrix exponentiation.
        if f.recursion == REC_BRANCH && f.is_pure && b.args >= 1 {
            let mut lin_ord: u64 = 0;
            if is_pure_linear_recurrence(b, src, f, edges, fi, &mut lin_ord) {
                let after_poly = Poly::log_n().scale(lin_ord * lin_ord * lin_ord);
                let bef_bo = f.incl_poly.format_big_o();
                let aft_bo = after_poly.format_big_o();
                let bef_full = f.incl_poly.format_full();
                let aft_full = after_poly.format_full();
                out.push(
                    RewriteSuggestion {
                        kind: "matrix-exponentiation",
                        reduction: "order",
                        confidence: "exact",
                        fn_idx: fi,
                        file: f.file.clone(),
                        line: f.line,
                        col: fn_col,
                        span_len: fn_slen,
                        loop_line: f.line,
                        callee_symbol: String::new(),
                        before_big_o: bef_bo.clone(),
                        after_big_o: aft_bo.clone(),
                        before_full: bef_full,
                        after_full: aft_full,
                        runtime_execs: f.rt_calls,
                        summary: format(
                            "{} is a pure order-{} linear recurrence ({} -> {})",
                            f.name.as_str(),
                            lin_ord,
                            bef_bo.as_str(),
                            aft_bo.as_str(),
                        ),
                        rewrite: format(
                            "Replace {} with {}x{} matrix exponentiation / fast doubling (O(log n) time, O(1) space)",
                            f.name.as_str(),
                            lin_ord,
                            lin_ord,
                        ),
                        src_line: fn_src_line.clone(),
                        loop_src_line: String::new(),
                        primary_label: format("pure order-{} linear recurrence ({})", lin_ord, bef_bo.as_str()),
                        loop_label: String::new(),
                        diff_lines: Vector::<String>::new(),
                        rank_score: f.incl_poly.asymptotic_rank(),
                    },
                );
                fn_sugs += 1;
            } else {
                let vn = Poly::var_n();
                let after_poly = if b.args >= 2 {
                    Poly::constant(f.nb as u64).mul(&vn).mul(&vn)
                } else {
                    Poly::constant(f.nb as u64).mul(&vn)
                };
                let bef_bo = f.incl_poly.format_big_o();
                let aft_bo = after_poly.format_big_o();
                let bef_full = f.incl_poly.format_full();
                let aft_full = after_poly.format_full();
                out.push(
                    RewriteSuggestion {
                        kind: "memoize-recursion",
                        reduction: "order",
                        confidence: "advisory",
                        fn_idx: fi,
                        file: f.file.clone(),
                        line: f.line,
                        col: fn_col,
                        span_len: fn_slen,
                        loop_line: f.line,
                        callee_symbol: String::new(),
                        before_big_o: bef_bo.clone(),
                        after_big_o: aft_bo.clone(),
                        before_full: bef_full,
                        after_full: aft_full,
                        runtime_execs: f.rt_calls,
                        summary: format(
                            "{} is pure branching recursion ({} -> {})",
                            f.name.as_str(),
                            bef_bo.as_str(),
                            aft_bo.as_str(),
                        ),
                        rewrite: format(
                            "Memoize {} by its parameter (Vector/Map cache) or convert to a bottom-up loop",
                            f.name.as_str(),
                        ),
                        src_line: fn_src_line.clone(),
                        loop_src_line: String::new(),
                        primary_label: format("pure branching recursion ({})", bef_bo.as_str()),
                        loop_label: String::new(),
                        diff_lines: Vector::<String>::new(),
                        rank_score: f.incl_poly.asymptotic_rank(),
                    },
                );
                fn_sugs += 1;
            }
        }

        if f.recursion == REC_FACTORIAL && fn_sugs < 8 {
            let vn = Poly::var_n();
            let after_poly = Poly::exp_n(2).mul(&vn).mul(&vn);
            let bef_bo = f.incl_poly.format_big_o();
            let aft_bo = after_poly.format_big_o();
            let rw = if f.rec_has_bitmask {
                format(
                    "Memoize {} over (visited_mask, current_index) in a 2^n * n Held-Karp DP table (O(n!) -> O(n^2 * 2^n))",
                    f.name.as_str(),
                )
            } else {
                format(
                    "Replace factorial recursion in {} with Held-Karp bitmask DP (O(n^2 * 2^n)), Hungarian matching (O(n^3)), or branch-and-bound pruning",
                    f.name.as_str(),
                )
            };
            out.push(
                RewriteSuggestion {
                    kind: "bitmask-dp",
                    reduction: "order",
                    confidence: "advisory",
                    fn_idx: fi,
                    file: f.file.clone(),
                    line: f.line,
                    col: fn_col,
                    span_len: fn_slen,
                    loop_line: f.line,
                    callee_symbol: String::new(),
                    before_big_o: bef_bo.clone(),
                    after_big_o: aft_bo.clone(),
                    before_full: f.incl_poly.format_full(),
                    after_full: after_poly.format_full(),
                    runtime_execs: f.rt_calls,
                    summary: format(
                        "{} has factorial recursion ({} -> {})",
                        f.name.as_str(),
                        bef_bo.as_str(),
                        aft_bo.as_str(),
                    ),
                    rewrite: rw,
                    src_line: fn_src_line.clone(),
                    loop_src_line: String::new(),
                    primary_label: format("factorial recursion ({})", bef_bo.as_str()),
                    loop_label: String::new(),
                    diff_lines: Vector::<String>::new(),
                    rank_score: f.incl_poly.asymptotic_rank(),
                },
            );
            fn_sugs += 1;
        }

        if f.recursion == REC_SUPER_EXP && fn_sugs < 8 {
            let vn = Poly::var_n();
            let after_poly = vn.mul(&vn);
            let bef_bo = f.incl_poly.format_big_o();
            let aft_bo = after_poly.format_big_o();
            let skind: str<'static> = if f.is_pure {
                "memoize-recursion"
            } else {
                "prune-backtracking"
            };
            let rw = if f.is_pure {
                format(
                    "Memoize {} over (depth, state) in an O(n^2) DP table instead of exploring all n^n tuples",
                    f.name.as_str(),
                )
            } else {
                format(
                    "Replace full-width O(n^n) recursion in {} with memoized DP over (depth, state) or constraint pruning",
                    f.name.as_str(),
                )
            };
            out.push(
                RewriteSuggestion {
                    kind: skind,
                    reduction: "order",
                    confidence: "advisory",
                    fn_idx: fi,
                    file: f.file.clone(),
                    line: f.line,
                    col: fn_col,
                    span_len: fn_slen,
                    loop_line: f.line,
                    callee_symbol: String::new(),
                    before_big_o: bef_bo.clone(),
                    after_big_o: aft_bo.clone(),
                    before_full: f.incl_poly.format_full(),
                    after_full: after_poly.format_full(),
                    runtime_execs: f.rt_calls,
                    summary: format(
                        "{} has super-exponential recursion ({} -> {})",
                        f.name.as_str(),
                        bef_bo.as_str(),
                        aft_bo.as_str(),
                    ),
                    rewrite: rw,
                    src_line: fn_src_line.clone(),
                    loop_src_line: String::new(),
                    primary_label: format("super-exponential recursion ({})", bef_bo.as_str()),
                    loop_label: String::new(),
                    diff_lines: Vector::<String>::new(),
                    rank_score: f.incl_poly.asymptotic_rank(),
                },
            );
            fn_sugs += 1;
        }

        if f.recursion == REC_IN_LOOP_CONST && fn_sugs < 8 {
            let after_poly = Poly::var_n().scale(
                if f.rec_branch_factor >= 2 {
                    f.rec_branch_factor
                } else {
                    2u64
                },
            );
            let bef_bo = f.incl_poly.format_big_o();
            let aft_bo = after_poly.format_big_o();
            let skind: str<'static> = if f.is_pure {
                "memoize-recursion"
            } else {
                "prune-backtracking"
            };
            let rw = if f.is_pure {
                format(
                    "Memoize {} by its state parameter or convert to bottom-up DP ({} -> {})",
                    f.name.as_str(),
                    bef_bo.as_str(),
                    aft_bo.as_str(),
                )
            } else {
                format(
                    "Add branch-and-bound pruning, visited memo table, or bottom-up DP to reduce {} recursion in {}",
                    bef_bo.as_str(),
                    f.name.as_str(),
                )
            };
            out.push(
                RewriteSuggestion {
                    kind: skind,
                    reduction: "order",
                    confidence: "advisory",
                    fn_idx: fi,
                    file: f.file.clone(),
                    line: f.line,
                    col: fn_col,
                    span_len: fn_slen,
                    loop_line: f.line,
                    callee_symbol: String::new(),
                    before_big_o: bef_bo.clone(),
                    after_big_o: aft_bo.clone(),
                    before_full: f.incl_poly.format_full(),
                    after_full: after_poly.format_full(),
                    runtime_execs: f.rt_calls,
                    summary: format(
                        "{} branches {}x per level inside a constant loop ({} -> {})",
                        f.name.as_str(),
                        f.rec_branch_factor,
                        bef_bo.as_str(),
                        aft_bo.as_str(),
                    ),
                    rewrite: rw,
                    src_line: fn_src_line.clone(),
                    loop_src_line: String::new(),
                    primary_label: format("{}x branching in constant loop ({})", f.rec_branch_factor, bef_bo.as_str()),
                    loop_label: String::new(),
                    diff_lines: Vector::<String>::new(),
                    rank_score: f.incl_poly.asymptotic_rank(),
                },
            );
            fn_sugs += 1;
        }

        if ba.loops.len() == 0 {
            continue;
        }

        let nloops = ba.loops.len();
        let mut loop_written = Vector::<Vector<bool>>::with_capacity(nloops);
        for li in 0..nloops {
            loop_written.push(compute_loop_written(p, b, &ba.loops.at(li).members, fns, def_to_fn));
        }

        let mut hoisted_edge = Vector::<bool>::new();
        hoisted_edge.resize_default(f.out_edges.len());

        for j in 0..f.out_edges.len() {
            if fn_sugs >= 8 {
                break;
            }
            let ei = f.out_edges[j];
            let e = edges.at(ei);
            if e.loop_depth == 0 || e.caller == e.callee {
                continue;
            }
            let callee = fns.at(e.callee);
            if !callee.is_pure {
                continue;
            }
            let t = b.block(e.block).term;
            if t.kind != ir::TM_CALL {
                continue;
            }
            if callee.pkg_kind == PKG_STD && callee.incl_poly.is_const_order() && callee.nb <= 2 {
                let short_c = def_callee_short_name(p, t.callee);
                if is_trivial_std_getter(&short_c) {
                    continue;
                }
            }
            let mut has_mut_arg = false;
            for ai in 0..t.args_len {
                let op_id = b.oper_arg(t.args_start as usize + ai as usize);
                if operand_is_mut_ref(b, op_id, e.block) {
                    has_mut_arg = true;
                    break;
                }
            }
            if has_mut_arg {
                continue;
            }

            let mut hoisted_mult = Poly::constant(1);
            let mut hoisted_any = false;
            let mut all_hoists_uncond = true;
            let mut outer_hoist_line: u32 = e.line;
            for li in 0..nloops {
                let lp = ba.loops.at(li);
                if !lp.members[e.block as usize] {
                    continue;
                }
                let wr = loop_written.at(li);
                let mut all_inv = true;
                for ai in 0..t.args_len {
                    let op_id = b.oper_arg(t.args_start as usize + ai as usize);
                    if !operand_is_invariant(b, op_id, e.block, wr, 0) {
                        all_inv = false;
                        break;
                    }
                }
                if all_inv {
                    hoisted_any = true;
                    if !block_is_unconditional_in_loop(b, lp, e.block as usize) {
                        all_hoists_uncond = false;
                    }
                    let hl = ba.blk_line[lp.header as usize];
                    if hl < outer_hoist_line {
                        outer_hoist_line = hl;
                    }
                } else {
                    let lf = loop_factor_poly(lp);
                    hoisted_mult = hoisted_mult.mul(&lf);
                }
            }
            if !hoisted_any {
                continue;
            }
            if hoisted_mult.asymptotic_rank() >= e.site_mult.asymptotic_rank() {
                continue;
            }

            let old_site = e.site_mult.mul_interproc(&callee.incl_poly);
            let new_site = hoisted_mult.mul_interproc(&callee.incl_poly);
            let mut red: str<'static> = "coefficient";
            let mut bef_poly = f.incl_poly.clone_poly();
            let mut aft_poly = poly_reduce_coeff(&f.incl_poly, &e.site_mult, 1);
            if !callee.incl_poly.is_const_order() {
                if f.recursion == REC_NONE {
                    let empty_p = Poly::zero();
                    let after_incl = recompute_incl_with_edge(fns, edges, comp, fi, ei, &hoisted_mult, null, &empty_p);
                    if after_incl.asymptotic_rank() >> 32 < f.incl_poly.asymptotic_rank() >> 32 {
                        red = "order";
                        aft_poly = after_incl;
                    } else if new_site.asymptotic_rank() >> 32 < old_site.asymptotic_rank() >> 32 {
                        red = "order";
                        bef_poly = old_site.clone_poly();
                        aft_poly = new_site.clone_poly();
                    } else {
                        aft_poly = after_incl;
                    }
                } else if new_site.asymptotic_rank() >> 32 < old_site.asymptotic_rank() >> 32 {
                    red = "order";
                    bef_poly = old_site.clone_poly();
                    aft_poly = new_site.clone_poly();
                }
            }
            if !all_hoists_uncond && red != "order" {
                continue;
            }
            hoisted_edge.set(j, true);

            let call_snip = span_snippet(src, t.span, 64);
            let expr_str = if call_snip.len() != 0 {
                call_snip
            } else {
                format("{}(...)", callee.name.as_str())
            };
            let guard_note = if !all_hoists_uncond {
                " (call is inside a branch guard: cache lazily or verify guard preconditions before hoisting)"
            } else if callee.is_const_fn {
                ""
            } else {
                " (guard with loop condition if 0 trips possible)"
            };
            let conf: str<'static> = if all_hoists_uncond {
                "exact"
            } else {
                "advisory"
            };
            let rt_execs = if e.runtime_calls > 0 {
                e.runtime_calls
            } else if f.rt_obs_max_trips > 0 {
                f.rt_obs_max_trips
            } else {
                0u64
            };
            let bef_bo = bef_poly.format_big_o();
            let aft_bo = aft_poly.format_big_o();
            let bef_full = bef_poly.format_full();
            let aft_full = aft_poly.format_full();
            let s_line_txt = source_line_text(ml, src, e.line);
            let l_line_txt = if outer_hoist_line != e.line {
                source_line_text(ml, src, outer_hoist_line)
            } else {
                String::new()
            };
            let (scol, slen) = span_col_and_len(ml, src, e.line, t.span);
            let mut dlines = Vector::<String>::new();
            if all_hoists_uncond {
                let lws = line_leading_ws(
                    if l_line_txt.len() != 0 {
                        l_line_txt.as_str()
                    } else {
                        s_line_txt.as_str()
                    },
                );
                dlines.push(format("{}+{}let _hoisted = {};", outer_hoist_line, lws, expr_str.as_str()));
                if l_line_txt.len() != 0 {
                    dlines.push(format("{}|{}", outer_hoist_line, l_line_txt.as_str()));
                }
                let repl_ln = replace_span_in_line(&s_line_txt, scol, slen, "_hoisted");
                if repl_ln.len() != 0 && repl_ln != s_line_txt {
                    if outer_hoist_line != e.line && e.line > outer_hoist_line + 1 {
                        dlines.push(String::from_str("..."));
                    }
                    dlines.push(format("{}-{}", e.line, s_line_txt.as_str()));
                    dlines.push(format("{}+{}", e.line, repl_ln.as_str()));
                }
            }
            out.push(
                RewriteSuggestion {
                    kind: "hoist-invariant-call",
                    reduction: red,
                    confidence: conf,
                    fn_idx: fi,
                    file: f.file.clone(),
                    line: e.line,
                    col: scol,
                    span_len: slen,
                    loop_line: outer_hoist_line,
                    callee_symbol: callee.symbol.clone(),
                    before_big_o: bef_bo.clone(),
                    after_big_o: aft_bo.clone(),
                    before_full: bef_full,
                    after_full: aft_full,
                    runtime_execs: rt_execs,
                    summary: format(
                        "hoist pure loop-invariant call {} in {} ({} -> {})",
                        callee.name.as_str(),
                        f.name.as_str(),
                        bef_bo.as_str(),
                        aft_bo.as_str(),
                    ),
                    rewrite: format(
                        "let _hoisted = {}; // move before loop at line {}{}",
                        expr_str.as_str(),
                        outer_hoist_line,
                        guard_note,
                    ),
                    src_line: s_line_txt,
                    loop_src_line: l_line_txt,
                    primary_label: format(
                        "pure {} call with loop-invariant arguments",
                        callee.incl_poly.format_big_o().as_str(),
                    ),
                    loop_label: format("enclosing loop (depth {})", e.loop_depth),
                    diff_lines: dlines,
                    rank_score: old_site.asymptotic_rank(),
                },
            );
            fn_sugs += 1;
        }

        for j in 0..f.out_edges.len() {
            if fn_sugs >= 8 {
                break;
            }
            if hoisted_edge[j] {
                continue;
            }
            let ei = f.out_edges[j];
            let e = edges.at(ei);
            if e.loop_depth == 0 || e.site_mult.is_const_order() || e.caller == e.callee {
                continue;
            }
            let callee = fns.at(e.callee);
            let cdom = callee.incl_poly.dominant();
            if callee.recursion != REC_NONE || cdom.nn_deg > 0 || cdom.fact_deg > 0 || cdom.exp_base >= 2 || cdom.deg != 1 {
                continue;
            }
            if is_assoc_container_file(&callee.file) || is_str_file(&callee.file) {
                continue;
            }
            if !callee.is_pure && !is_linear_lookup_name(&callee.name) {
                continue;
            }
            let c1 = Poly::constant(2);
            let setup = callee.incl_poly.clone_poly();
            let old_site = e.site_mult.mul_interproc(&callee.incl_poly);
            let new_site = e.site_mult.mul_interproc(&c1).add(&setup);
            let mut bef_poly = f.incl_poly.clone_poly();
            let mut aft_poly = new_site.clone_poly();
            if f.recursion == REC_NONE {
                let after_incl = recompute_incl_with_edge(fns, edges, comp, fi, ei, &e.site_mult, &c1, &setup);
                if after_incl.asymptotic_rank() >> 32 < f.incl_poly.asymptotic_rank() >> 32 {
                    aft_poly = after_incl;
                } else if new_site.asymptotic_rank() >> 32 < old_site.asymptotic_rank() >> 32 {
                    bef_poly = old_site.clone_poly();
                    aft_poly = new_site.clone_poly();
                } else {
                    continue;
                }
            } else {
                if new_site.asymptotic_rank() >> 32 >= old_site.asymptotic_rank() >> 32 {
                    continue;
                }
                bef_poly = old_site.clone_poly();
                aft_poly = new_site.clone_poly();
            }
            let bef_bo = bef_poly.format_big_o();
            let aft_bo = aft_poly.format_big_o();
            let bef_full = bef_poly.format_full();
            let aft_full = aft_poly.format_full();
            let mut outer_line = e.line;
            for li in 0..nloops {
                if ba.loops.at(li).members[e.block as usize] {
                    let hl = ba.blk_line[ba.loops.at(li).header as usize];
                    if hl < outer_line {
                        outer_line = hl;
                    }
                }
            }
            let t = b.block(e.block).term;
            let s_line_txt = source_line_text(ml, src, e.line);
            let l_line_txt = if outer_line != e.line {
                source_line_text(ml, src, outer_line)
            } else {
                String::new()
            };
            let (scol, slen) = span_col_and_len(ml, src, e.line, t.span);
            out.push(
                RewriteSuggestion {
                    kind: "index-linear-lookup",
                    reduction: "order",
                    confidence: "advisory",
                    fn_idx: fi,
                    file: f.file.clone(),
                    line: e.line,
                    col: scol,
                    span_len: slen,
                    loop_line: outer_line,
                    callee_symbol: callee.symbol.clone(),
                    before_big_o: bef_bo.clone(),
                    after_big_o: aft_bo.clone(),
                    before_full: bef_full,
                    after_full: aft_full,
                    runtime_execs: e.runtime_calls,
                    summary: format(
                        "replace {} call to {} inside loop with indexed lookup ({} -> {})",
                        callee.incl_poly.format_big_o().as_str(),
                        callee.name.as_str(),
                        bef_bo.as_str(),
                        aft_bo.as_str(),
                    ),
                    rewrite: format(
                        "Build a Map/Set (or sort + binary search) before loop at line {}, then query in O(1)/O(log n)",
                        outer_line,
                    ),
                    src_line: s_line_txt,
                    loop_src_line: l_line_txt,
                    primary_label: format("O(n) call repeated on every iteration"),
                    loop_label: format("enclosing loop (depth {})", e.loop_depth),
                    diff_lines: Vector::<String>::new(),
                    rank_score: old_site.asymptotic_rank(),
                },
            );
            fn_sugs += 1;
        }

        let mut inner_handled = Vector::<bool>::new();
        inner_handled.resize_default(nloops);
        let mut emitted_sos = false;
        let mut emitted_mitm = false;

        for li in 0..nloops {
            if fn_sugs >= 8 {
                break;
            }
            let lp_in = ba.loops.at(li);
            if lp_in.kind == LOOP_CONST {
                continue;
            }
            let in_line = ba.blk_line[lp_in.header as usize];
            let in_rt = if f.rt_exact_blocks && lp_in.header as usize < f.rt_block_counts.len() {
                f.rt_block_counts[lp_in.header as usize]
            } else {
                0u64
            };

            let mut best_out: i64 = -1;
            let mut best_out_size: usize = ba.nb + 1;
            for lj in 0..nloops {
                if lj == li {
                    continue;
                }
                let lp_out = ba.loops.at(lj);
                if lp_out.kind == LOOP_CONST || !lp_out.members[lp_in.header as usize] {
                    continue;
                }
                let mut sz: usize = 0;
                for bk_i in 0..ba.nb {
                    if lp_out.members[bk_i] {
                        sz += 1;
                    }
                }
                if sz < best_out_size {
                    best_out_size = sz;
                    best_out = lj as i64;
                }
            }

            if best_out >= 0 {
                let out_idx = best_out as usize;
                let lp_out = ba.loops.at(out_idx);
                let out_line = ba.blk_line[lp_out.header as usize];

                if lp_out.kind == LOOP_EXP2 && lp_in.kind == LOOP_EXP2 {
                    inner_handled.set(li, true);
                    if loop_has_submask_guard(b, ba, lp_in, lp_out.ind_local, lp_in.ind_local) {
                        let after_p = poly_replace_exp_base(&f.incl_poly, 4, 3);
                        let m1n = local_name_text(b, src, lp_out.ind_local);
                        let m2n = local_name_text(b, src, lp_in.ind_local);
                        let m1s = if m1n.len() != 0 {
                            m1n.as_str()
                        } else {
                            "mask"
                        };
                        let m2s = if m2n.len() != 0 {
                            m2n.as_str()
                        } else {
                            "sub"
                        };
                        let bef_bo = f.incl_poly.format_big_o();
                        let aft_bo = after_p.format_big_o();
                        let s_line_txt = source_line_text(ml, src, in_line);
                        let l_line_txt = if out_line != in_line {
                            source_line_text(ml, src, out_line)
                        } else {
                            String::new()
                        };
                        let (scol, slen) = span_col_and_len(ml, src, in_line, tok::Span { start: 0, end: 0 });
                        let iws = line_leading_ws(&s_line_txt);
                        let mut dlines = Vector::<String>::new();
                        if s_line_txt.len() != 0 {
                            dlines.push(format("{}-{}", in_line, s_line_txt.as_str()));
                        }
                        dlines.push(
                            format(
                                "{}+{}let mut {} = {}; while {} > 0 {{ ...; {} = ({} - 1) & {}; }}",
                                in_line,
                                iws,
                                m2s,
                                m1s,
                                m2s,
                                m2s,
                                m2s,
                                m1s,
                            ),
                        );
                        out.push(
                            RewriteSuggestion {
                                kind: "submask-iteration",
                                reduction: "order",
                                confidence: "exact",
                                fn_idx: fi,
                                file: f.file.clone(),
                                line: in_line,
                                col: scol,
                                span_len: slen,
                                loop_line: out_line,
                                callee_symbol: String::new(),
                                before_big_o: bef_bo.clone(),
                                after_big_o: aft_bo.clone(),
                                before_full: f.incl_poly.format_full(),
                                after_full: after_p.format_full(),
                                runtime_execs: in_rt,
                                summary: format(
                                    "replace inner 0..(1<<n) submask filter in {} with direct submask loop ({} -> {})",
                                    f.name.as_str(),
                                    bef_bo.as_str(),
                                    aft_bo.as_str(),
                                ),
                                rewrite: format(
                                    "let mut {} = {}; while {} > 0 {{ ...; {} = ({} - 1) & {}; }} // replace inner loop at line {}",
                                    m2s,
                                    m1s,
                                    m2s,
                                    m2s,
                                    m2s,
                                    m1s,
                                    in_line,
                                ),
                                src_line: s_line_txt,
                                loop_src_line: l_line_txt,
                                primary_label: String::from_str("scans all 2^n masks and filters for submasks"),
                                loop_label: String::from_str("outer 0..(1<<n) bitmask loop"),
                                diff_lines: dlines,
                                rank_score: f.incl_poly.asymptotic_rank(),
                            },
                        );
                        fn_sugs += 1;
                    }
                    if !emitted_sos && fn_sugs < 8 && !loop_has_impure_call(p, b, fns, def_to_fn, ba, &lp_in.members) {
                        let vn = Poly::var_n();
                        let after_p = Poly::exp_n(2).mul(&vn);
                        let bef_bo = f.incl_poly.format_big_o();
                        let aft_bo = after_p.format_big_o();
                        let s_line_txt = source_line_text(ml, src, in_line);
                        let l_line_txt = if out_line != in_line {
                            source_line_text(ml, src, out_line)
                        } else {
                            String::new()
                        };
                        let (scol, slen) = span_col_and_len(ml, src, in_line, tok::Span { start: 0, end: 0 });
                        out.push(
                            RewriteSuggestion {
                                kind: "sos-dp",
                                reduction: "order",
                                confidence: "advisory",
                                fn_idx: fi,
                                file: f.file.clone(),
                                line: in_line,
                                col: scol,
                                span_len: slen,
                                loop_line: out_line,
                                callee_symbol: String::new(),
                                before_big_o: bef_bo.clone(),
                                after_big_o: aft_bo.clone(),
                                before_full: f.incl_poly.format_full(),
                                after_full: after_p.format_full(),
                                runtime_execs: in_rt,
                                summary: format(
                                    "nested bitmask loops in {} ({} -> {} via SOS DP)",
                                    f.name.as_str(),
                                    bef_bo.as_str(),
                                    aft_bo.as_str(),
                                ),
                                rewrite: format(
                                    "If loop at line {} folds associative values over submasks, replace with Sum-over-Subsets DP: `for bit in 0..n {{ for mask in 0..(1 << n) {{ if (mask & (1 << bit)) != 0 {{ dp[mask] += dp[mask ^ (1 << bit)]; }} }} }}`",
                                    in_line,
                                ),
                                src_line: s_line_txt,
                                loop_src_line: l_line_txt,
                                primary_label: String::from_str("inner 0..(1<<n) loop"),
                                loop_label: String::from_str("outer 0..(1<<n) loop"),
                                diff_lines: Vector::<String>::new(),
                                rank_score: f.incl_poly.asymptotic_rank(),
                            },
                        );
                        emitted_sos = true;
                        fn_sugs += 1;
                    }
                    continue;
                }

                if lp_out.kind == LOOP_EXP2 && lp_in.kind == LOOP_SUBMASK && lp_in.submask_of == lp_out.ind_local {
                    inner_handled.set(li, true);
                    if !emitted_sos && !loop_has_impure_call(p, b, fns, def_to_fn, ba, &lp_in.members) {
                        let vn = Poly::var_n();
                        let after_p = Poly::exp_n(2).mul(&vn);
                        let bef_bo = f.incl_poly.format_big_o();
                        let aft_bo = after_p.format_big_o();
                        let s_line_txt = source_line_text(ml, src, in_line);
                        let l_line_txt = if out_line != in_line {
                            source_line_text(ml, src, out_line)
                        } else {
                            String::new()
                        };
                        let (scol, slen) = span_col_and_len(ml, src, in_line, tok::Span { start: 0, end: 0 });
                        out.push(
                            RewriteSuggestion {
                                kind: "sos-dp",
                                reduction: "order",
                                confidence: "advisory",
                                fn_idx: fi,
                                file: f.file.clone(),
                                line: in_line,
                                col: scol,
                                span_len: slen,
                                loop_line: out_line,
                                callee_symbol: String::new(),
                                before_big_o: bef_bo.clone(),
                                after_big_o: aft_bo.clone(),
                                before_full: f.incl_poly.format_full(),
                                after_full: after_p.format_full(),
                                runtime_execs: in_rt,
                                summary: format(
                                    "submask enumeration in {} ({} -> {} via SOS DP)",
                                    f.name.as_str(),
                                    bef_bo.as_str(),
                                    aft_bo.as_str(),
                                ),
                                rewrite: format(
                                    "If submask loop at line {} computes an associative sum/min/max over dp[sub], use Sum-over-Subsets (SOS) DP (O(3^n) -> O(n * 2^n))",
                                    in_line,
                                ),
                                src_line: s_line_txt,
                                loop_src_line: l_line_txt,
                                primary_label: String::from_str("inner submask loop (total O(3^n))"),
                                loop_label: String::from_str("outer 0..(1<<n) loop"),
                                diff_lines: Vector::<String>::new(),
                                rank_score: f.incl_poly.asymptotic_rank(),
                            },
                        );
                        emitted_sos = true;
                        fn_sugs += 1;
                    }
                    continue;
                }

                if !inner_handled[li] && check_invariant_inner_loop(
                    p,
                    b,
                    fns,
                    def_to_fn,
                    ba,
                    lp_out,
                    lp_in,
                    loop_written.at(li),
                ) {
                    let after_p = if lp_out.kind == LOOP_EXP2 {
                        poly_replace_exp_base(&f.incl_poly, f.incl_poly.dominant().exp_base, 0)
                    } else {
                        poly_div_n(&f.incl_poly)
                    };
                    if after_p.asymptotic_rank() >> 32 < f.incl_poly.asymptotic_rank() >> 32 {
                        inner_handled.set(li, true);
                        let bef_bo = f.incl_poly.format_big_o();
                        let aft_bo = after_p.format_big_o();
                        let s_line_txt = source_line_text(ml, src, in_line);
                        let l_line_txt = if out_line != in_line {
                            source_line_text(ml, src, out_line)
                        } else {
                            String::new()
                        };
                        let (scol, slen) = span_col_and_len(ml, src, in_line, tok::Span { start: 0, end: 0 });
                        out.push(
                            RewriteSuggestion {
                                kind: "hoist-invariant-loop",
                                reduction: "order",
                                confidence: "exact",
                                fn_idx: fi,
                                file: f.file.clone(),
                                line: in_line,
                                col: scol,
                                span_len: slen,
                                loop_line: out_line,
                                callee_symbol: String::new(),
                                before_big_o: bef_bo.clone(),
                                after_big_o: aft_bo.clone(),
                                before_full: f.incl_poly.format_full(),
                                after_full: after_p.format_full(),
                                runtime_execs: in_rt,
                                summary: format(
                                    "hoist loop-independent inner loop in {} ({} -> {})",
                                    f.name.as_str(),
                                    bef_bo.as_str(),
                                    aft_bo.as_str(),
                                ),
                                rewrite: format(
                                    "Move inner loop at line {} before outer loop at line {} (reads zero outer-loop variables)",
                                    in_line,
                                    out_line,
                                ),
                                src_line: s_line_txt,
                                loop_src_line: l_line_txt,
                                primary_label: String::from_str("inner loop reads no outer-loop variables"),
                                loop_label: String::from_str("outer loop"),
                                diff_lines: Vector::<String>::new(),
                                rank_score: f.incl_poly.asymptotic_rank(),
                            },
                        );
                        fn_sugs += 1;
                        continue;
                    }
                }

                let mut arr_name = String::new();
                if !inner_handled[li] && check_prefix_sum_loop(
                    p,
                    b,
                    fns,
                    def_to_fn,
                    ba,
                    lp_out,
                    lp_in,
                    loop_written.at(out_idx),
                    loop_written.at(li),
                    src,
                    &mut arr_name,
                ) {
                    let after_p = poly_div_n(&f.incl_poly);
                    if after_p.asymptotic_rank() >> 32 < f.incl_poly.asymptotic_rank() >> 32 {
                        inner_handled.set(li, true);
                        let bef_bo = f.incl_poly.format_big_o();
                        let aft_bo = after_p.format_big_o();
                        let s_line_txt = source_line_text(ml, src, in_line);
                        let l_line_txt = if out_line != in_line {
                            source_line_text(ml, src, out_line)
                        } else {
                            String::new()
                        };
                        let (scol, slen) = span_col_and_len(ml, src, in_line, tok::Span { start: 0, end: 0 });
                        out.push(
                            RewriteSuggestion {
                                kind: "prefix-sum",
                                reduction: "order",
                                confidence: "exact",
                                fn_idx: fi,
                                file: f.file.clone(),
                                line: in_line,
                                col: scol,
                                span_len: slen,
                                loop_line: out_line,
                                callee_symbol: String::new(),
                                before_big_o: bef_bo.clone(),
                                after_big_o: aft_bo.clone(),
                                before_full: f.incl_poly.format_full(),
                                after_full: after_p.format_full(),
                                runtime_execs: in_rt,
                                summary: format(
                                    "replace inner range-sum loop over `{}` in {} with prefix sums ({} -> {})",
                                    arr_name.as_str(),
                                    f.name.as_str(),
                                    bef_bo.as_str(),
                                    aft_bo.as_str(),
                                ),
                                rewrite: format(
                                    "Precompute `pref[k + 1] = pref[k] + {}[k]` once in O(n) before loop at line {}, then replace loop at line {} with `pref[hi] - pref[lo]`",
                                    arr_name.as_str(),
                                    out_line,
                                    in_line,
                                ),
                                src_line: s_line_txt,
                                loop_src_line: l_line_txt,
                                primary_label: format("O(n) range sum over immutable `{}`", arr_name.as_str()),
                                loop_label: String::from_str("enclosing loop"),
                                diff_lines: Vector::<String>::new(),
                                rank_score: f.incl_poly.asymptotic_rank(),
                            },
                        );
                        fn_sugs += 1;
                        continue;
                    }
                }
            }

            if !emitted_mitm && lp_in.kind == LOOP_EXP2 && fn_sugs < 8 {
                let dom = f.incl_poly.dominant();
                if dom.nn_deg == 0 && dom.fact_deg == 0 && dom.exp_base == 2 && !loop_has_impure_call(
                    p,
                    b,
                    fns,
                    def_to_fn,
                    ba,
                    &lp_in.members,
                ) {
                    let bef_bo = f.incl_poly.format_big_o();
                    let aft_bo = if dom.deg == 0 {
                        String::from_str("O(2^(n/2))")
                    } else if dom.deg == 1 {
                        String::from_str("O(n * 2^(n/2))")
                    } else {
                        format("O(n^{} * 2^(n/2))", dom.deg)
                    };
                    let aft_full = if dom.deg == 0 {
                        String::from_str("2^(n/2)")
                    } else if dom.deg == 1 {
                        String::from_str("n*2^(n/2)")
                    } else {
                        format("n^{}*2^(n/2)", dom.deg)
                    };
                    let s_line_txt = source_line_text(ml, src, in_line);
                    let (scol, slen) = span_col_and_len(ml, src, in_line, tok::Span { start: 0, end: 0 });
                    out.push(
                        RewriteSuggestion {
                            kind: "meet-in-the-middle",
                            reduction: "order",
                            confidence: "advisory",
                            fn_idx: fi,
                            file: f.file.clone(),
                            line: in_line,
                            col: scol,
                            span_len: slen,
                            loop_line: in_line,
                            callee_symbol: String::new(),
                            before_big_o: bef_bo.clone(),
                            after_big_o: aft_bo.clone(),
                            before_full: f.incl_poly.format_full(),
                            after_full: aft_full,
                            runtime_execs: in_rt,
                            summary: format(
                                "exponential subset loop 0..(1<<n) in {} ({} -> {})",
                                f.name.as_str(),
                                bef_bo.as_str(),
                                aft_bo.as_str(),
                            ),
                            rewrite: format(
                                "Split the n items into two halves of n/2 at line {} (meet-in-the-middle: {}) or use value-indexed DP (O(n * W)) if sums are bounded",
                                in_line,
                                aft_bo.as_str(),
                            ),
                            src_line: s_line_txt,
                            loop_src_line: String::new(),
                            primary_label: String::from_str("enumerates all 2^n subsets"),
                            loop_label: String::new(),
                            diff_lines: Vector::<String>::new(),
                            rank_score: f.incl_poly.asymptotic_rank(),
                        },
                    );
                    emitted_mitm = true;
                    fn_sugs += 1;
                }
            }
        }

        for li in 0..nloops {
            if fn_sugs >= 8 {
                break;
            }
            let lp = ba.loops.at(li);
            if lp.kind == LOOP_CONST {
                continue;
            }
            let wr = loop_written.at(li);
            let hline = ba.blk_line[lp.header as usize];
            let lmult = loop_factor_poly(lp);
            let l_line_txt_hdr = source_line_text(ml, src, hline);

            let mut has_range = false;
            let mut range_bound_str = String::new();
            for ri in 0..b.ranges.len() {
                let rl = b.ranges.at(ri);
                if rl.head == lp.header {
                    has_range = true;
                    if rl.end_k != ir::IR_NONE {
                        let mut ev: i64 = 0;
                        if b.constant(rl.end_k).int_value(src, &mut ev) && ev > 0 {
                            range_bound_str = format("{}", ev);
                        }
                    } else if rl.end_pl != ir::IR_NONE {
                        let epl = b.place(rl.end_pl);
                        let nm = local_name_text(b, src, epl.base);
                        if nm.len() != 0 {
                            range_bound_str = nm;
                        }
                    }
                    break;
                }
            }
            if has_range && range_bound_str.len() == 0 {
                range_bound_str = extract_range_bound_from_line(&l_line_txt_hdr);
            }

            let mut prealloc_seen = Vector::<ir::LocalId>::new();
            let mut contains_recv = Vector::<ir::LocalId>::new();
            let mut contains_key = Vector::<ir::LocalId>::new();
            let mut contains_line = Vector::<u32>::new();
            let mut emitted_dedup = false;
            let mut emitted_inv_expr = false;
            let mut emitted_bounds = false;
            let mut emitted_std_scan = false;

            for blk in 0..ba.nb {
                if !lp.members[blk] || ba.cold[blk] || fn_sugs >= 8 {
                    continue;
                }
                let bk = b.block(blk as u32);
                let blk_rt = if f.rt_exact_blocks && blk < f.rt_block_counts.len() {
                    f.rt_block_counts[blk]
                } else {
                    0u64
                };

                for k in 0..bk.stmt_len {
                    let st = b.stmt(bk.stmt_start + k);
                    if st.kind != ir::ST_ASSIGN {
                        continue;
                    }
                    let rv = b.rvalue(st.rvalue);
                    if !emitted_inv_expr && rv.kind == ir::RV_BINARY && (rv.c == tt::TokenType::Slash as u8 || rv.c == tt::TokenType::Percent as u8) && is_innermost_loop_for_block(
                        ba,
                        li,
                        blk,
                    ) && block_is_unconditional_in_loop(b, lp, blk) {
                        let opa = b.operand(rv.a);
                        let opb = b.operand(rv.b);
                        let both_const = opa.kind == ir::OP_CONST && opb.kind == ir::OP_CONST;
                        if !both_const && operand_is_invariant(b, rv.a, blk as u32, wr, 0) && operand_is_invariant(
                            b,
                            rv.b,
                            blk as u32,
                            wr,
                            0,
                        ) {
                            let sline = if st.span.end > st.span.start {
                                span_line(ml, src.len(), st.span)
                            } else {
                                ba.blk_line[blk]
                            };
                            let snip = span_snippet(src, st.span, 56);
                            let expr_s = if snip.len() != 0 {
                                snip
                            } else {
                                String::from_str("<invariant div/rem>")
                            };
                            let mut div_c: i64 = 0;
                            let safe_const_div = operand_const_int(b, src, rv.b, blk as u32, &mut div_c) && div_c != 0 && div_c != -1;
                            let div_note = if safe_const_div {
                                ""
                            } else {
                                " (ensure divisor != 0 if loop may execute 0 times)"
                            };
                            let c1 = Poly::constant(1);
                            let after_p = poly_reduce_coeff(&f.incl_poly, ba.blk_mult.at(blk), 1).add(&c1);
                            let bo = f.incl_poly.format_big_o();
                            let s_line_txt = source_line_text(ml, src, sline);
                            let l_line_txt = if hline != sline {
                                l_line_txt_hdr.clone()
                            } else {
                                String::new()
                            };
                            let (scol, slen) = span_col_and_len(ml, src, sline, st.span);
                            let lws = line_leading_ws(
                                if l_line_txt.len() != 0 {
                                    l_line_txt.as_str()
                                } else {
                                    s_line_txt.as_str()
                                },
                            );
                            let mut dlines = Vector::<String>::new();
                            dlines.push(format("{}+{}let _inv = {};", hline, lws, expr_s.as_str()));
                            if l_line_txt.len() != 0 {
                                dlines.push(format("{}|{}", hline, l_line_txt.as_str()));
                            }
                            let repl_ln = replace_span_in_line(&s_line_txt, scol, slen, "_inv");
                            if repl_ln.len() != 0 && repl_ln != s_line_txt {
                                if hline != sline && sline > hline + 1 {
                                    dlines.push(String::from_str("..."));
                                }
                                dlines.push(format("{}-{}", sline, s_line_txt.as_str()));
                                dlines.push(format("{}+{}", sline, repl_ln.as_str()));
                            }
                            out.push(
                                RewriteSuggestion {
                                    kind: "hoist-invariant-expr",
                                    reduction: "coefficient",
                                    confidence: "exact",
                                    fn_idx: fi,
                                    file: f.file.clone(),
                                    line: sline,
                                    col: scol,
                                    span_len: slen,
                                    loop_line: hline,
                                    callee_symbol: String::new(),
                                    before_big_o: bo.clone(),
                                    after_big_o: bo,
                                    before_full: f.incl_poly.format_full(),
                                    after_full: after_p.format_full(),
                                    runtime_execs: blk_rt,
                                    summary: format(
                                        "hoist loop-invariant division/remainder in {} (-1 expensive op/iter)",
                                        f.name.as_str(),
                                    ),
                                    rewrite: format(
                                        "let _inv = {}; // move before loop at line {}{}",
                                        expr_s.as_str(),
                                        hline,
                                        div_note,
                                    ),
                                    src_line: s_line_txt,
                                    loop_src_line: l_line_txt,
                                    primary_label: String::from_str("loop-invariant div/rem recomputed every iteration"),
                                    loop_label: String::from_str("enclosing loop"),
                                    diff_lines: dlines,
                                    rank_score: ba.blk_mult.at(blk).asymptotic_rank(),
                                },
                            );
                            emitted_inv_expr = true;
                            fn_sugs += 1;
                        }
                    }
                    if !emitted_bounds && rv.kind == ir::RV_INTRINSIC && (rv.c == ir::IN_BOUNDS || rv.c == ir::IN_RANGE_BOUNDS) {
                        let sline = if st.span.end > st.span.start {
                            span_line(ml, src.len(), st.span)
                        } else {
                            ba.blk_line[blk]
                        };
                        let after_p = poly_reduce_coeff(&f.incl_poly, ba.blk_mult.at(blk), 1);
                        let bo = f.incl_poly.format_big_o();
                        let s_line_txt = source_line_text(ml, src, sline);
                        let l_line_txt = if hline != sline {
                            l_line_txt_hdr.clone()
                        } else {
                            String::new()
                        };
                        let (scol, slen) = span_col_and_len(ml, src, sline, st.span);
                        out.push(
                            RewriteSuggestion {
                                kind: "discharge-bounds-check",
                                reduction: "coefficient",
                                confidence: "advisory",
                                fn_idx: fi,
                                file: f.file.clone(),
                                line: sline,
                                col: scol,
                                span_len: slen,
                                loop_line: hline,
                                callee_symbol: String::new(),
                                before_big_o: bo.clone(),
                                after_big_o: bo,
                                before_full: f.incl_poly.format_full(),
                                after_full: after_p.format_full(),
                                runtime_execs: blk_rt,
                                summary: format(
                                    "unproven bounds check inside loop in {} (-1 branch/iter)",
                                    f.name.as_str(),
                                ),
                                rewrite: format(
                                    "Bound loop at line {} with `for i in 0..container.len()` or add `requires` so the prover eliminates IN_BOUNDS",
                                    hline,
                                ),
                                src_line: s_line_txt,
                                loop_src_line: l_line_txt,
                                primary_label: String::from_str("bounds check remains in post-opt loop"),
                                loop_label: String::from_str("enclosing loop"),
                                diff_lines: Vector::<String>::new(),
                                rank_score: ba.blk_mult.at(blk).asymptotic_rank(),
                            },
                        );
                        emitted_bounds = true;
                        fn_sugs += 1;
                    }
                }

                let t = bk.term;
                if t.kind != ir::TM_CALL || t.callee.node == ast::NODE_NONE {
                    continue;
                }
                let cname = def_callee_short_name(p, t.callee);
                let cs = cname.as_str();
                let sline = if t.span.end > t.span.start {
                    span_line(ml, src.len(), t.span)
                } else {
                    ba.blk_line[blk]
                };

                let cfile = if t.callee.module as usize < p.modules.len() {
                    p.modules.at(t.callee.module as usize).file.as_str()
                } else {
                    ""
                };
                let is_assoc_container = is_assoc_container_file(cfile);
                if !emitted_std_scan && !is_assoc_container && !is_str_file(cfile) && is_linear_lookup_name(cs) && t.args_len >= 2 {
                    let r0 = arg_underlying_local(b, b.oper_arg(t.args_start as usize), blk as u32);
                    if r0 != ir::IR_NONE && !wr[r0 as usize] {
                        let vn = Poly::var_n();
                        let scan_cost = ba.blk_mult.at(blk).mul(&vn);
                        let mut bef_poly = f.incl_poly.add(&scan_cost);
                        let mut aft_poly = f.incl_poly.add(&vn);
                        if bef_poly.asymptotic_rank() >> 32 == aft_poly.asymptotic_rank() >> 32 {
                            bef_poly = scan_cost;
                            aft_poly = ba.blk_mult.at(blk).clone_poly();
                        }
                        if bef_poly.asymptotic_rank() >> 32 > aft_poly.asymptotic_rank() >> 32 {
                            let bef_bo = bef_poly.format_big_o();
                            let aft_bo = aft_poly.format_big_o();
                            let coll_name = local_name_text(b, src, r0);
                            let s_line_txt = source_line_text(ml, src, sline);
                            let l_line_txt = if hline != sline {
                                l_line_txt_hdr.clone()
                            } else {
                                String::new()
                            };
                            let (scol, slen) = span_col_and_len(ml, src, sline, t.span);
                            let rw_txt = if coll_name.len() != 0 {
                                format(
                                    "Index `{}` into a Set/Map before loop at line {} to turn O(n) `{}` into O(1)",
                                    coll_name.as_str(),
                                    hline,
                                    cs,
                                )
                            } else {
                                format(
                                    "Index the searched collection into a Set/Map before loop at line {} to turn O(n) lookup into O(1)",
                                    hline,
                                )
                            };
                            let plab = if coll_name.len() != 0 {
                                format("O(n) linear `{}` scan on `{}` per iteration", cs, coll_name.as_str())
                            } else {
                                format("O(n) linear `{}` scan per iteration", cs)
                            };
                            out.push(
                                RewriteSuggestion {
                                    kind: "index-linear-lookup",
                                    reduction: "order",
                                    confidence: "advisory",
                                    fn_idx: fi,
                                    file: f.file.clone(),
                                    line: sline,
                                    col: scol,
                                    span_len: slen,
                                    loop_line: hline,
                                    callee_symbol: String::new(),
                                    before_big_o: bef_bo.clone(),
                                    after_big_o: aft_bo.clone(),
                                    before_full: bef_poly.format_full(),
                                    after_full: aft_poly.format_full(),
                                    runtime_execs: blk_rt,
                                    summary: format(
                                        "repeated linear `{}` lookup inside loop in {} ({} -> {})",
                                        cs,
                                        f.name.as_str(),
                                        bef_bo.as_str(),
                                        aft_bo.as_str(),
                                    ),
                                    rewrite: rw_txt,
                                    src_line: s_line_txt,
                                    loop_src_line: l_line_txt,
                                    primary_label: plab,
                                    loop_label: String::from_str("enclosing loop"),
                                    diff_lines: Vector::<String>::new(),
                                    rank_score: bef_poly.asymptotic_rank(),
                                },
                            );
                            emitted_std_scan = true;
                            fn_sugs += 1;
                        }
                    }
                }

                if has_range && range_bound_str.len() != 0 && is_push_grow_name(cs) && is_reservable_container_file(
                    cfile,
                ) && t.args_len >= 2 && is_innermost_loop_for_block(ba, li, blk) {
                    let recv = arg_underlying_local(b, b.oper_arg(t.args_start as usize), blk as u32);
                    if recv != ir::IR_NONE && local_defined_outside_loop(b, &lp.members, recv) && !container_cleared_in_loop(
                        p,
                        b,
                        &lp.members,
                        recv,
                    ) {
                        let vname = local_name_text(b, src, recv);
                        let mut seen = false;
                        for pi in 0..prealloc_seen.len() {
                            if prealloc_seen[pi] == recv {
                                seen = true;
                                break;
                            }
                        }
                        if !seen && vname.len() != 0 && !container_preallocated_outside_loop(p, b, &lp.members, recv) {
                            prealloc_seen.push(recv);
                            let bstr = range_bound_str.as_str();
                            let uncond = block_is_unconditional_in_loop(b, lp, blk);
                            let c1 = Poly::constant(1);
                            let after_p = poly_reduce_coeff(&f.incl_poly, &lmult, 1).add(&c1);
                            let bo = f.incl_poly.format_big_o();
                            let s_line_txt = source_line_text(ml, src, sline);
                            let l_line_txt = if hline != sline {
                                l_line_txt_hdr.clone()
                            } else {
                                String::new()
                            };
                            let (scol, slen) = span_col_and_len(ml, src, sline, t.span);
                            let lws = line_leading_ws(
                                if l_line_txt.len() != 0 {
                                    l_line_txt.as_str()
                                } else {
                                    s_line_txt.as_str()
                                },
                            );
                            let mut dlines = Vector::<String>::new();
                            if uncond {
                                dlines.push(format("{}+{}{}.reserve({});", hline, lws, vname.as_str(), bstr));
                                if l_line_txt.len() != 0 {
                                    dlines.push(format("{}|{}", hline, l_line_txt.as_str()));
                                }
                            }
                            let conf = if uncond {
                                "exact"
                            } else {
                                "advisory"
                            };
                            let rw_txt = if uncond {
                                format("{}.reserve({}); // insert before loop at line {}", vname.as_str(), bstr, hline)
                            } else {
                                format(
                                    "If most iterations push, call `{}.reserve({})` before loop at line {} (conditional push; full reserve may over-allocate)",
                                    vname.as_str(),
                                    bstr,
                                    hline,
                                )
                            };
                            let plab = if uncond {
                                format("grows `{}` on every iteration without prior reserve", vname.as_str())
                            } else {
                                format("conditionally grows `{}` without prior reserve", vname.as_str())
                            };
                            out.push(
                                RewriteSuggestion {
                                    kind: "preallocate-loop",
                                    reduction: "coefficient",
                                    confidence: conf,
                                    fn_idx: fi,
                                    file: f.file.clone(),
                                    line: sline,
                                    col: scol,
                                    span_len: slen,
                                    loop_line: hline,
                                    callee_symbol: String::new(),
                                    before_big_o: bo.clone(),
                                    after_big_o: bo,
                                    before_full: f.incl_poly.format_full(),
                                    after_full: after_p.format_full(),
                                    runtime_execs: blk_rt,
                                    summary: format(
                                        "preallocate `{}` before counted loop in {} (eliminates geometric reallocations)",
                                        vname.as_str(),
                                        f.name.as_str(),
                                    ),
                                    rewrite: rw_txt,
                                    src_line: s_line_txt,
                                    loop_src_line: l_line_txt,
                                    primary_label: plab,
                                    loop_label: format("counted loop (bound `{}`)", bstr),
                                    diff_lines: dlines,
                                    rank_score: ba.blk_mult.at(blk).asymptotic_rank(),
                                },
                            );
                            fn_sugs += 1;
                        }
                    }
                }

                if !emitted_dedup && t.args_len >= 2 {
                    let r0 = arg_underlying_local(b, b.oper_arg(t.args_start as usize), blk as u32);
                    let k0 = arg_underlying_local(b, b.oper_arg(t.args_start as usize + 1), blk as u32);
                    if r0 != ir::IR_NONE && k0 != ir::IR_NONE {
                        if cs == "contains_key" {
                            contains_recv.push(r0);
                            contains_key.push(k0);
                            contains_line.push(sline);
                        } else if cs == "get" || cs == "get_mut" || cs == "insert" || cs == "remove" {
                            for ci in 0..contains_recv.len() {
                                if contains_recv[ci] == r0 && contains_key[ci] == k0 && contains_line[ci] <= sline {
                                    let mname = local_name_text(b, src, r0);
                                    let kname = local_name_text(b, src, k0);
                                    let mn = if mname.len() != 0 {
                                        mname.as_str()
                                    } else {
                                        "map"
                                    };
                                    let kn = if kname.len() != 0 {
                                        kname.as_str()
                                    } else {
                                        "key"
                                    };
                                    let after_p = poly_reduce_coeff(&f.incl_poly, ba.blk_mult.at(blk), 1);
                                    let bo = f.incl_poly.format_big_o();
                                    let first_ln = contains_line[ci];
                                    let s_line_txt = source_line_text(ml, src, sline);
                                    let l_line_txt = if first_ln != 0 && first_ln != sline {
                                        source_line_text(ml, src, first_ln)
                                    } else if hline != sline {
                                        l_line_txt_hdr.clone()
                                    } else {
                                        String::new()
                                    };
                                    let ctx_ln = if first_ln != 0 && first_ln != sline {
                                        first_ln
                                    } else {
                                        hline
                                    };
                                    let (scol, slen) = span_col_and_len(ml, src, sline, t.span);
                                    let single_expr = if cs == "get" {
                                        format("if let Some(v) = {}.get(&{})", mn, kn)
                                    } else if cs == "get_mut" {
                                        format("if let Some(v) = {}.get_mut(&{})", mn, kn)
                                    } else if cs == "remove" {
                                        format("if let Some(v) = {}.remove(&{})", mn, kn)
                                    } else {
                                        format("switch {}.get_mut(&{})", mn, kn)
                                    };
                                    let mut dlines = Vector::<String>::new();
                                    if first_ln != 0 && first_ln != sline && l_line_txt.len() != 0 {
                                        let lws = line_leading_ws(&l_line_txt);
                                        dlines.push(format("{}-{}", first_ln, l_line_txt.as_str()));
                                        dlines.push(format("{}+{}{} {{", first_ln, lws, single_expr.as_str()));
                                    }
                                    out.push(
                                        RewriteSuggestion {
                                            kind: "dedup-map-lookup",
                                            reduction: "coefficient",
                                            confidence: "exact",
                                            fn_idx: fi,
                                            file: f.file.clone(),
                                            line: sline,
                                            col: scol,
                                            span_len: slen,
                                            loop_line: ctx_ln,
                                            callee_symbol: String::new(),
                                            before_big_o: bo.clone(),
                                            after_big_o: bo,
                                            before_full: f.incl_poly.format_full(),
                                            after_full: after_p.format_full(),
                                            runtime_execs: blk_rt,
                                            summary: format(
                                                "duplicate lookup on `{}` in {} (contains_key @ L{} + {} @ L{}; 2x -> 1x hash probes)",
                                                mn,
                                                f.name.as_str(),
                                                first_ln,
                                                cs,
                                                sline,
                                            ),
                                            rewrite: format(
                                                "Replace `{}.contains_key(&{})` + `{}.{}(&{})` with a single `{}`",
                                                mn,
                                                kn,
                                                mn,
                                                cs,
                                                kn,
                                                single_expr.as_str(),
                                            ),
                                            src_line: s_line_txt,
                                            loop_src_line: l_line_txt,
                                            primary_label: format(
                                                "second hash lookup (`{}`) for the same key `{}`",
                                                cs,
                                                kn,
                                            ),
                                            loop_label: format("first hash lookup (`contains_key`) on `{}`", mn),
                                            diff_lines: dlines,
                                            rank_score: ba.blk_mult.at(blk).asymptotic_rank(),
                                        },
                                    );
                                    emitted_dedup = true;
                                    fn_sugs += 1;
                                    break;
                                }
                            }
                        }
                    }
                }
            }
        }

        if out.len() >= max_total {
            break;
        }
    }
    return out;
}
