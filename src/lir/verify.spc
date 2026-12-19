// The LIR verifier: the meaning checks a body passes before any use (the text parser checks syntax only).
// One pass over the instructions checks each operand's type for its opcode, each table index and each
// edge against its target's parameters; then every block must be reachable, the CFG reducible (each
// retreating edge targets a block that dominates its source) and each use dominated by its definition.
// Dominators come from the iterative algorithm of Cooper, Harvey and Kennedy over reverse postorder.
// The cost is linear in the body but for the dominator fixpoint, which converges in two passes on a
// reducible CFG.
import ast::ast as ast;
import lir::ir as *;
import lir::ir as ir;
import ir::core as core;
import lir::print as lprint;

/// The limits a body stays within: an instruction index stays below VFLAG.
pub(package) const MAX_INSTS: u32 = 0x3FFFFFFF;
pub(package) const MAX_ARGS: u32 = 65535;

// Scratch reused across bodies.
pub(package) struct Verifier {
    pub(package) err: String,
    rpo: Vector<u32>, // blocks in reverse postorder
    order: Vector<u32>, // per block, its position in `rpo`; NONE when unreachable
    idom: Vector<u32>,
    stack: Vector<u64>, // block << 32 | next successor index
    on_stack: Vector<bool>,
    succ: Vector<u32>,
    def_block: Vector<u32>, // per instruction, its block
    param_block: Vector<u32>, // per block parameter, its block
    pkg: *const Package, // the package of the body under check, for its file names
    slot_base: Vector<u64>, // per instruction: slot + 1 << 32 | byte offset (i32), 0 when unknown
}

extend Verifier {
    pub(package) fn new() Verifier {
        return Verifier {
            err: String::new(),
            rpo: Vector::<u32>::new(),
            order: Vector::<u32>::new(),
            idom: Vector::<u32>::new(),
            stack: Vector::<u64>::new(),
            on_stack: Vector::<bool>::new(),
            succ: Vector::<u32>::new(),
            def_block: Vector::<u32>::new(),
            param_block: Vector::<u32>::new(),
            pkg: null,
            slot_base: Vector::<u64>::new(),
        };
    }

    /// Check body `b` of symbol `name` against package `p`; true when it holds. On a failure `err` names
    /// the location of the instruction (or the block) and the rule.
    pub(package) fn check(self: &mut Self, p: &Package, name: str, b: &Body) bool {
        self.err.clear();
        self.pkg = p;
        let n = b.insts.len();
        if n as u64 > MAX_INSTS as u64 || b.params.len() as u64 > MAX_INSTS as u64 {
            return self.fail_body(name, "the body passes the instruction limit");
        }
        if b.blocks.len() == 0 {
            return self.fail_body(name, "the body has no block");
        }
        if b.locs.len() != n {
            return self.fail_body(name, "the location table has not one entry per instruction");
        }
        if b.lines.len() == 0 {
            return self.fail_body(name, "the line table has no entry 0");
        }
        for k in 1..b.lines.len() {
            if b.lines[k].file as usize >= p.files.len() {
                return self.fail_body(name, "a location names no file of the package");
            }
        }
        for k in 0..b.syms.len() {
            if b.syms[k] as usize >= p.syms.len() {
                return self.fail_body(name, "the body names a symbol the package does not hold");
            }
        }
        for k in 0..b.msgs.len() {
            if b.msgs[k] as usize >= p.msgs.len() {
                return self.fail_body(name, "the body names a message the package does not hold");
            }
        }
        if !self.blocks_ok(name, b) || !self.sig_ok(name, b) {
            return false;
        }
        self.slot_base.truncate(0);
        for i in 0..n {
            if !self.inst_ok(p, name, b, i as u32) {
                return false;
            }
        }
        if !self.order_blocks(name, b) {
            return false;
        }
        self.dominators(b);
        return self.idom_ok(name, b) && self.cfg_ok(name, b) && self.uses_ok(name, b);
    }

    @cold
    fn fail_body(self: &mut Self, name: str, why: str) bool {
        self.err.format_into("lir: @{}: {}", name, why);
        return false;
    }

    @cold
    fn fail_at(self: &mut Self, name: str, b: &Body, i: u32, why: str) bool {
        self.err.format_into("lir: @{}", name);
        let l = b.lines[b.locs[i as usize] as usize];
        if l.line != 0 {
            let p = unsafe &*self.pkg;
            self.err.format_into(" at {}:{}:{}", p.spell(p.files[l.file as usize]), l.line, l.col);
        }
        self.err.format_into(": instruction {} ({}): {}", i, op_info(b.insts[i as usize].op).name, why);
        return false;
    }

    // Every block holds instructions ending in its one terminator, the blocks cover the instructions
    // once, and each block's parameters are in the parameter table.
    fn blocks_ok(self: &mut Self, name: str, b: &Body) bool {
        let n = b.insts.len();
        self.def_block.truncate(0);
        self.def_block.resize_default(n);
        for i in 0..n {
            self.def_block[i] = NONE;
        }
        for k in 0..b.blocks.len() {
            let blk = b.blocks[k];
            if blk.len == 0 || blk.start as u64 + blk.len as u64 > n as u64 {
                return self.fail_body(name, "a block is empty or past the instructions");
            }
            if blk.param_start as u64 + blk.param_len as u64 > b.params.len() as u64 {
                return self.fail_body(name, "a block's parameters are past the parameter table");
            }
            for j in 0..blk.len {
                let i = blk.start + j;
                if self.def_block[i as usize] != NONE {
                    return self.fail_at(name, b, i, "the instruction is in two blocks");
                }
                self.def_block[i as usize] = k as u32;
                if is_terminator(b.insts[i as usize].op) != (j + 1 == blk.len) {
                    return self.fail_at(name, b, i, "a block ends with exactly one terminator");
                }
            }
        }
        for i in 0..n {
            if self.def_block[i] == NONE {
                return self.fail_at(name, b, i as u32, "the instruction is in no block");
            }
        }
        self.param_block.truncate(0);
        self.param_block.resize_default(b.params.len());
        for k in 0..b.params.len() {
            self.param_block[k] = NONE;
        }
        for k in 0..b.blocks.len() {
            let blk = b.blocks[k];
            for j in 0..blk.param_len as u32 {
                if self.param_block[(blk.param_start + j) as usize] != NONE {
                    return self.fail_body(name, "two blocks share a parameter");
                }
                self.param_block[(blk.param_start + j) as usize] = k as u32;
            }
        }
        for k in 0..b.params.len() {
            if !type_ok(b.params[k]) || self.param_block[k] == NONE {
                return self.fail_body(name, "a block parameter has no machine type or no block");
            }
        }
        return true;
    }

    // The body's signature is in its pool, and the entry block's parameters are its parameters (an
    // aggregate as its pointer), then the result's pointer for an aggregate result.
    fn sig_ok(self: &mut Self, name: str, b: &Body) bool {
        if !sig_valid(b, b.sig, (unsafe &*self.pkg).ptr_bytes) {
            return self.fail_body(name, "the body's signature is not a signature of its pool");
        }
        let np = b.pool[b.sig as usize];
        let ret = b.pool[b.sig as usize + 2];
        let entry = b.blocks[0];
        let want = np + ast::pick((ret & AGG) != 0, 1u32, 0);
        if entry.param_len as u32 != want {
            return self.fail_body(name, "the entry block's parameters are not the signature's");
        }
        for k in 0..np {
            let pt = b.pool[(b.sig + 3 + k) as usize];
            if b.params[(entry.param_start + k) as usize] != carrier(pt) {
                return self.fail_body(name, "an entry parameter's type is not the signature's");
            }
        }
        for k in 0..64u32 {
            if (b.bools >> k as u64 & 1) != 0 && (k >= np || b.params[(entry.param_start + k) as usize] != T_I8) {
                return self.fail_body(name, "a bool parameter is no i8 parameter of the signature");
            }
        }
        if b.ranges.len() % 3 != 0 {
            return self.fail_body(
                name,
                "a parameter range is not an ordered range of an integer parameter of the signature",
            );
        }
        for x in 0..b.ranges.len() / 3 {
            let q = b.ranges[3 * x] >> 1;
            let (lo, hi) = (b.ranges[3 * x + 1], b.ranges[3 * x + 2]);
            let ordered = if (b.ranges[3 * x] & 1) != 0 {
                lo as i64 <= hi as i64
            } else {
                lo <= hi
            };
            let ok = if q == RET_RANGE_PARAM {
                (ret & AGG) == 0 && is_int((ret & 0xFF) as u8) && ordered
            } else {
                q < np as u64 && is_int(b.params[(entry.param_start + q as u32) as usize]) && ordered
            };
            if !ok {
                return self.fail_body(
                    name,
                    "a parameter range is not an ordered range of an integer parameter of the signature",
                );
            }
        }
        for x in 0..b.rels.len() {
            let rec = b.rels[x];
            let k1 = (rec >> 36 & 0xFFFFFF) as u32;
            let k2 = (rec >> 12 & 0xFFFFFF) as u32;
            let op = rec & 0xFF;
            let r1 = k1 as u64 == REL_RET_PARAM;
            let r2 = k2 as u64 == REL_RET_PARAM;
            if r1 && r2 || !r1 && k1 >= np || !r2 && k2 >= np || k1 == k2 || op > REL_LE {
                return self.fail_body(name, "an entry relation names no valid pair of integer parameters");
            }
            let t1 = if r1 {
                if (ret & AGG) != 0 {
                    T_NONE
                } else {
                    (ret & 0xFF) as u8
                }
            } else {
                b.params[(entry.param_start + k1) as usize]
            };
            let t2 = if r2 {
                if (ret & AGG) != 0 {
                    T_NONE
                } else {
                    (ret & 0xFF) as u8
                }
            } else {
                b.params[(entry.param_start + k2) as usize]
            };
            if !is_int(t1) || t1 != t2 || t1 == T_I128 {
                return self.fail_body(name, "an entry relation names no valid pair of integer parameters");
            }
        }
        if b.field_ranges.len() % 3 != 0 {
            return self.fail_body(name, "a field range is malformed");
        }
        for x in 0..b.field_ranges.len() / 3 {
            let head = b.field_ranges[3 * x];
            let k = (head >> 40) as u32;
            let mty = (head >> 1 & 0x7F) as u8;
            let sg = (head & 1) != 0;
            let (lo, hi) = (b.field_ranges[3 * x + 1], b.field_ranges[3 * x + 2]);
            let ordered = if sg {
                lo as i64 <= hi as i64
            } else {
                lo <= hi
            };
            if k >= np || b.params[(entry.param_start + k) as usize] != T_PTR || !(is_int(mty) && mty != T_I128 || mty == T_PTR && !sg && lo >= 1) || !ordered {
                return self.fail_body(name, "a field range is not an ordered integer range of a pointer parameter");
            }
        }
        if b.field_rels.len() % 2 != 0 {
            return self.fail_body(name, "a field relation is malformed");
        }
        for x in 0..b.field_rels.len() / 2 {
            let w0 = b.field_rels[2 * x];
            let w1 = b.field_rels[2 * x + 1];
            let f1 = (w0 & FREL_IS_FIELD) != 0;
            let f2 = (w1 & FREL_IS_FIELD) != 0;
            let k1 = (w0 >> FREL_K_SHIFT & FREL_K_MASK) as u32;
            let k2 = (w1 >> FREL_K_SHIFT & FREL_K_MASK) as u32;
            let mty = (w0 >> 9 & 0x7F) as u8;
            let op = w0 & 0xFF;
            if !f1 && !f2 || !is_int(mty) || mty == T_I128 || op > REL_LE {
                return self.fail_body(name, "a field relation is malformed");
            }
            let r1 = !f1 && k1 == FREL_RET;
            let r2 = !f2 && k2 == FREL_RET;
            if r1 && r2 {
                return self.fail_body(name, "a field relation names return twice");
            }
            let ok1 = if f1 {
                k1 < np && b.params[(entry.param_start + k1) as usize] == T_PTR
            } else if r1 {
                (ret & AGG) == 0 && (ret & 0xFF) as u8 == mty
            } else {
                k1 < np && b.params[(entry.param_start + k1) as usize] == mty
            };
            let ok2 = if f2 {
                k2 < np && b.params[(entry.param_start + k2) as usize] == T_PTR
            } else if r2 {
                (ret & AGG) == 0 && (ret & 0xFF) as u8 == mty
            } else {
                k2 < np && b.params[(entry.param_start + k2) as usize] == mty
            };
            if !ok1 || !ok2 {
                return self.fail_body(name, "a field relation names an invalid endpoint");
            }
        }
        if (b.pflags & ~PF_ALL) != 0 {
            return self.fail_body(name, "unknown proved body flag");
        }
        if (b.seed_ret_flags & ~RET_ALL) != 0 {
            return self.fail_body(name, "unknown retseed flag");
        }
        let rscalar = if (ret & AGG) != 0 {
            T_NONE
        } else {
            (ret & 0xFF) as u8
        };
        if (b.seed_ret_flags & RET_NONNULL) != 0 && rscalar != T_PTR {
            return self.fail_body(name, "retseed nonnull requires a pointer return type");
        }
        if (b.seed_ret_flags & RET_BOOL) != 0 && rscalar != T_I8 {
            return self.fail_body(name, "retseed bool requires an i8 return type");
        }
        if (b.seed_ret_flags & RET_RANGE) != 0 && (!is_int(rscalar) || b.seed_ret_lo > b.seed_ret_hi) {
            return self.fail_body(name, "retseed range requires an ordered range on an integer return type");
        }
        if (b.seed_ret_flags & (RET_FLOAT_NONNAN | RET_FLOAT_FINITE | RET_FLOAT_NONNEG | RET_FLOAT_NONEG0)) != 0 && !is_float(
            rscalar,
        ) {
            return self.fail_body(name, "retseed float flags require a float return type");
        }
        if b.seed_ret_rel != 0 {
            let hc = b.seed_ret_rel >> 16;
            let pi = b.seed_ret_rel & 0xFFFF;
            if hc == 0 || hc - 1 > C_UGE as u32 || pi >= np || !is_int(rscalar) || rscalar == T_I128 || b.params[(entry.param_start + pi) as usize] != rscalar {
                return self.fail_body(name, "retseed relation names an invalid condition or parameter");
            }
        }
        if (ret & AGG) != 0 && b.params[(entry.param_start + np) as usize] != T_PTR {
            return self.fail_body(name, "an aggregate result's entry parameter is not a pointer");
        }
        return true;
    }

    // The type of value `v` used by instruction `i`, T_NONE when `v` is no value of the body.
    const fn vty(self: &Self, b: &Body, v: Value) u8 {
        if v == VNONE {
            return T_NONE;
        }
        if (v & VPARAM) != 0 {
            let k = v & ~VPARAM;
            if k as usize >= b.params.len() {
                return T_NONE;
            }
            return b.params[k as usize];
        }
        if (v & VFLAG) != 0 {
            let k = v & ~VFLAG;
            return ast::pick(k as usize >= b.insts.len() || op_form(b.insts[k as usize].op) != F_OVF, T_NONE, T_I8);
        }
        if v as usize >= b.insts.len() {
            return T_NONE;
        }
        return b.insts[v as usize].ty;
    }

    // `O_SYS` instruction `t` (`i` of `b`): its operands by `sys_arity`, of their types; a context switch
    // or entry the whole body of a naked function.
    fn sys_ok(self: &mut Self, name: str, b: &Body, i: u32, t: Inst, ta: u8, tb: u8, tc: u8) bool {
        let s = t.aux;
        if s >= SYS_COUNT {
            return self.fail_at(name, b, i, "no such system operation");
        }
        let n = sys_arity(s);
        if t.a != VNONE != n > 0 || t.b != VNONE != n > 1 || t.c != VNONE != n > 2 {
            return self.fail_at(name, b, i, "a system operation takes its operands and no other");
        }
        let res = if s == SYS_SVE {
            T_I8
        } else {
            ast::pick(
                s == SYS_CYCLES || s == SYS_GSLOAD || s == SYS_XGETBV || s == SYS_SVL || s == SYS_TPIDRRO,
                T_I64,
                T_NONE,
            )
        };
        let ok = if s == SYS_FPSAVE || sys_is_prefetch(s) {
            ta == T_PTR
        } else if s == SYS_GSLOAD {
            ta == T_I64
        } else if s == SYS_GSSTORE {
            ta == T_I64 && tb == T_I64
        } else if s == SYS_CPUID {
            ta == T_PTR && tb == T_I32 && tc == T_I32
        } else if s == SYS_XGETBV {
            ta == T_I32
        } else if s == SYS_CTXSWAP {
            ta == T_PTR && tb == T_PTR && b.naked
        } else if s == SYS_CTXENTRY {
            b.naked
        } else {
            true
        };
        return self.need(
            name,
            b,
            i,
            ok && t.ty == res,
            "the operands and the result its operation takes (a context switch in a naked function)",
        );
    }

    fn inst_ok(self: &mut Self, p: &Package, name: str, b: &Body, i: u32) bool {
        let t = b.insts[i as usize];
        self.slot_base.push(0);
        if t.op == 0 || t.op >= OP_COUNT {
            return self.fail_at(name, b, i, "no such opcode");
        }
        if t.ty != T_NONE && !type_ok(t.ty) {
            return self.fail_at(name, b, i, "the result has no machine type");
        }
        let ta = self.vty(b, t.a);
        let tb = self.vty(b, t.b);
        let tc = self.vty(b, t.c);
        let op = t.op;
        if op == O_SLOTADDR {
            if t.ty != T_PTR || t.a as usize >= b.slots.len() {
                return self.fail_at(name, b, i, "the address of a slot");
            }
            self.slot_base[i as usize] = t.a as u64 + 1 << 32;
            return true;
        }
        if op == O_PTRADD {
            let ix_ok = t.b == VNONE || (tb == T_I64 || tb == T_I32) && type_bytes(tb, p.ptr_bytes) == p.ptr_bytes && scale_of(
                t,
            ) != 0;
            if t.ty != T_PTR || ta != T_PTR || !ix_ok {
                return self.fail_at(
                    name,
                    b,
                    i,
                    "a pointer, a pointer-sized index or none, and a nonzero scale with an index",
                );
            }
            let base = self.base_of(t.a);
            if base != 0 && t.b == VNONE {
                let off = ((base as u32) as i32) as i64 + (t.c as i32) as i64;
                self.slot_base[i as usize] = base >> 32 << 32 | (off as u32) as u64;
                return self.slot_access(name, b, i, base >> 32, off, 0);
            }
            return true;
        }
        if op == O_LOAD || op == O_STORE {
            let vt = ast::pick(op == O_LOAD, t.ty, tb);
            if ta != T_PTR || vt == T_NONE || op == O_STORE && t.ty != T_NONE || (t.aux & ~(MEM_VOLATILE | MEM_TBAA | MEM_BOOL | MEM_RANGE | MEM_BLOCK | MEM_NONTEMPORAL | 15)) != 0 {
                return self.fail_at(name, b, i, "a pointer address and a typed value");
            }
            if (t.aux & MEM_BLOCK) != 0 && (op != O_LOAD || !is_vec(vt) || 1u32 << (t.aux & 15) as u32 != type_bytes(
                vt,
                8,
            )) {
                return self.fail_at(name, b, i, "a block load of a vector aligned to its bytes");
            }
            if (t.aux & MEM_BOOL) != 0 && (op != O_LOAD || vt != T_I8) {
                return self.fail_at(name, b, i, "a bool load of an i8");
            }
            if (t.aux & MEM_RANGE) != 0 && (op != O_LOAD || !is_int(vt) || vt == T_PTR || vt == T_I128) {
                return self.fail_at(name, b, i, "a bounded load of an integer");
            }
            let st = ast::pick(is_vec(vt), lane_type(vt), vt);
            let extra_ok = (tbaa(t) == TBAA_BOOL as usize || tbaa(t) == TBAA_ENUM as usize) && st == T_I8 || tbaa(t) == TBAA_COUNT as usize && st == T_I64 || tbaa(
                t,
            ) == TBAA_COUNT_DELTA as usize && (vt == T_I64 || vt == T_I32) && type_bytes(vt, p.ptr_bytes) == p.ptr_bytes;
            if tbaa(t) != 0 && tbaa(t) != tbaa_of(vt) as usize && !extra_ok {
                return self.fail_at(name, b, i, "a type tag of the accessed type");
            }
            let base = self.base_of(t.a);
            if base != 0 {
                let off = ((base as u32) as i32) as i64 + (t.c as i32) as i64;
                let al = (t.aux & 15) as u64;
                let sal = b.slots[((base >> 32) - 1) as usize].align_log2 as u64;
                if (op != O_LOAD || (t.aux & MEM_BLOCK) == 0) && !slot_align_valid(off, al, sal) {
                    return self.fail_at(name, b, i, "an access aligned as its slot and offset allow");
                }
                return self.slot_access(name, b, i, base >> 32, off, type_bytes(vt, p.ptr_bytes));
            }
            return true;
        }
        if op == O_SYS {
            return self.sys_ok(name, b, i, t, ta, tb, tc);
        }
        if op == O_CALL || op == O_CALLIND {
            return self.call_ok(name, b, i);
        }
        if op == O_ASM {
            return self.asm_ok(name, b, i);
        }
        if op == O_JMP {
            return self.edge_ok(name, b, i, t.a);
        }
        if op == O_BR {
            return self.need(name, b, i, ta == T_I8, "an i8 condition") && self.edge_ok(name, b, i, t.b) && self.edge_ok(
                name,
                b,
                i,
                t.c,
            );
        }
        if op == O_SWITCH {
            if !is_int(ta) || ta == T_I128 || t.b as u64 + t.aux as u64 > b.words.len() as u64 || t.c as u64 + t.aux as u64 + 1 > b.pool.len() as u64 {
                return self.fail_at(name, b, i, "an integer value, its cases and their edges");
            }
            for k in 0..t.aux as u32 + 1 {
                if !self.edge_ok(name, b, i, b.switch_edge(t, k)) {
                    return false;
                }
            }
            return true;
        }
        if op == O_PANIC {
            let mt = ast::pick(t.b == VNONE, T_I64, tb);
            return self.need(name, b, i, t.a as usize < b.msgs.len(), "a message of the body") && self.need(
                name,
                b,
                i,
                !is_vec(mt) && !is_float(mt) && type_bits(mt, 8) <= 64 && mt != T_PTR,
                "an integer lane mask",
            );
        }
        if op >= O_ADD && op <= O_ASHR {
            let aux_ok = t.aux == 0 || op == O_LSHR && t.aux == SH_EXACT || (op == O_ADD || op == O_SUB || op == O_MUL || op == O_SHL) && (t.aux & ~(ARITH_NUW | ARITH_NSW)) == 0 || (op == O_SDIV || op == O_UDIV) && t.aux == DIV_EXACT;
            return self.need(
                name,
                b,
                i,
                int_like(t.ty) && ta == t.ty && tb == t.ty && aux_ok,
                "two integer operands of the result's type and valid arithmetic flags",
            );
        }
        if op >= O_SEXT && op <= O_INTTOPTR {
            return self.need(
                name,
                b,
                i,
                conv_ok(op, ta, t.ty, p.ptr_bytes),
                "an operand its conversion takes to the result's type",
            );
        }
        let (ok, msg): (bool, str) = switch op {
            ir::O_ICONST => (
                (is_int(t.ty) && t.ty != T_I128 || t.ty == T_PTR) && fits(t),
                "an integer constant of up to 64 bits"
            ),
            ir::O_FCONST => (is_float(t.ty) && (t.ty == T_F64 || t.b == 0), "a float constant"),
            ir::O_WCONST => (
                (t.ty == T_I128 || is_vec(t.ty)) && t.b == (type_bytes(t.ty, p.ptr_bytes) + 7) / 8 && t.a as u64 + t.b as u64 <= b.words.len() as u64,
                "a wide constant of its type's words"
            ),
            ir::O_SYMADDR => (t.ty == T_PTR && t.a as usize < b.syms.len(), "the address of a body symbol"),
            ir::O_NEG | ir::O_NOT => (
                int_like(t.ty) && ta == t.ty && (t.aux == 0 || op == O_NEG && (t.aux & ~(ARITH_NUW | ARITH_NSW)) == 0),
                "an integer operand of the result's type"
            ),
            ir::O_SPLAT => (is_vec(t.ty) && ta == lane_type(t.ty), "a vector of the operand's type in each lane"),
            ir::O_VCMP => (
                is_vec(ta) && tb == ta && t.ty == mask_type(ta) && vcmp_ok(t.aux, lane_type(ta)),
                "two vector operands of one type, a condition of their lanes and a mask result"
            ),
            ir::O_VUNZIP | ir::O_VZIPLO | ir::O_VZIPHI => (
                is_vec(t.ty) && ta == t.ty && tb == t.ty && (t.aux == 0 || op == O_VUNZIP && t.aux == 1),
                "two vectors of the result's type"
            ),
            ir::O_VSUMW => (
                is_vec(t.ty) && is_int(lane_type(t.ty)) && ta == t.ty && is_vec(tb) && is_int(lane_type(tb)) && type_bytes(
                    tb,
                    8,
                ) == type_bytes(t.ty, 8) && lanes(tb) > lanes(t.ty),
                "an integer vector of the result's type and one of its bytes in narrower lanes"
            ),
            ir::O_VDOT => (
                is_vec(t.ty) && is_int(lane_type(t.ty)) && ta == t.ty && is_vec(tb) && is_int(lane_type(tb)) && tc == tb && type_bytes(
                    tb,
                    8,
                ) == type_bytes(t.ty, 8) && lanes(tb) > lanes(t.ty) && (t.aux & ~DOT_SIGNED) == 0,
                "an integer vector of the result's type and two of its bytes in narrower lanes"
            ),
            ir::O_VMULW => (
                is_vec(t.ty) && is_int(lane_type(t.ty)) && type_bytes(lane_type(t.ty), 8) >= 2 && is_vec(ta) && is_int(
                    lane_type(ta),
                ) && tb == ta && 2 * type_bytes(lane_type(ta), 8) == type_bytes(lane_type(t.ty), 8) && (lanes(ta) == 2 * lanes(
                    t.ty,
                ) || lanes(ta) == lanes(t.ty) && (t.aux & MULW_HIGH) == 0),
                "two integer vectors of one type, of lanes half the result's width, as many as its lanes or twice as many (with `.hi`, twice)"
            ),
            ir::O_VEXTRACT => (
                is_vec(ta) && t.ty == lane_type(ta) && t.aux as u32 < lanes(ta),
                "a vector operand, a lane of it and its lane type"
            ),
            ir::O_VINSERT => (
                is_vec(t.ty) && ta == t.ty && tb == lane_type(t.ty) && t.aux as u32 < lanes(t.ty),
                "a vector of the result's type, a lane of it and a scalar of its lane type"
            ),
            ir::O_HTOF => (t.ty == T_F32 && ta == T_I16, "an i16 operand and an f32 result"),
            ir::O_FTOH => (t.ty == T_I16 && ta == T_F32, "an f32 operand and an i16 result"),
            ir::O_VSEL => (
                is_vec(t.ty) && ta == mask_type(t.ty) && tb == t.ty && tc == t.ty,
                "a mask and two vectors of the result's type"
            ),
            ir::O_MULHU | ir::O_MULHS => (
                (is_int(t.ty) && t.ty != T_I128 || is_vec(t.ty) && is_int(lane_type(t.ty)) && type_bits(
                    lane_type(t.ty),
                    8,
                ) <= 32) && ta == t.ty && tb == t.ty,
                "two integer operands of the result's type, up to 64 bits, or vectors of lanes up to 32 bits"
            ),
            ir::O_BITREV => (
                is_int(t.ty) && t.ty != T_I128 && t.ty != T_PTR && ta == t.ty,
                "an integer operand of the result's type, up to 8 bytes"
            ),
            ir::O_BSWAP => (
                (t.ty == T_I16 || t.ty == T_I32 || t.ty == T_I64 || t.ty == T_PTR) && ta == t.ty,
                "an integer operand of the result's type, of 2, 4 or 8 bytes"
            ),
            ir::O_CLZ | ir::O_CTZ | ir::O_POPCNT => (
                is_int(t.ty) && t.ty != T_I128 && ta == t.ty && (t.aux == 0 || t.aux == CNT_NONZERO && op != O_POPCNT),
                "an integer operand of the result's type, up to 64 bits"
            ),
            ir::O_ADDO | ir::O_SUBO | ir::O_MULO => (
                is_int(t.ty) && t.ty != T_I128 && ta == t.ty && tb == t.ty && t.aux <= OV_SIGNED,
                "two integer operands of the result's type, up to 64 bits"
            ),
            ir::O_ICMP => (
                t.ty == T_I8 && (is_int(ta) || ta == T_PTR) && tb == ta && t.aux <= C_UGE,
                "two integer or pointer operands of one type, an integer condition and an i8 result"
            ),
            ir::O_FCMP => (
                t.ty == T_I8 && is_float(ta) && tb == ta && t.aux >= C_OEQ && t.aux < C_COUNT,
                "two float operands of one type, a float condition and an i8 result"
            ),
            ir::O_FADD | ir::O_FSUB | ir::O_FMUL | ir::O_FDIV => (
                float_like(t.ty) && ta == t.ty && tb == t.ty,
                "two float operands of the result's type"
            ),
            ir::O_FNEG | ir::O_FSQRT => (float_like(t.ty) && ta == t.ty, "a float operand of the result's type"),
            ir::O_SECRET | ir::O_PUBLIC => (t.ty != T_NONE && ta == t.ty, "an operand of the result's type"),
            ir::O_ASSUME => (
                t.ty == T_NONE && (t.aux == AK_COND && ta == T_I8 || (t.aux & AK_MASK) == AK_FLOAT && (t.aux & 0xF) != 0 && (t.aux & 0xF0) == 0 && float_like(
                    ta,
                ) || (t.aux & AK_MASK) == AK_ALIGN && (t.aux & 0xFF) >= 1 && (t.aux & 0xFF) <= 30 && ta == T_PTR),
                "an i8 condition, float value, or aligned pointer for assume"
            ),
            ir::O_MEMCPY | ir::O_MEMSET => (
                t.ty == T_NONE && ta == T_PTR && tb == ast::pick(op == O_MEMCPY, T_PTR, T_I8) && is_int(tc) && tc != T_I128 && t.aux <= MEM_OVERLAP,
                "a destination pointer, a source, an integer size"
            ),
            ir::O_ALOAD => (
                ta == T_PTR && atomic_type(t.ty) && order_ok(t.aux, true, false),
                "a pointer and a load order"
            ),
            ir::O_ASTORE => (
                t.ty == T_NONE && ta == T_PTR && atomic_type(tb) && order_ok(t.aux, false, true),
                "a pointer, a value and a store order"
            ),
            ir::O_ARMW => (
                ta == T_PTR && atomic_type(tb) && t.ty == tb && order_ok(t.aux & 7, true, true) && t.aux >> 4 <= RMW_XOR,
                "a pointer, an integer of the result's type, an operation and an order"
            ),
            ir::O_ACAS => (
                t.ty == T_I8 && ta == T_PTR && atomic_type(tb) && tc == tb && (t.aux & 7) <= MO_SEQ_CST && order_ok(
                    t.aux >> 3 & 7,
                    true,
                    false,
                ),
                "a pointer, an expected and a desired value of one type, two orders, and an i8 result"
            ),
            ir::O_FENCE => (t.ty == T_NONE && t.aux <= MO_SEQ_CST, "an order"),
            ir::O_SELECT => (
                ta == T_I8 && tb == t.ty && tc == t.ty,
                "an i8 condition and two values of the result's type"
            ),
            ir::O_FMA => (is_float(t.ty) && ta == t.ty && tb == t.ty && tc == t.ty, "three floats of the result's type"),
            ir::O_RETADDR => (t.ty == T_PTR, "a pointer result"),
            ir::O_VOP => (
                t.a as u64 + t.b as u64 <= b.pool.len() as u64 && (t.c == VNONE || t.c as usize < b.pool.len()) && self.vop_args_ok(
                    b,
                    t,
                ),
                "operands in the pool, each a value of the body"
            ),
            ir::O_VASTART | ir::O_VAEND => (ta == T_PTR && t.ty == T_NONE, "the address of a va_list"),
            ir::O_VAARG => (
                ta == T_PTR && t.ty != T_NONE && !is_vec(t.ty),
                "the address of a va_list and a scalar result"
            ),
            ir::O_RET => {
                let ret = b.pool[b.sig as usize + 2];
                let want = ast::pick((ret & AGG) != 0, T_NONE, ret as u8);
                (ta == want && t.a == VNONE == (want == T_NONE), "the signature's result")
            },
            _ => (op == O_UNREACHABLE, "a known opcode"),
        };
        return self.need(name, b, i, ok, msg);
    }

    fn need(self: &mut Self, name: str, b: &Body, i: u32, ok: bool, what: str) bool {
        if ok {
            return true;
        }
        return self.fail_at(name, b, i, what);
    }

    // The slot and constant byte offset value `v` points at (slot + 1 << 32 | offset), 0 when unknown.
    const fn base_of(self: &Self, v: Value) u64 {
        if (v & VPARAM) != 0 || v as usize >= self.slot_base.len() {
            return 0;
        }
        return self.slot_base[v as usize];
    }

    // An access of `size` bytes at byte `off` of slot `s1 - 1` stays inside the slot.
    fn slot_access(self: &mut Self, name: str, b: &Body, i: u32, s1: u64, off: i64, size: u32) bool {
        let sz = b.slots[(s1 - 1) as usize].size as i64;
        return self.need(name, b, i, slot_access_in_bounds(off, size, sz), "an access inside its slot");
    }

    // An asm's record lies in the pool, each text is a body message, an output has an address and a
    // scalar type, an input a scalar value.
    fn asm_ok(self: &mut Self, name: str, b: &Body, i: u32) bool {
        let t = b.insts[i as usize];
        let r = t.c as u64;
        let np = b.pool.len() as u64;
        if t.ty != T_NONE || r + 4 > np || t.a as u64 + t.b as u64 > np {
            return self.fail_at(name, b, i, "no result, and a record and values of the pool");
        }
        let no = asm_nout(b, t.c);
        let ni = asm_nin(b, t.c);
        let nc = asm_nclob(b, t.c);
        if no as u64 + ni as u64 != t.b as u64 || r + 4 + 2 * no as u64 + ni as u64 + nc as u64 > np {
            return self.fail_at(name, b, i, "a value per output and input, and the record's texts in the pool");
        }
        let nm = b.msgs.len() as u32;
        if asm_template(b, t.c) >= nm {
            return self.fail_at(name, b, i, "a template message");
        }
        for k in 0..no {
            let ty = asm_out_ty(b, t.c, k);
            if asm_out_con(b, t.c, k) >= nm || self.vty(b, b.pool[(t.a + k) as usize]) != T_PTR || !(is_int(ty) && ty != T_I128 || is_float(
                ty,
            ) || ty == T_PTR) {
                return self.fail_at(name, b, i, "an output's constraint, its address and a scalar type");
            }
        }
        for k in 0..ni {
            let ty = self.vty(b, b.pool[(t.a + no + k) as usize]);
            if asm_in_con(b, t.c, k) >= nm || !(is_int(ty) && ty != T_I128 || is_float(ty) || ty == T_PTR) {
                return self.fail_at(name, b, i, "an input's constraint and a scalar value");
            }
        }
        for k in 0..nc {
            if asm_clob(b, t.c, k) >= nm {
                return self.fail_at(name, b, i, "a clobber message");
            }
        }
        return true;
    }

    fn call_ok(self: &mut Self, name: str, b: &Body, i: u32) bool {
        let t = b.insts[i as usize];
        if t.op == O_CALL && t.a as usize >= b.syms.len() || t.op == O_CALLIND && self.vty(b, t.a) != T_PTR {
            return self.fail_at(name, b, i, "a body symbol or a pointer callee");
        }
        if !sig_valid(b, t.b, (unsafe &*self.pkg).ptr_bytes) || t.c as u64 + t.aux as u64 > b.pool.len() as u64 {
            return self.fail_at(name, b, i, "a signature and arguments of the pool");
        }
        let np = b.pool[t.b as usize];
        let ret = b.pool[t.b as usize + 2];
        let agg = (ret & AGG) != 0;
        let want_ty = ast::pick(agg, T_NONE, ret as u8);
        let n = t.aux as u32;
        if t.ty != want_ty || n != np + ast::pick(agg, 1u32, 0) {
            return self.fail_at(name, b, i, "the signature's argument count and result");
        }
        for k in 0..n {
            let at = self.vty(b, b.pool[(t.c + k) as usize]);
            let want = if k < np {
                carrier(b.pool[(t.b + 3 + k) as usize])
            } else {
                T_PTR
            };
            if at == T_NONE || at != want {
                return self.fail_at(name, b, i, "an argument of its parameter's type");
            }
        }
        return true;
    }

    /// The calls of body `b` (named `name`) of package `p` to bodies `p` defines take each callee's
    /// signature: its parameter types (the fixed ones of a variadic callee) and its result, an
    /// aggregate's layout compared by its size, alignment and leaves. False, with `err`, at the first
    /// call that does not.
    /// Check every declared-only function summary (`Package.ext_sums`) for structural validity.
    pub(package) fn check_ext_summaries(self: &mut Self, p: &Package) bool {
        self.err.clear();
        self.pkg = p;
        if p.ext_sums.len() == 0 {
            return true;
        }
        for s in 0..p.syms.len() {
            let es = switch p.ext_summary(s as u32) {
                Some(v) => v,
                None => {
                    continue;
                },
            };
            let sy = p.syms[s];
            let nm = p.spell(sy.name);
            if sy.kind != SK_FUNC || sy.def != NONE {
                return self.fail_body(nm, "external summary requires an undefined function symbol");
            }
            if (es.fx & ~FX_ALL) != 0 {
                return self.fail_body(nm, "external summary has unknown effect flags");
            }
            if (es.ret_flags & ~RET_ALL) != 0 {
                return self.fail_body(nm, "external summary has unknown return flags");
            }
            if (es.ret_flags & RET_RANGE) != 0 && es.ret_lo > es.ret_hi {
                return self.fail_body(nm, "external summary return range is unordered");
            }
            if es.ret_rel != 0 {
                let hc = es.ret_rel >> 16;
                if hc == 0 || hc - 1 > C_UGE as u32 {
                    return self.fail_body(nm, "external summary ret_rel has invalid condition");
                }
            }
            if (es.ret_flags & RET_REL) != 0 && (es.rel0 & 0xFF) > REL_LE {
                return self.fail_body(nm, "external summary rel0 has invalid operator");
            }
            if (es.ret_flags & RET_REL2) != 0 && (es.rel1 & 0xFF) > REL_LE {
                return self.fail_body(nm, "external summary rel1 has invalid operator");
            }
        }
        return true;
    }

    pub(package) fn check_calls(self: &mut Self, p: &Package, name: str, b: &Body) bool {
        self.err.clear();
        self.pkg = p;
        for i in 0..b.insts.len() {
            let t = b.insts[i];
            if t.op != O_CALL {
                continue;
            }
            let gs = b.syms[t.a as usize];
            let sy = p.syms[gs as usize];
            if sy.kind != SK_FUNC {
                continue;
            }
            if sy.def == NONE {
                if let Some(es) = p.ext_summary(gs) {
                    let ks = t.b as usize;
                    let np = b.pool[ks];
                    let ret = b.pool[ks + 2];
                    let rscalar = if (ret & AGG) != 0 {
                        T_NONE
                    } else {
                        (ret & 0xFF) as u8
                    };
                    if (es.ret_flags & RET_NONNULL) != 0 && rscalar != T_PTR {
                        return self.fail_at(
                            name,
                            b,
                            i as u32,
                            "external summary nonnull disagrees with call return type",
                        );
                    }
                    if (es.ret_flags & RET_BOOL) != 0 && rscalar != T_I8 {
                        return self.fail_at(name, b, i as u32, "external summary bool disagrees with call return type");
                    }
                    if (es.ret_flags & RET_RANGE) != 0 && !is_int(rscalar) {
                        return self.fail_at(name, b, i as u32, "external summary range disagrees with call return type");
                    }
                    if (es.ret_flags & (RET_FLOAT_NONNAN | RET_FLOAT_FINITE | RET_FLOAT_NONNEG | RET_FLOAT_NONEG0)) != 0 && !is_float(
                        rscalar,
                    ) {
                        return self.fail_at(
                            name,
                            b,
                            i as u32,
                            "external summary float flags disagree with call return type",
                        );
                    }
                    if es.ret_rel != 0 {
                        let pi = es.ret_rel & 0xFFFF;
                        if pi >= np || !is_int(rscalar) || rscalar == T_I128 || carrier(b.pool[ks + 3 + pi as usize]) != rscalar {
                            return self.fail_at(
                                name,
                                b,
                                i as u32,
                                "external summary ret_rel disagrees with call signature",
                            );
                        }
                    }
                }
                continue;
            }
            let cb = &p.bodies[sy.def as usize];
            let cs = cb.sig as usize;
            let ks = t.b as usize;
            if !call_fits(cb, b, t.b) {
                let _ = self.fail_at(name, b, i as u32, "a call of its callee's signature");
                self.err.format_into(" (the call: ");
                push_sig(b, ks, &mut self.err);
                self.err.format_into("; @{}: ", p.spell(sy.name));
                push_sig(cb, cs, &mut self.err);
                self.err.push_str(")");
                return false;
            }
        }
        return true;
    }

    const fn vop_args_ok(self: &Self, b: &Body, t: Inst) bool {
        for k in 0..t.b {
            if self.vty(b, b.pool[(t.a + k) as usize]) == T_NONE {
                return false;
            }
        }
        // The operations the lowering makes: a lane conversion, a float remainder, a shift by one count,
        // or a SIMD operation. No result: one that writes memory, through operand 0 or at its last.
        let code = (t.aux & VOP_CODE) as u32;
        let simd = code >= core::OP_SIMD && code < core::OP_CMP_LANES;
        let float_rem = code == core::OP_REM && t.b == 2 && is_vec(t.ty) && is_float(lane_type(t.ty));
        let known = simd || float_rem || code == core::OP_CAST || code == core::OP_SHL_SCALAR || code == core::OP_SHR_SCALAR;
        return known && (t.ty != T_NONE || simd && t.b != 0);
    }

    // Edge `e` leaves instruction `i`: its target is a block and its arguments are the target's
    // parameters, in number and type.
    fn edge_ok(self: &mut Self, name: str, b: &Body, i: u32, e: u32) bool {
        if e as u64 + 2 > b.pool.len() as u64 || b.pool[e as usize] as usize >= b.blocks.len() {
            return self.fail_at(name, b, i, "an edge to a block of the body");
        }
        let blk = b.blocks[b.pool[e as usize] as usize];
        let nargs = b.pool[e as usize + 1];
        if nargs > MAX_ARGS || nargs != blk.param_len as u32 || e as u64 + 2 + nargs as u64 > b.pool.len() as u64 {
            return self.fail_at(name, b, i, "an edge with one argument per parameter of its target");
        }
        for k in 0..nargs {
            if self.vty(b, b.edge_arg(e, k)) != b.params[(blk.param_start + k) as usize] {
                return self.fail_at(name, b, i, "an edge argument of its parameter's type");
            }
        }
        return true;
    }

    // Number the blocks in reverse postorder of a depth-first walk from the entry; every block must be
    // reached.
    fn order_blocks(self: &mut Self, name: str, b: &Body) bool {
        let nb = b.blocks.len();
        self.order.truncate(0);
        self.order.resize_default(nb);
        self.on_stack.truncate(0);
        self.on_stack.resize_default(nb);
        for k in 0..nb {
            self.order[k] = NONE;
        }
        self.rpo.truncate(0);
        self.stack.truncate(0);
        let mut seen = Vector::<bool>::new();
        seen.resize_default(nb);
        seen[0] = true;
        self.stack.push(0);
        // Each block enters the stack once and each edge is taken once: at most nb + edges steps.
        while self.stack.len() != 0 {
            let top = self.stack.len() - 1;
            let blk = (self.stack[top] >> 32) as u32;
            let next = self.stack[top] as u32;
            let tm = b.insts[(b.blocks[blk as usize].start + b.blocks[blk as usize].len - 1) as usize];
            b.succ_edges(tm, &mut self.succ);
            if next < self.succ.len() as u32 {
                self.stack[top] = blk as u64 << 32 | (next + 1) as u64;
                let s = b.edge_target(self.succ[next as usize]);
                if !seen[s as usize] {
                    seen[s as usize] = true;
                    self.stack.push(s as u64 << 32);
                }
                continue;
            }
            self.rpo.push(blk);
            self.stack.truncate(top);
        }
        for k in 0..nb {
            if !seen[k] {
                return self.fail_body(name, "a block is unreachable from the entry");
            }
        }
        // Postorder to reverse postorder.
        let n = self.rpo.len();
        for k in 0..n / 2 {
            let x = self.rpo[k];
            self.rpo[k] = self.rpo[n - 1 - k];
            self.rpo[n - 1 - k] = x;
        }
        for k in 0..n {
            self.order[self.rpo[k] as usize] = k as u32;
        }
        return true;
    }

    // Immediate dominators by the iterative algorithm over reverse postorder (Cooper, Harvey, Kennedy:
    // "A Simple, Fast Dominance Algorithm").
    fn dominators(self: &mut Self, b: &Body) {
        let nb = b.blocks.len();
        self.idom.truncate(0);
        self.idom.resize_default(nb);
        for k in 0..nb {
            self.idom[k] = NONE;
        }
        self.idom[0] = 0;
        // Predecessors: one pass over the edges, as (target, source) pairs sorted by target.
        let mut preds = Vector::<u64>::new();
        for k in 0..nb {
            let tm = b.insts[(b.blocks[k].start + b.blocks[k].len - 1) as usize];
            b.succ_edges(tm, &mut self.succ);
            for e in 0..self.succ.len() {
                preds.push(b.edge_target(self.succ[e]) as u64 << 32 | k as u64);
            }
        }
        preds.sort();
        let mut first = Vector::<u32>::new();
        first.resize_default(nb + 1);
        let mut j: usize = 0;
        for k in 0..nb + 1 {
            while j < preds.len() && preds[j] >> 32 < k as u64 {
                j += 1;
            }
            first[k] = j as u32;
        }
        let mut changed = true;
        // Each round lowers some idom along a finite order: at most nb rounds.
        while changed {
            changed = false;
            for r in 1..self.rpo.len() {
                let blk = self.rpo[r];
                let mut nd = NONE;
                for q in first[blk as usize]..first[blk as usize + 1] {
                    let pb = preds[q as usize] as u32;
                    if self.idom[pb as usize] == NONE {
                        continue;
                    }
                    nd = if nd == NONE {
                        pb
                    } else {
                        dom_meet(&self.idom, &self.order, pb, nd)
                    };
                }
                if nd != self.idom[blk as usize] {
                    self.idom[blk as usize] = nd;
                    changed = true;
                }
            }
        }
    }

    // Whether block `d` dominates block `x`.
    const fn dominates(self: &Self, d: u32, x: u32) bool {
        let mut k = x;
        // The dominator tree is at most one level per block deep.
        for _ in 0..self.idom.len() + 1 {
            if k == d {
                return true;
            }
            if k == 0 {
                return false;
            }
            k = self.idom[k as usize];
        }
        return false;
    }

    // Verify the computed immediate-dominator tree independently: block 0 is root, every other block's
    // immediate dominator has strictly smaller RPO number (guaranteeing acyclicity and depth < nb),
    // and every edge `p -> s` (s != 0) has `idom[s]` dominating `p`.
    fn idom_ok(self: &mut Self, name: str, b: &Body) bool {
        let nb = b.blocks.len();
        if self.idom.len() != nb || self.order.len() != nb || self.idom[0] != 0 || self.order[0] != 0 {
            return self.fail_body(name, "the dominator tree root is invalid");
        }
        for k in 1..nb {
            let d = self.idom[k];
            if d as usize >= nb || !idom_parent_valid(nb, d, self.order[k], self.order[d as usize]) {
                return self.fail_body(name, "the dominator tree is not acyclic in RPO");
            }
        }
        for k in 0..nb {
            let tm = b.insts[(b.blocks[k].start + b.blocks[k].len - 1) as usize];
            b.succ_edges(tm, &mut self.succ);
            for e in 0..self.succ.len() {
                let s = b.edge_target(self.succ[e]);
                if s != 0 && !self.dominates(self.idom[s as usize], k as u32) {
                    return self.fail_body(name, "an immediate dominator does not dominate a predecessor");
                }
            }
        }
        return true;
    }

    // Reducibility: an edge to a block at or before its source in reverse postorder (a retreating edge)
    // must target a block that dominates the source.
    fn cfg_ok(self: &mut Self, name: str, b: &Body) bool {
        for k in 0..b.blocks.len() {
            let tm = b.insts[(b.blocks[k].start + b.blocks[k].len - 1) as usize];
            b.succ_edges(tm, &mut self.succ);
            for e in 0..self.succ.len() {
                let s = b.edge_target(self.succ[e]);
                if self.order[s as usize] <= self.order[k] && !self.dominates(s, k as u32) {
                    return self.fail_body(name, "the CFG is irreducible: a loop has two entries");
                }
            }
        }
        return true;
    }

    // Each operand is dominated by its definition: an instruction earlier in the same block, or in a
    // dominating block; a block parameter of a dominating block.
    fn uses_ok(self: &mut Self, name: str, b: &Body) bool {
        for k in 0..b.blocks.len() {
            let blk = b.blocks[k];
            for j in 0..blk.len {
                let i = blk.start + j;
                let t = b.insts[i as usize];
                let f = op_form(t.op);
                if !self.use_ok(k as u32, i, t.a, operand_a(f)) || !self.use_ok(k as u32, i, t.b, operand_b(f)) || !self.use_ok(
                    k as u32,
                    i,
                    t.c,
                    operand_c(f),
                ) {
                    return self.fail_at(name, b, i, "an operand its definition does not dominate");
                }
                if !self.list_uses_ok(b, k as u32, i, t, f) {
                    return self.fail_at(name, b, i, "a listed operand its definition does not dominate");
                }
            }
        }
        return true;
    }

    const fn use_ok(self: &Self, blk: u32, i: u32, v: Value, is_value: bool) bool {
        if !is_value || v == VNONE {
            return true;
        }
        if (v & VPARAM) != 0 {
            return self.dominates(self.param_block[(v & ~VPARAM) as usize], blk);
        }
        let d = v & ~VFLAG;
        let db = self.def_block[d as usize];
        return use_dom_valid(db == blk, d, i, db != blk && self.dominates(db, blk));
    }

    // The values of a call's argument list, a vector operation's operands and each edge's arguments: an
    // edge argument is used at the end of the edge's source block.
    const fn list_uses_ok(self: &Self, b: &Body, blk: u32, i: u32, t: Inst, f: u8) bool {
        if f == F_CALL || f == F_CALLIND {
            for k in 0..t.aux as u32 {
                if !self.use_ok(blk, i, b.pool[(t.c + k) as usize], true) {
                    return false;
                }
            }
        } else if f == F_VOP || f == F_ASM {
            for k in 0..t.b {
                if !self.use_ok(blk, i, b.pool[(t.a + k) as usize], true) {
                    return false;
                }
            }
        } else if f == F_JMP || f == F_BR || f == F_SWITCH {
            let mut n: u32 = 1;
            if f == F_BR {
                n = 2;
            } else if f == F_SWITCH {
                n = t.aux as u32 + 1;
            }
            for k in 0..n {
                let e = if f == F_JMP {
                    t.a
                } else if f == F_BR {
                    ast::pick(k == 0, t.b, t.c)
                } else {
                    b.switch_edge(t, k)
                };
                for x in 0..b.edge_nargs(e) {
                    if !self.use_ok(blk, i, b.edge_arg(e, x), true) {
                        return false;
                    }
                }
            }
        }
        return true;
    }
}

// Per form, whether its operand `a` (bit 1) or `b` (bit 2) is a value; a byte indexes the 256 entries.
const FORM_OPS: [u8; 256] = operand_bits();

pub(package) const U_A: u8 = 1;
pub(package) const U_B: u8 = 2;
pub(package) const U_C: u8 = 4;
pub(package) const U_POOL: u8 = 8;
pub(package) const U_EDGE: u8 = 16;

const OP_USES: [u8; 256] = op_use_table();

const fn operand_bits() [u8; 256] {
    let mut t = [0u8; 256];
    let a: [u8; 13] = [
        F_UN,
        F_BIN,
        F_CMP,
        F_OVF,
        F_TRI,
        F_PTRADD,
        F_LOAD,
        F_STORE,
        F_CALLIND,
        F_BR,
        F_SWITCH,
        F_RET,
        F_SYS,
    ];
    let b: [u8; 8] = [F_BIN, F_CMP, F_OVF, F_TRI, F_PTRADD, F_STORE, F_PANIC, F_SYS];
    for f in a {
        // A form stays below the 256 entries.
        t[f as usize] |= 1;
    }
    for f in b {
        t[f as usize] |= 2;
    }
    return t;
}

const fn op_use_table() [u8; 256] {
    let forms = operand_bits();
    let ops: []OpInfo = OPS;
    let mut t = [0u8; 256];
    for op in 0..ops.len() {
        let f = ops[op].form;
        let mut m = forms[f as usize];
        if operand_c(f) {
            m |= U_C;
        }
        if f == F_CALL || f == F_CALLIND || f == F_VOP || f == F_ASM {
            m |= U_POOL;
        }
        if op as u8 == O_JMP || op as u8 == O_BR || op as u8 == O_SWITCH {
            m |= U_EDGE;
        }
        t[op] = m;
    }
    return t;
}

/// Packed operand-use flags (`U_*`) for opcode `op`: one unchecked table byte.
@always_inline
pub(package) const fn op_use_mask(op: u8) u8 {
    return OP_USES[op as usize];
}

/// Whether operand `a` of form `f` is a value.
@always_inline
pub(package) const fn operand_a(f: u8) bool {
    return (FORM_OPS[f as usize] & 1) != 0;
}

/// Whether operand `b` of form `f` is a value (VNONE allowed where optional).
@always_inline
pub(package) const fn operand_b(f: u8) bool {
    return (FORM_OPS[f as usize] & 2) != 0;
}

/// The values instruction `t` of `b` uses into `out`: its operands, a call's arguments, a vector operation's
/// or an assembly statement's operands; not its edges' arguments.
@always_inline
pub(package) fn uses(b: &Body, t: Inst, out: &mut Vector<Value>) {
    out.truncate(0);
    uses_into(b, t, out);
}

/// `uses`, then the arguments of each edge of terminator `t`.
@always_inline
pub(package) fn uses_edges(b: &Body, t: Inst, out: &mut Vector<Value>) {
    out.truncate(0);
    let m = op_use_mask(t.op);
    if (m & U_A) != 0 && t.a != VNONE {
        out.push(t.a);
    }
    if (m & U_B) != 0 && t.b != VNONE {
        out.push(t.b);
    }
    if (m & U_C) != 0 && t.c != VNONE {
        out.push(t.c);
    }
    if (m & U_POOL) != 0 {
        pool_uses(b, t, out);
    }
    if (m & U_EDGE) != 0 {
        edge_uses(b, t, out);
    }
}

/// `uses`, appended to `out`. Inline: the passes over a body call it per instruction.
@always_inline
pub(package) fn uses_into(b: &Body, t: Inst, out: &mut Vector<Value>) {
    let m = op_use_mask(t.op);
    if (m & U_A) != 0 && t.a != VNONE {
        out.push(t.a);
    }
    if (m & U_B) != 0 && t.b != VNONE {
        out.push(t.b);
    }
    if (m & U_C) != 0 && t.c != VNONE {
        out.push(t.c);
    }
    if (m & U_POOL) != 0 {
        pool_uses(b, t, out);
    }
}

// `uses_into` of the operands in the pool of `t`: a call's arguments, a vector operation's or an
// assembly statement's operands. Apart, so the common path saves no registers for its loops.
@noinline
fn pool_uses(b: &Body, t: Inst, out: &mut Vector<Value>) {
    if t.op == O_CALL || t.op == O_CALLIND {
        let s = t.c as usize;
        let n = t.aux as usize;
        if n != 0 {
            out.extend_from_slice(b.pool[s..s + n]);
        }
    } else {
        let s = t.a as usize;
        let n = t.b as usize;
        if n != 0 {
            out.extend_from_slice(b.pool[s..s + n]);
        }
    }
}

// Edge arguments of terminator `t`, appended to `out`. Apart from the hot path of `uses_edges`.
@noinline
fn edge_uses(b: &Body, t: Inst, out: &mut Vector<Value>) {
    let n = edge_count(t);
    for k in 0..n {
        let e = edge_of(b, t, k);
        let na = b.edge_nargs(e) as usize;
        if na != 0 {
            let s = e as usize + 2;
            out.extend_from_slice(b.pool[s..s + na]);
        }
    }
}

/// Whether body `b` of a package whose `protect` is `p` has a stack canary (`PROTECT_*`). A slot counts
/// only when a block that may return reads its address: one that ends the program (a panic, or
/// `unreachable` after a call that does not return, say with the message a failure path passes on) never
/// reaches the canary's check at the return, and passes nothing to another block.
pub(package) fn protected(p: u8, b: &Body) bool {
    if p == PROTECT_ALL {
        return true;
    }
    if p == PROTECT_NONE || b.slots.len() == 0 {
        return false;
    }
    let mut live = Vector::<bool>::new();
    live.resize_default(b.slots.len());
    let mut us = Vector::<Value>::new();
    let mut es = Vector::<u32>::new();
    for k in 0..b.blocks.len() {
        let bk = b.blocks[k];
        let end = b.insts[(bk.start + bk.len - 1) as usize].op;
        if end == O_UNREACHABLE || end == O_PANIC {
            continue;
        }
        for i in bk.start..bk.start + bk.len {
            let t = b.insts[i as usize];
            uses(b, t, &mut us);
            if is_terminator(t.op) {
                b.succ_edges(t, &mut es);
                for e in 0..es.len() {
                    for q in 0..b.edge_nargs(es[e]) {
                        us.push(b.edge_arg(es[e], q));
                    }
                }
            }
            for u in 0..us.len() {
                let v = us[u];
                if v != VNONE && (v & (VPARAM | VFLAG)) == 0 && b.insts[v as usize].op == O_SLOTADDR {
                    live[b.insts[v as usize].a as usize] = true;
                }
            }
        }
    }
    for k in 0..b.slots.len() {
        if live[k] && (p == PROTECT_SLOTS || p == PROTECT_LARGE && b.slots[k].size >= 8) {
            return true;
        }
    }
    return false;
}

/// Whether the address of a slot of `b`, or of an entry parameter `held` marks (an aggregate whose memory
/// the frame holds: one that arrives in registers), through address arithmetic, selects and block
/// parameters, is used but as an access's or a copy's address or a comparison's operand: a call, a store
/// of it, a return; not in a block that ends the program (`panic`, `unreachable`). True also when the
/// derivation does not settle in FRAME_ROUNDS rounds.
pub(package) fn frame_escapes(pk: &Package, b: &Body, held: []bool) bool {
    let mut any = b.slots.len() != 0;
    for p in 0..held.len() {
        any = any || held[p];
    }
    if !any {
        return false;
    }
    let ni = b.insts.len();
    let mut d = Vector::<bool>::new();
    d.resize_default(ni + b.params.len());
    for p in 0..held.len() {
        d[ni + b.blocks[0].param_start as usize + p] = held[p];
    }
    let mut uses_ = Vector::<Value>::new();
    let mut edges = Vector::<u32>::new();
    // Each round marks at least one more value or ends.
    for round in 0..FRAME_ROUNDS + 1 {
        if round == FRAME_ROUNDS {
            return true;
        }
        let mut changed = false;
        for k in 0..b.blocks.len() {
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                let der = t.op == O_SLOTADDR || t.op == O_PTRADD && derived(&d, ni, t.a) || t.op == O_SELECT && (derived(
                    &d,
                    ni,
                    t.b,
                ) || derived(&d, ni, t.c));
                if der && !d[i as usize] {
                    d[i as usize] = true;
                    changed = true;
                }
            }
            b.succ_edges(b.insts[(bk.start + bk.len - 1) as usize], &mut edges);
            for e in 0..edges.len() {
                let tb = b.blocks[b.edge_target(edges[e]) as usize];
                for q in 0..b.edge_nargs(edges[e]) {
                    let p = ni + (tb.param_start + q) as usize;
                    if derived(&d, ni, b.edge_arg(edges[e], q)) && !d[p] {
                        d[p] = true;
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    for k in 0..b.blocks.len() {
        let bk = b.blocks[k];
        // A block that ends the program lets no address outlive the frame.
        let end = b.insts[(bk.start + bk.len - 1) as usize].op;
        if end == O_PANIC || end == O_UNREACHABLE {
            continue;
        }
        for i in bk.start..bk.start + bk.len {
            let t = b.insts[i as usize];
            if t.op == O_PTRADD || t.op == O_SELECT || t.op == O_ICMP || t.op == O_LOAD || t.op == O_JMP || t.op == O_BR || t.op == O_SWITCH {
                continue;
            }
            // A store's, a copy's or a fill's address may be one (a copy's source too); a stored value or
            // a length may not.
            if t.op == O_STORE && derived(&d, ni, t.b) || (t.op == O_MEMCPY || t.op == O_MEMSET) && derived(&d, ni, t.c) {
                return true;
            }
            if t.op == O_STORE || t.op == O_MEMCPY || t.op == O_MEMSET {
                continue;
            }
            if t.op == O_CALL && (i + 2 != bk.start + bk.len || b.insts[i as usize + 1].op != O_RET) {
                let esc = pk.syms[b.syms[t.a as usize] as usize].esc;
                for q in 0..t.aux as u32 {
                    let v = b.pool[(t.c + q) as usize];
                    if derived(&d, ni, v) && !by_value(b, held, t, v) && (q >= 64 || (esc & 1u64 << q as u64) != 0) {
                        return true;
                    }
                }
                continue;
            }
            uses(b, t, &mut uses_);
            for u in 0..uses_.len() {
                if derived(&d, ni, uses_[u]) && !by_value(b, held, t, uses_[u]) {
                    return true;
                }
            }
        }
    }
    return false;
}

// Whether value `v`, a use of call `t`, is an entry parameter `held` marks that `t` reads only as
// aggregate arguments: copies of its bytes, not its address.
const fn by_value(b: &Body, held: []bool, t: Inst, v: Value) bool {
    let e0 = b.blocks[0].param_start;
    if (v & VPARAM) == 0 || (v & ~VPARAM) < e0 || ((v & ~VPARAM) - e0) as usize >= held.len() || !held[((v & ~VPARAM) - e0) as usize] {
        return false;
    }
    if t.op != O_CALL && t.op != O_CALLIND || t.op == O_CALLIND && t.a == v {
        return false;
    }
    // The aggregate result's address follows the arguments.
    let na = b.pool[t.b as usize];
    let n = if (b.pool[t.b as usize + 2] & AGG) != 0 {
        na + 1
    } else {
        na
    };
    for k in 0..n {
        if b.pool[(t.c + k) as usize] == v && (k == na || (b.pool[(t.b + 3 + k) as usize] & AGG) == 0) {
            return false;
        }
    }
    return true;
}

// Whether value `v` is marked in `d` (instructions, then block parameters past `ni`).
const fn derived(d: &Vector<bool>, ni: usize, v: Value) bool {
    if v == VNONE || (v & VFLAG) != 0 {
        return false;
    }
    return if (v & VPARAM) != 0 {
        d[ni + (v & ~VPARAM) as usize]
    } else {
        d[v as usize]
    };
}

// `frame_escapes` derives addresses in at most FRAME_ROUNDS rounds.
const FRAME_ROUNDS: u32 = 8;

/// Whether operand `c` of form `f` is a value.
pub(package) const fn operand_c(f: u8) bool {
    return f == F_TRI || f == F_SYS;
}

/// Whether `t` is a machine type: a scalar, or a vector of 2 to 64 lanes of a scalar of up to 64 bits
/// whose size is at most 64 bytes.
pub(package) const fn type_ok(t: u8) bool {
    if !is_vec(t) {
        return t >= T_I8 && t <= T_PTR;
    }
    let e = t >> 3 & 7;
    let lg = t & 7;
    return t < 0x80 && e <= ELEM_F64 && lg >= 1 && lg <= 6 && type_bytes(t, 8) <= 64;
}

// The type a parameter or result of a signature passes in: an aggregate as its pointer.
const fn carrier(pt: u32) u8 {
    if (pt & AGG) != 0 {
        return T_PTR;
    }
    return pt as u8;
}

// Whether `s` indexes a signature of `b`'s pool whose aggregates index layouts of the pool.
const fn sig_valid(b: &Body, s: u32, ptr: u32) bool {
    if s == NONE || s as u64 + 3 > b.pool.len() as u64 {
        return false;
    }
    let np = b.pool[s as usize];
    let nfixed = b.pool[s as usize + 1];
    if np > MAX_ARGS || (nfixed & ~SIG_VARIADIC) > np || (nfixed & SIG_VARIADIC) == 0 && nfixed != np || s as u64 + 3 + np as u64 > b.pool.len() as u64 {
        return false;
    }
    for k in 0..np + 1 {
        let pt = if k == np {
            b.pool[s as usize + 2]
        } else {
            b.pool[(s + 3 + k) as usize]
        };
        if (pt & AGG) != 0 {
            let l = pt & ~AGG;
            if l as u64 + 3 > b.pool.len() as u64 || l as u64 + 3 + 2 * b.pool[l as usize + 2] as u64 > b.pool.len() as u64 {
                return false;
            }
            // Each leaf is a machine type inside the layout's size.
            for x in 0..b.pool[l as usize + 2] as usize {
                let lt = b.pool[l as usize + 4 + 2 * x];
                if lt > 255 || !type_ok(lt as u8) || b.pool[l as usize + 3 + 2 * x] as u64 + type_bytes(lt as u8, ptr) as u64 > b.pool[l as usize] as u64 {
                    return false;
                }
            }
        } else if k == np && pt == T_NONE as u32 {
            continue;
        } else if (pt & SIG_SEXT) != 0 && pt != (SIG_SEXT | T_I8 as u32) && pt != (SIG_SEXT | T_I16 as u32) || (pt & SIG_BOOL) != 0 && (k != np || pt != (SIG_BOOL | T_I8 as u32)) || (pt & SIG_NONNULL) != 0 && (k != np || pt != (SIG_NONNULL | T_PTR as u32)) || (pt & ~(SIG_SEXT | SIG_BOOL | SIG_NONNULL)) > 255 || !type_ok(
            pt as u8,
        ) {
            return false;
        }
    }
    return true;
}

// An integer or integer vector type.
const fn int_like(t: u8) bool {
    return is_int(t) || is_vec(t) && is_int(lane_type(t));
}

const fn float_like(t: u8) bool {
    return is_float(t) || is_vec(t) && is_float(lane_type(t));
}

// An integer constant's immediate fits its type.
const fn fits(t: Inst) bool {
    return t.ty == T_I64 || t.ty == T_PTR || t.b == 0 && (t.ty == T_I32 || t.a >> type_bits(t.ty, 8) == 0);
}

// The types an atomic operation takes: an integer of up to 64 bits or a pointer.
const fn atomic_type(t: u8) bool {
    return is_int(t) && t != T_I128 || t == T_PTR;
}

// Whether `o` is a memory order a load (`load`), a store (`store`), or both (a read-modify-write) takes.
const fn order_ok(o: u16, load: bool, store: bool) bool
    ensures |r| !(o > MO_SEQ_CST) || !r
    ensures |r| !(load && !store && o == MO_RELEASE) || !r
    ensures |r| !(!load && store && o == MO_ACQUIRE) || !r
    ensures |r| !(load && store && o <= MO_SEQ_CST) || r
{
    if o > MO_SEQ_CST {
        return false;
    }
    if load && store {
        return true;
    }
    if load {
        return o == MO_RELAXED || o == MO_ACQUIRE || o == MO_SEQ_CST;
    }
    return o == MO_RELAXED || o == MO_RELEASE || o == MO_SEQ_CST;
}

// Conversion `op` from `from` to `to`, lane-wise between vectors of one lane count.
const fn conv_ok(op: u8, from: u8, to: u8, ptr: u32) bool {
    if from == T_NONE || to == T_NONE {
        return false;
    }
    if op == O_BITCAST {
        return from != T_PTR && to != T_PTR && type_bytes(from, ptr) == type_bytes(to, ptr);
    }
    if is_vec(from) != is_vec(to) {
        return false;
    }
    if is_vec(from) && lanes(from) != lanes(to) {
        return false;
    }
    let f = ast::pick(is_vec(from), lane_type(from), from);
    let t = ast::pick(is_vec(to), lane_type(to), to);
    if op == O_SEXT || op == O_ZEXT {
        return is_int(f) && is_int(t) && t > f;
    }
    if op == O_TRUNC {
        return is_int(f) && is_int(t) && t < f;
    }
    if op == O_FPEXT {
        return f == T_F32 && t == T_F64;
    }
    if op == O_FPTRUNC {
        return f == T_F64 && t == T_F32;
    }
    if op == O_FPTOSI || op == O_FPTOUI {
        return is_float(f) && is_int(t);
    }
    if op == O_SITOFP || op == O_UITOFP {
        return is_int(f) && is_float(t);
    }
    if op == O_PTRTOINT {
        return f == T_PTR && is_int(t) && type_bytes(t, ptr) == ptr;
    }
    return is_int(f) && t == T_PTR && type_bytes(f, ptr) == ptr;
}

// Whether signature type `x` of body `bx` and `y` of `by` are one type: a scalar type, or two
// aggregate layouts of one size, alignment and leaves.
/// Whether a call of `b` with signature `ks` (a pool index) fits callee body `cb`'s signature: the same
/// result and parameter types, the variadic arguments past the fixed ones.
pub(package) const fn call_fits(cb: &Body, b: &Body, ks: u32) bool {
    let cs = cb.sig as usize;
    let k = ks as usize;
    let cn = cb.pool[cs];
    let kn = b.pool[k];
    let kfixed = b.pool[k + 1] & ~SIG_VARIADIC;
    let rx = cb.pool[cs + 2];
    let ry = b.pool[k + 2];
    let mut ok = if (rx & AGG) == 0 && (ry & AGG) == 0 {
        let fl = SIG_NONNULL | SIG_BOOL;
        (rx & ~fl) == (ry & ~fl) && ((ry & SIG_NONNULL) == 0 || (rx & SIG_NONNULL) != 0) && ((ry & SIG_BOOL) == 0 || (rx & SIG_BOOL) != 0)
    } else {
        same_type(cb, rx, b, ry)
    };
    ok = ok && if (cb.pool[cs + 1] & SIG_VARIADIC) != 0 {
        kfixed == cn
    } else {
        kn == cn
    };
    for q in 0..cn {
        ok = ok && q < kn && same_type(cb, cb.pool[cs + 3 + q as usize], b, b.pool[k + 3 + q as usize]);
    }
    return ok;
}

const fn same_type(bx: &Body, x: u32, by: &Body, y: u32) bool {
    if (x & AGG) == 0 || (y & AGG) == 0 {
        return x == y;
    }
    let lx = (x & ~AGG) as usize;
    let ly = (y & ~AGG) as usize;
    let n = bx.pool[lx + 2];
    if bx.pool[lx] != by.pool[ly] || bx.pool[lx + 1] != by.pool[ly + 1] || n != by.pool[ly + 2] {
        return false;
    }
    for k in 0..2 * n as usize {
        if bx.pool[lx + 3 + k] != by.pool[ly + 3 + k] {
            return false;
        }
    }
    return true;
}

// Signature `s` of body `b` as text: its parameter types then its result.
fn push_sig(b: &Body, s: usize, out: &mut String) {
    out.push_str("(");
    for k in 0..b.pool[s] as usize {
        if k != 0 {
            out.push_str(", ");
        }
        push_sig_type(b, b.pool[s + 3 + k], out);
    }
    if (b.pool[s + 1] & SIG_VARIADIC) != 0 {
        out.format_into(" fixed {}, ...", b.pool[s + 1] & ~SIG_VARIADIC);
    }
    out.push_str(") -> ");
    push_sig_type(b, b.pool[s + 2], out);
}

fn push_sig_type(b: &Body, t: u32, out: &mut String) {
    if (t & AGG) != 0 {
        let l = (t & ~AGG) as usize;
        out.format_into("agg{} align {} [", b.pool[l], b.pool[l + 1]);
        for k in 0..b.pool[l + 2] as usize {
            out.format_into("{}{} ", ast::pick(k == 0, "", ", "), b.pool[l + 3 + 2 * k]);
            lprint::push_type(b.pool[l + 4 + 2 * k] as u8, out);
        }
        out.push_str("]");
    } else {
        lprint::push_type(t as u8, out);
        out.push_str(
            ast::pick(
                (t & SIG_SEXT) != 0,
                ".s",
                ast::pick((t & SIG_BOOL) != 0, ".b", ast::pick((t & SIG_NONNULL) != 0, ".n", "")),
            ),
        );
    }
}

// --- Verifier core predicates and proofs ---

/// Whether accessing `size` bytes at byte offset `off` stays inside a slot of `sz` bytes.
pub(package) const fn slot_access_in_bounds(off: i64, size: u32, sz: i64) bool
    ensures |r| r == (sz >= 0 && off >= 0 && off <= sz && size as i64 <= sz - off)
{
    return sz >= 0 && off >= 0 && off <= sz && size as i64 <= sz - off;
}

/// Whether log2 access alignment `al` at byte offset `off` is permitted by slot alignment `sal`.
pub(package) const fn slot_align_valid(off: i64, al: u64, sal: u64) bool
    ensures |r| !r || al <= sal && al <= 15 && (off as u64 & (1u64 << al) - 1) == 0
{
    return al <= sal && al <= 15 && (off as u64 & (1u64 << al) - 1) == 0;
}

/// Whether immediate dominator `d` of a non-entry block with RPO number `ok` is in bounds and
/// strictly precedes `ok` in RPO (`od < ok`).
pub(package) const fn idom_parent_valid(nb: usize, d: u32, ok: u32, od: u32) bool
    ensures |r| r == (d as usize < nb && od < ok)
{
    return d as usize < nb && od < ok;
}

/// SSA use-dominance rule (`Verifier::use_ok`): either the definition strictly precedes the use
/// in the same block, or it lies in a strictly dominating block.
const fn use_dom_valid(same_blk: bool, d: u32, i: u32, dom: bool) bool
    ensures |r| r == (same_blk && d < i || !same_blk && dom)
{
    if same_blk {
        return d < i;
    }
    return dom;
}

// Every byte `x` in `[off, off + size)` of a valid slot access stays inside `[0, sz)`.
lemma slot_access_byte_in_bounds(off: i64, size: u32, sz: i64, x: i64)
    requires sz >= 0 && slot_access_in_bounds(off, size, sz)
    requires off <= x && x < off + size as i64
    ensures 0 <= x && x < sz
{}

// A valid log2 slot alignment implies exact shift-aligned offset (`(off >> al) << al == off`,
// i.e. low `al` bits zero so `off` is a multiple of `2^al`).
lemma slot_align_divides(off: u64, al: u64, sal: u64)
    requires off <= 0x7FFFFFFFFFFFFFFFu64
    requires slot_align_valid(off as i64, al, sal)
    ensures off >> al << al == off
{}

// Strict RPO descent along `idom` guarantees acyclicity (`od != ok`) and finite walk depth.
lemma dom_tree_strict_descent(nb: usize, d: u32, ok: u32, od: u32)
    requires idom_parent_valid(nb, d, ok, od)
    ensures od < ok && ok - od >= 1
    ensures ok != od
{}

// SSA use-dominance rejects self-use (`d == i`), forward same-block use (`d > i`), and
// cross-block use without dominance.
lemma use_dom_sound(same_blk: bool, d: u32, i: u32, dom: bool)
    ensures !(same_blk && d >= i) || !use_dom_valid(same_blk, d, i, dom)
    ensures !(!same_blk && !dom) || !use_dom_valid(same_blk, d, i, dom)
{}

// Conversion soundness over all scalar machine types and pointer widths: `T_NONE` is rejected,
// `O_BITCAST` rejects pointers and preserves byte width, `sext`/`zext` strictly widen, and `trunc`
// strictly narrows.
@prove_exhaustive
lemma conv_ok_rules(op: u8, from: u8, to: u8, ptr64: bool)
    requires op >= O_SEXT && op <= O_INTTOPTR && from <= T_PTR && to <= T_PTR
    ensures conv_ok_check(
        op,
        from,
        to,
        if ptr64 {
            8u32
        } else {
            4u32
        },
    )
{}

const fn conv_ok_check(op: u8, from: u8, to: u8, ptr: u32) bool {
    let ok = conv_ok(op, from, to, ptr);
    if from == T_NONE || to == T_NONE {
        return !ok;
    }
    if op == O_BITCAST {
        return !ok || from != T_PTR && to != T_PTR && type_bytes(from, ptr) == type_bytes(to, ptr);
    }
    if op == O_SEXT || op == O_ZEXT {
        return !ok || from < to;
    }
    if op == O_TRUNC {
        return !ok || to < from;
    }
    return true;
}

/// Compute reverse postorder of reachable blocks of `b`: `order` lists blocks in RPO, and `pos[k]` is
/// block `k`'s index in `order` (or `NONE` if unreachable).
pub(package) fn rpo(b: &Body, pos: &mut Vector<u32>, order: &mut Vector<u32>) {
    let nb = b.blocks.len();
    pos.truncate(0);
    pos.resize_default(nb);
    for k in 0..nb {
        pos[k] = NONE;
    }
    order.truncate(0);
    if nb == 0 {
        return;
    }
    let mut seen = Vector::<bool>::new();
    seen.resize_default(nb);
    let mut stack = Vector::<u64>::new();
    let mut succ = Vector::<u32>::new();
    seen[0] = true;
    stack.push(0);
    while stack.len() != 0 {
        let top = stack.len() - 1;
        let blk = (stack[top] >> 32) as u32;
        let next = stack[top] as u32;
        let tm = b.insts[(b.blocks[blk as usize].start + b.blocks[blk as usize].len - 1) as usize];
        b.succ_edges(tm, &mut succ);
        if next < succ.len() as u32 {
            stack[top] = blk as u64 << 32 | (next + 1) as u64;
            let s = b.edge_target(succ[next as usize]);
            if !seen[s as usize] {
                seen[s as usize] = true;
                stack.push(s as u64 << 32);
            }
            continue;
        }
        order.push(blk);
        stack.truncate(top);
    }
    let n = order.len();
    for k in 0..n / 2 {
        let x = order[k];
        order[k] = order[n - 1 - k];
        order[n - 1 - k] = x;
    }
    for k in 0..n {
        pos[order[k] as usize] = k as u32;
    }
}
