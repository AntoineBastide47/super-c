// LIR package-level interprocedural call-graph, effects, summaries, and flag stamping.
import lir::opt::core as *;
import lir::opt::dce_dedup as *;
import lir::opt::analysis as *;
import lir::opt::walk_ifconv as *;
import lir::opt::simd_fold as *;
import lir::opt::combines as *;
import lir::opt::mem_hoist as *;
import lir::opt::simplify as *;
import lir::opt::const_fold as *;
import lir::opt::pkg_xform as *;
import lir::ir as *;
import lir::verify as lv;
import lir::inline as il;
import utils::par as par;
import ast::ast as ast;

pub(module) const CS_CHUNK: usize = 256;

// Parallel chunk context for scanning bodies with constant read-only stack slots (`const_slots`).
pub(module) struct CsCtx {
    pub(module) pk: *const Package,
    pub(module) owner: *const u32,
    pub(module) cand: *mut bool,
    pub(module) held: usize,
}

pub(module) fn cs_chunk(ctx: *mut void, c: usize) {
    // Safety: `ctx` outlives `par::chunks`, `pk`/`owner` are immutable, and chunk `c` writes disjoint indices in `cand`.
    let x = unsafe &*(ctx as *const CsCtx);
    let pk = unsafe &*x.pk;
    let mut cs = ConstSlot::new();
    for k in c * CS_CHUNK..(c * CS_CHUNK + CS_CHUNK).min(x.held) {
        unsafe x.cand[k] = unsafe x.owner[k] != NONE && pk.bodies[k].slots.len() != 0 && cs.scan(pk, &pk.bodies[k]);
    }
}

// Per-body analyzer that checks whether a stack slot is written only with constants in entry/init
// before escaping or being read, then materializes its byte image and relocations for `.rodata` promotion.
pub(module) struct ConstSlot {
    pub(module) slot: Vector<u32>, // instruction id -> backing slot id (`NONE` if unrelated)
    pub(module) off: Vector<u64>, // constant byte offset within slot, or `OFF_VAR` if dynamic
    pub(module) bad: Vector<bool>, // true if slot has non-constant, overlapping, or post-read writes
    pub(module) has: Vector<bool>,
    pub(module) adds: Vector<u32>,
    pub(module) us: Vector<Value>,
    pub(module) es: Vector<u32>,
    pub(module) stores: Vector<u32>,
    pub(module) bytes: Vector<u8>,
    pub(module) set: Vector<bool>,
    pub(module) relocs: Vector<Reloc>,
    pub(module) cnt: Vector<u32>,
    pub(module) work: Vector<u32>,
    pub(module) hold_bad: Vector<bool>,
    pub(module) held: Vector<(u32, u32)>,
}

extend ConstSlot {
    pub(module) const fn new() ConstSlot {
        return ConstSlot {};
    }

    // Identifies stack slots `<= CONST_SLOT_BYTES` initialized exclusively by constant stores and
    // read via indexed loads or read-only aggregate view calls, so `ConstSlot::fill_bytes` can
    // promote them to immutable static `.rodata` globals. Disqualifies any slot whose address
    // escapes through edges, mutable calls, non-constant stores, or volatile accesses.
    pub(module) fn scan(self: &mut Self, pk: &Package, b: &Body) bool {
        let n = b.insts.len();
        let mut cstore = false;
        let mut indexed = false;
        let ptr = pk.ptr_bytes;
        self.adds.truncate(0);
        for i in 0..n {
            let t = b.insts[i];
            if t.op == O_STORE {
                cstore = cstore || self.known(b, t.b, ptr) && (t.a & (VPARAM | VFLAG)) == 0 && (b.insts[t.a as usize].op == O_SLOTADDR || b.insts[t.a as usize].op == O_PTRADD);
            } else if t.op == O_SLOTADDR || t.op == O_PTRADD {
                indexed = indexed || t.op == O_PTRADD && t.b != VNONE && (t.a & (VPARAM | VFLAG)) == 0 && b.insts[t.a as usize].op == O_SLOTADDR;
                self.adds.push(i as u32);
            } else if t.op == O_CALL {
                for k in 0..t.aux {
                    let v = b.pool[(t.c + k) as usize];
                    indexed = indexed || (v & (VPARAM | VFLAG)) == 0 && v != VNONE && b.insts[v as usize].op == O_SLOTADDR;
                }
            }
        }
        if !cstore || !indexed {
            return false;
        }
        fill(&mut self.slot, n, NONE);
        fill(&mut self.off, n, 0);
        fill(&mut self.bad, b.slots.len(), false);
        fill(&mut self.hold_bad, b.slots.len(), false);
        self.held.truncate(0);
        for q in 0..self.adds.len() {
            let i = self.adds[q] as usize;
            let t = b.insts[i];
            if t.op == O_SLOTADDR && t.a as usize < b.slots.len() {
                let sz = b.slots[t.a as usize].size;
                if sz == 0 || sz > CONST_SLOT_BYTES {
                    self.bad[t.a as usize] = true;
                } else {
                    self.slot[i] = t.a;
                }
            }
        }
        let mut changed = true;
        let mut pass: u32 = 0;
        while changed {
            if pass == CONST_PASSES {
                return false;
            }
            pass += 1;
            changed = false;
            for q in 0..self.adds.len() {
                let i = self.adds[q] as usize;
                let t = b.insts[i];
                if t.op != O_PTRADD || self.slot[i] != NONE || !self.gives(t.a) {
                    continue;
                }
                let base = self.off[t.a as usize];
                self.slot[i] = self.slot[t.a as usize];
                self.off[i] = if t.b != VNONE || base == OFF_VAR {
                    OFF_VAR
                } else {
                    base.wrapping_add(((t.c as i32) as i64) as u64)
                };
                changed = true;
            }
        }
        self.stores.truncate(0);
        for i in 0..n {
            let t = b.insts[i];
            if t.op >= O_JMP && t.op <= O_SWITCH {
                b.succ_edges(t, &mut self.es);
                for q in 0..self.es.len() {
                    for x in 0..b.edge_nargs(self.es[q]) {
                        let v = b.edge_arg(self.es[q], x);
                        if self.gives(v) {
                            self.bad[self.slot[v as usize] as usize] = true;
                            self.hold_bad[self.slot[v as usize] as usize] = true;
                        }
                    }
                }
            }
            if t.op == O_SLOTADDR {
                continue;
            }
            if t.op == O_CALL {
                let sy = pk.syms[b.syms[t.a as usize] as usize];
                let ro = ~(sy.wargs | sy.esc);
                let nf = b.pool[t.b as usize + 1] & ~SIG_FLAGS;
                let view = REF_INNER | REF_READONLY;
                for k in 0..t.aux {
                    let v = b.pool[(t.c + k) as usize];
                    if !self.gives(v) {
                        continue;
                    }
                    let agg = k < nf && self.off[v as usize] == 0 && (b.pool[(t.b + 3 + k) as usize] & AGG) != 0;
                    if !(agg && k < 64 && (ro >> k as u64 & 1) != 0 && self.by_address(pk, b, v)) {
                        self.bad[self.slot[v as usize] as usize] = true;
                    }
                    if !(agg && sy.def != NONE && k as usize < pk.bodies[sy.def as usize].refs.len() && (pk.bodies[sy.def as usize].refs[k as usize] & view) == view) {
                        self.hold_bad[self.slot[v as usize] as usize] = true;
                    }
                }
                continue;
            }
            if t.op == O_STORE && (t.aux & MEM_VOLATILE) == 0 && self.gives(t.a) && self.gives(t.b) && self.off[t.b as usize] != OFF_VAR && self.off[t.a as usize] != OFF_VAR && self.off[t.a as usize].wrapping_add(
                ((t.c as i32) as i64) as u64,
            ) == 0 && self.slot[t.a as usize] != self.slot[t.b as usize] {
                self.held.push((self.slot[t.b as usize], self.slot[t.a as usize]));
                self.bad[self.slot[t.a as usize] as usize] = true;
                self.hold_bad[self.slot[t.b as usize] as usize] = true;
                continue;
            }
            lv::uses(b, t, &mut self.us);
            let mut keep = VNONE;
            if t.op == O_LOAD && (t.aux & MEM_VOLATILE) == 0 || t.op == O_PTRADD {
                keep = t.a;
            } else if t.op == O_STORE && (t.aux & MEM_VOLATILE) == 0 && self.gives(t.a) && self.off[t.a as usize] != OFF_VAR && self.known(
                b,
                t.b,
                ptr,
            ) {
                keep = t.a;
                self.slot[i] = self.slot[t.a as usize];
                self.off[i] = self.off[t.a as usize];
                self.stores.push(i as u32);
            }
            for q in 0..self.us.len() {
                let v = self.us[q];
                if self.gives(v) && (v != keep || q != 0) {
                    self.bad[self.slot[v as usize] as usize] = true;
                }
                if self.gives(v) && !(t.op == O_STORE && q == 0 && v == t.a) {
                    self.hold_bad[self.slot[v as usize] as usize] = true;
                }
            }
            if t.op == O_STORE && keep == VNONE && self.gives(t.a) {
                self.bad[self.slot[t.a as usize] as usize] = true;
            }
        }
        for q in 0..self.held.len() {
            let (s, h) = self.held[q];
            if self.hold_bad[h as usize] {
                self.bad[s as usize] = true;
            }
        }
        fill(&mut self.has, b.slots.len(), false);
        for q in 0..self.stores.len() {
            self.has[self.slot[self.stores[q] as usize] as usize] = true;
        }
        let mut any = false;
        for s in 0..b.slots.len() {
            any = any || self.has[s] && !self.bad[s];
        }
        return any;
    }

    pub(module) fn fill_bytes(self: &mut Self, b: &Body, s: u32, ptr: u32) bool {
        if self.bad[s as usize] || !self.has[s as usize] {
            return false;
        }
        let size = b.slots[s as usize].size;
        self.bytes.truncate(0);
        self.set.truncate(0);
        self.relocs.truncate(0);
        for _ in 0..size {
            self.bytes.push(0);
            self.set.push(false);
        }
        let mut n: u32 = 0;
        for q in 0..self.stores.len() {
            let i = self.stores[q] as usize;
            let t = b.insts[i];
            if self.slot[i] != s {
                continue;
            }
            let ty = b.insts[t.b as usize].ty;
            if !(is_int(ty) && ty != T_I128 || ty == T_F32 || ty == T_F64 || ty == T_PTR) {
                return false;
            }
            let w = type_bytes(ty, ptr) as u64;
            let at = self.off[i].wrapping_add(((t.c as i32) as i64) as u64);
            if at >= size as u64 || at + w > size as u64 {
                return false;
            }
            let mut bits: u64 = 0;
            let mut sym = NONE;
            let mut add: i64 = 0;
            if !self.image(b, t.b, ptr, 0, &mut bits, &mut sym, &mut add) {
                return false;
            }
            if sym != NONE {
                self.relocs.push(Reloc { offset: at as u32, sym: sym, addend: add });
            }
            for q in 0..w {
                if self.set[(at + q) as usize] {
                    return false;
                }
                self.set[(at + q) as usize] = true;
                self.bytes[(at + q) as usize] = (bits >> 8 * q) as u8;
            }
            n += 1;
        }
        return n != 0;
    }

    pub(module) const fn can_fold_load(self: &Self, pk: &Package, ty: u8, off: i64, w: i64, unit: u32) bool {
        if ty == T_PTR {
            for r in 0..self.relocs.len() {
                let rl = self.relocs[r];
                if rl.offset as i64 == off {
                    let y = pk.syms[rl.sym as usize];
                    return (y.linkage == SL_GLOBAL || y.unit == unit) && rl.addend >= i32::MIN as i64 && rl.addend <= i32::MAX as i64;
                }
            }
            return false;
        }
        if !(is_int(ty) && ty != T_I128 || ty == T_F32 || ty == T_F64) {
            return false;
        }
        for r in 0..self.relocs.len() {
            let ro = self.relocs[r].offset as i64;
            if ro < off + w && ro + pk.ptr_bytes as i64 > off {
                return false;
            }
        }
        for q in 0..w {
            if !self.set[(off + q) as usize] {
                return false;
            }
        }
        return true;
    }

    pub(module) fn apply_fold_load(self: &Self, b: &mut Body, i: usize, ty: u8, off: i64, w: i64) {
        if ty == T_PTR {
            for r in 0..self.relocs.len() {
                let rl = self.relocs[r];
                if rl.offset as i64 == off {
                    let bs = b.ref_sym(rl.sym);
                    b.insts[i] = Inst {
                        op: O_SYMADDR,
                        ty: T_PTR,
                        aux: 0,
                        a: bs,
                        b: (rl.addend as i32) as u32,
                        c: VNONE,
                    };
                    return;
                }
            }
            return;
        }
        let mut bits: u64 = 0;
        for q in 0..w {
            bits |= self.bytes[(off + q) as usize] as u64 << (8 * q) as u64;
        }
        if ty == T_F32 || ty == T_F64 {
            b.insts[i] = Inst { op: O_FCONST, ty: ty, aux: 0, a: bits as u32, b: (bits >> 32) as u32, c: VNONE };
        } else {
            b.insts[i] = iconst(ty, bits);
        }
    }

    pub(module) const fn gives(self: &Self, v: Value) bool {
        return (v & (VPARAM | VFLAG)) == 0 && v != VNONE && self.slot[v as usize] != NONE;
    }

    const fn by_address(self: &Self, pk: &Package, b: &Body, v: Value) bool {
        let size = b.slots[self.slot[v as usize] as usize].size;
        return pk.arg_copy == 0 || size > pk.arg_copy && size > 2 * pk.ptr_bytes;
    }

    pub(module) fn known(self: &Self, b: &Body, v: Value, ptr: u32) bool {
        let mut bits: u64 = 0;
        let mut sym = NONE;
        let mut add: i64 = 0;
        return self.image(b, v, ptr, 0, &mut bits, &mut sym, &mut add);
    }

    fn image(self: &Self, b: &Body, v: Value, ptr: u32, depth: u32, bits: &mut u64, sym: &mut u32, add: &mut i64) bool {
        if (v & (VPARAM | VFLAG)) != 0 || v == VNONE || depth > 3 {
            return false;
        }
        let t = b.insts[v as usize];
        if t.op == O_ICONST || t.op == O_FCONST {
            *bits = t.b as u64 << 32 | t.a as u64;
            return true;
        }
        if t.op == O_SYMADDR {
            *bits = 0;
            *sym = b.syms[t.a as usize];
            *add = t.b as i32;
            return true;
        }
        if t.op == O_PTRTOINT && type_bytes(t.ty, ptr) == ptr || t.op == O_ZEXT {
            if !self.image(b, t.a, ptr, depth + 1, bits, sym, add) {
                return false;
            }
            let w = type_bytes(b.insts[t.a as usize].ty, ptr);
            if w < 8 {
                *bits = *bits & (1u64 << 8 * w as u64) - 1;
            }
            return true;
        }
        if t.op == O_OR {
            let mut x: u64 = 0;
            let mut y: u64 = 0;
            let mut sx = NONE;
            let mut sy = NONE;
            if !self.image(b, t.a, ptr, depth + 1, &mut x, &mut sx, add) || !self.image(
                b,
                t.b,
                ptr,
                depth + 1,
                &mut y,
                &mut sy,
                add,
            ) || sx != NONE && sy != NONE {
                return false;
            }
            let m = if ptr >= 8 {
                u64::MAX
            } else {
                (1u64 << 8 * ptr as u64) - 1
            };
            if sx != NONE && (y & m) != 0 || sy != NONE && (x & m) != 0 {
                return false;
            }
            *bits = x | y;
            *sym = ast::pick(sx != NONE, sx, sy);
            return true;
        }
        return false;
    }

    pub(module) fn drop_unused(self: &mut Self, b: &mut Body) {
        let n = b.insts.len();
        fill(&mut self.cnt, n, 0);
        for i in 0..n {
            let t = b.insts[i];
            if t.op >= O_JMP && t.op <= O_SWITCH {
                b.succ_edges(t, &mut self.es);
                for q in 0..self.es.len() {
                    for x in 0..b.edge_nargs(self.es[q]) {
                        let v = b.edge_arg(self.es[q], x);
                        if (v & (VPARAM | VFLAG)) == 0 && v != VNONE {
                            self.cnt[v as usize] += 1;
                        }
                    }
                }
            }
            lv::uses(b, t, &mut self.us);
            for q in 0..self.us.len() {
                let v = self.us[q];
                if (v & (VPARAM | VFLAG)) == 0 && v != VNONE {
                    self.cnt[v as usize] += 1;
                }
            }
        }
        while self.work.len() != 0 {
            let v = self.work.pop().unwrap();
            if (v & (VPARAM | VFLAG)) != 0 || v == VNONE || self.cnt[v as usize] != 0 {
                continue;
            }
            let t = b.insts[v as usize];
            if t.op != O_OR && t.op != O_ZEXT && t.op != O_PTRTOINT && t.op != O_SYMADDR {
                continue;
            }
            b.insts[v as usize] = iconst(T_I8, 0);
            if t.op != O_SYMADDR {
                self.read_less(t.a);
            }
            if t.op == O_OR {
                self.read_less(t.b);
            }
        }
    }

    fn read_less(self: &mut Self, v: Value) {
        if (v & (VPARAM | VFLAG)) != 0 || v == VNONE {
            return;
        }
        self.cnt[v as usize] -= 1;
        if self.cnt[v as usize] == 0 {
            self.work.push(v);
        }
    }
}

/// CSR call-graph and argument-forwarding table across all bodies in a package.
/// Built once in parallel by `calls_of` for bottom-up effect/escape propagation and dead-argument analysis.
pub(package) struct Calls {
    pub(package) at: Vector<u32>, // per-body CSR offsets into `callee`/`live`/`arg_at`
    pub(package) callee: Vector<u32>, // callee body index per call site
    pub(package) live: Vector<bool>, // true if call site is outside panic/unreachable blocks
    pub(package) arg_at: Vector<u32>, // per-call-site CSR offsets into `arg`/`bits`
    pub(package) arg: Vector<u32>,
    pub(package) bits: Vector<u64>,
}

pub(package) fn calls_of(p: &Package, bodies: &Vector<Body>, held: u32, cs: &mut Calls, jobs: u32) {
    let hd = &p.held;
    let mut bounds = Vector::<u32>::new();
    chunk_bounds(bodies, held as usize, &mut bounds);
    let mut chunks = Vector::<CallChunk>::with_capacity(bounds.len());
    for c in 0..bounds.len() {
        let lo = if c == 0 {
            0usize
        } else {
            bounds[c - 1] as usize
        };
        chunks.push(CallChunk::new(lo, bounds[c] as usize));
    }
    let mut cx = CallCtx { p: p, bodies: bodies, chunks: chunks.as_mut_ptr() };
    par::chunks(chunks.len(), jobs, call_chunk, (&mut cx) as *mut CallCtx);
    let (mut nc, mut na) = (1usize, 1usize);
    for k in held as usize..bodies.len() {
        let h = k - held as usize;
        nc += (hd.at[h + 1] - hd.at[h]) as usize;
    }
    for c in 0..chunks.len() {
        nc += chunks[c].c.callee.len();
        na += chunks[c].c.arg.len();
    }
    cs.callee.reserve_exact(nc);
    cs.live.reserve_exact(nc);
    cs.arg_at.reserve_exact(nc);
    cs.arg.reserve_exact(na);
    cs.bits.reserve_exact(na);
    let mut c: usize = 0;
    for k in 0..bodies.len() {
        cs.at.push(cs.callee.len() as u32);
        if k as u32 >= held {
            let h = k - held as usize;
            for q in hd.at[h]..hd.at[h + 1] {
                let sy = p.syms[hd.calls[q as usize] as usize];
                if sy.kind == SK_FUNC && sy.def != NONE {
                    cs.callee.push(sy.def);
                    cs.live.push(false);
                    cs.arg_at.push(cs.arg.len() as u32);
                }
            }
            continue;
        }
        while k >= chunks[c].hi {
            c += 1;
        }
        let ch = &chunks[c];
        let i = k - ch.lo;
        let (c0, c1) = (ch.c.at[i] as usize, ch.c.at[i + 1] as usize);
        let (a0, a1) = (ch.aat[i], ch.aat[i + 1]);
        let base = cs.arg.len() as u32;
        cs.callee.extend_from_slice(ch.c.callee[c0..c1]);
        cs.live.extend_from_slice(ch.c.live[c0..c1]);
        for x in c0..c1 {
            cs.arg_at.push(ch.c.arg_at[x] - a0 + base);
        }
        cs.arg.extend_from_slice(ch.c.arg[a0 as usize..a1 as usize]);
        cs.bits.extend_from_slice(ch.c.bits[a0 as usize..a1 as usize]);
    }
    cs.at.push(cs.callee.len() as u32);
    cs.arg_at.push(cs.arg.len() as u32);
}

// Per-worker slice of CSR call-graph output merged sequentially by `calls_of`.
pub(module) struct CallChunk {
    pub(module) lo: usize,
    pub(module) hi: usize,
    pub(module) c: Calls,
    pub(module) aat: Vector<u32>, // per-body starting offset into `c.arg` for re-basing on merge
}

extend CallChunk {
    pub(module) fn new(lo: usize, hi: usize) CallChunk {
        return CallChunk {
            lo: lo,
            hi: hi,
            c: Calls { at: Vector::<u32>::with_capacity(hi - lo + 1) },
            aat: Vector::<u32>::with_capacity(hi - lo + 1),
        };
    }
}

// Parallel dispatch context for `call_chunk`.
struct CallCtx {
    p: *const Package,
    bodies: *const Vector<Body>,
    chunks: *mut CallChunk,
}

fn call_chunk(ctx: *mut void, ci: usize) {
    // Safety: `ctx` outlives `par::chunks`, `p`/`bodies` are read-only, and worker `ci` owns `x.chunks + ci`.
    let x = unsafe &*(ctx as *const CallCtx);
    let p = unsafe &*x.p;
    let bodies = unsafe &*x.bodies;
    let ch = unsafe &mut *(x.chunks + ci);
    let cs = &mut ch.c;
    let nb = ch.hi - ch.lo;
    cs.at.reserve(nb + 1);
    ch.aat.reserve(nb + 1);
    cs.callee.reserve(nb * 4);
    cs.live.reserve(nb * 4);
    cs.arg_at.reserve(nb * 4);
    cs.arg.reserve(nb * 4);
    cs.bits.reserve(nb * 4);
    let mut ends = Vector::<bool>::new();
    for k in ch.lo..ch.hi {
        cs.at.push(cs.callee.len() as u32);
        ch.aat.push(cs.arg.len() as u32);
        let b = &bodies[k];
        fill(&mut ends, b.insts.len(), false);
        for x in 0..b.blocks.len() {
            let bk = b.blocks[x];
            let end = b.insts[(bk.start + bk.len - 1) as usize].op;
            if end == O_PANIC || end == O_UNREACHABLE {
                for i in bk.start..bk.start + bk.len {
                    ends[i as usize] = true;
                }
            }
        }
        for i in 0..b.insts.len() {
            let t = b.insts[i];
            let c = call_target(p, b, t);
            if c == NONE {
                if t.op != O_SYMADDR {
                    continue;
                }
                let sy = p.syms[b.syms[t.a as usize] as usize];
                if sy.kind == SK_FUNC && sy.def != NONE {
                    cs.callee.push(sy.def);
                    cs.live.push(false);
                    cs.arg_at.push(cs.arg.len() as u32);
                }
                continue;
            }
            cs.callee.push(c);
            cs.live.push(!ends[i]);
            cs.arg_at.push(cs.arg.len() as u32);
            if ends[i] {
                continue;
            }
            for q in 0..(t.aux as u32).min(64) {
                let mut m: u64 = 0;
                let r = root(b, b.pool[(t.c + q) as usize], &mut m);
                cs.arg.push(q | r as u32 << 8);
                cs.bits.push(m);
            }
        }
        for x in 0..b.syms.len() {
            let sy = p.syms[b.syms[x] as usize];
            if sy.kind != SK_DATA || sy.def == NONE || !p.data[sy.def as usize].readonly {
                continue;
            }
            let d = p.data[sy.def as usize];
            for r in d.relocs..d.relocs + d.nrelocs {
                let f = p.syms[p.relocs[r as usize].sym as usize];
                if f.kind == SK_FUNC && f.def != NONE {
                    cs.callee.push(f.def);
                    cs.live.push(false);
                    cs.arg_at.push(cs.arg.len() as u32);
                }
            }
        }
    }
    cs.at.push(cs.callee.len() as u32);
    ch.aat.push(cs.arg.len() as u32);
}

/// Compute interprocedural memory effects (`FX_*`), written args (`wargs`), escapes (`esc`), and byte spans (`sp`) as a least fixed point.
///
/// Note: held TUC bodies retain their recorded facts so clean and cached builds converge identically.
pub(package) fn effects(
    p: &Package,
    bodies: &Vector<Body>,
    cs: &Calls,
    wargs: &mut Vector<u64>,
    esc: &mut Vector<u64>,
    sp: &mut Vector<u64>,
    sp_at: &mut Vector<u32>,
    jobs: u32,
) Vector<u8> {
    let n = bodies.len();
    let held = ast::pick(p.held.body == NONE, n, p.held.body as usize);
    let mut fx = Vector::<u8>::with_capacity(n);
    wargs.truncate(0);
    esc.truncate(0);
    sp.truncate(0);
    sp_at.truncate(0);
    let mut pass = Vector::<u64>::new();
    let mut poff = Vector::<i64>::new();
    let mut at = Vector::<u32>::with_capacity(held + 1);
    let mut bounds = Vector::<u32>::new();
    chunk_bounds(bodies, held, &mut bounds);
    let mut chunks = Vector::<FxChunk>::with_capacity(bounds.len());
    for c in 0..bounds.len() {
        let lo = if c == 0 {
            0usize
        } else {
            bounds[c - 1] as usize
        };
        chunks.push(FxChunk::new(lo, bounds[c] as usize));
    }
    // Phase 1: Parallel per-body local effect/escape scan and reverse call/pass-through graph build.
    let mut cx = FxCtx { p: p, bodies: bodies, chunks: chunks.as_mut_ptr() };
    par::chunks(chunks.len(), jobs, fx_chunk, (&mut cx) as *mut FxCtx);
    let mut c: usize = 0;
    for k in 0..n {
        sp_at.push(sp.len() as u32);
        if k >= held {
            fx.push(p.held.fx[k - held]);
            wargs.push(p.held.wargs[k - held]);
            esc.push(p.held.esc[k - held]);
            let hd = &p.held;
            sp.extend_from_slice(hd.spans[hd.span_at[k - held] as usize..hd.span_at[k - held + 1] as usize]);
            continue;
        }
        while k >= chunks[c].hi {
            c += 1;
        }
        let ch = &chunks[c];
        let i = k - ch.lo;
        fx.push(ch.fx[i]);
        wargs.push(ch.w[i]);
        at.push(pass.len() as u32);
        pass.extend_from_slice(ch.pass[ch.at[i] as usize..ch.at[i + 1] as usize]);
        poff.extend_from_slice(ch.poff[ch.at[i] as usize..ch.at[i + 1] as usize]);
        sp.extend_from_slice(ch.sp[ch.sp_at[i] as usize..ch.sp_at[i + 1] as usize]);
        esc.push(ch.esc[i]);
    }
    sp_at.push(sp.len() as u32);
    at.push(pass.len() as u32);
    let mut rc_at = Vector::<u32>::new();
    let mut rc = Vector::<u32>::new();
    let mut rp_at = Vector::<u32>::new();
    let mut rp = Vector::<u32>::new();
    fill(&mut rc_at, n + 1, 0);
    fill(&mut rp_at, n + 1, 0);
    for k in 0..held {
        for x in cs.at[k]..cs.at[k + 1] {
            if cs.live[x as usize] {
                rc_at[cs.callee[x as usize] as usize + 1] += 1;
            }
        }
        for x in at[k]..at[k + 1] {
            rp_at[(pass[x as usize] >> 32) as usize + 1] += 1;
        }
    }
    for c in 0..n {
        rc_at[c + 1] += rc_at[c];
        rp_at[c + 1] += rp_at[c];
    }
    fill(&mut rc, rc_at[n] as usize, 0);
    let mut rc_site = Vector::<u32>::new();
    fill(&mut rc_site, rc_at[n] as usize, 0);
    fill(&mut rp, rp_at[n] as usize, 0);
    let mut rp_edge = Vector::<u32>::new();
    fill(&mut rp_edge, rp_at[n] as usize, 0);
    let mut put = Vector::<u32>::new();
    put.extend_copy(&rc_at);
    let mut putp = Vector::<u32>::new();
    putp.extend_copy(&rp_at);
    for k in 0..held {
        for x in cs.at[k]..cs.at[k + 1] {
            if cs.live[x as usize] {
                let c = cs.callee[x as usize] as usize;
                let idx = put[c] as usize;
                rc[idx] = k as u32;
                rc_site[idx] = x;
                put[c] = (idx + 1) as u32;
            }
        }
        for x in at[k]..at[k + 1] {
            let c = (pass[x as usize] >> 32) as usize;
            let idx = putp[c] as usize;
            rp[idx] = k as u32;
            rp_edge[idx] = x;
            putp[c] = (idx + 1) as u32;
        }
    }
    let pre_s = p.find_symbol("__sc_preempt_check");
    let pre_b = if pre_s != NONE && p.syms[pre_s as usize].def < held as u32 {
        p.syms[pre_s as usize].def
    } else {
        NONE
    };
    let can_s = p.find_symbol("__sc_cancel_tick");
    let can_b = if can_s != NONE && p.syms[can_s as usize].def < held as u32 {
        p.syms[can_s as usize].def
    } else {
        NONE
    };
    if pre_b != NONE {
        fx[pre_b as usize] = FX_PREEMPT;
        wargs[pre_b as usize] = 0;
        esc[pre_b as usize] = 0;
    }
    if can_b != NONE {
        fx[can_b as usize] = FX_READ | FX_PREEMPT;
        wargs[can_b as usize] = 0;
        esc[can_b as usize] = 0;
    }
    // Phase 2: Push-from-callee worklist fixpoint over call and arg-pass edges, then stall/slow/span passes.
    let mut queued = Vector::<bool>::new();
    fill(&mut queued, n, false);
    let mut work = Vector::<u32>::with_capacity(n);
    for k in 0..n {
        if (fx[k] & ~(FX_ARG | FX_SLOW)) != 0 || wargs[k] != 0 || esc[k] != 0 {
            queued[k] = true;
            work.push(k as u32);
        }
    }
    let mut qhead: usize = 0;
    let bound = n + 134 * held + 1;
    for _ in 0..bound {
        if qhead >= work.len() {
            stalls(&mut fx, bodies, cs, &rc_at, &rc, held);
            if pre_b != NONE {
                fx[pre_b as usize] = FX_PREEMPT;
            }
            if can_b != NONE {
                fx[can_b as usize] = FX_READ | FX_PREEMPT;
            }
            infer_slow_fx(p, bodies, &mut fx, &rc_at, &rc, held, pre_b, can_b, jobs);
            spans(sp, sp_at, esc, &pass, &poff, &at, held);
            return fx;
        }
        let c = work[qhead] as usize;
        qhead += 1;
        queued[c] = false;
        let fc = fx[c] & ~(FX_ARG | FX_SLOW);
        let wc = wargs[c];
        if fc != 0 || wc != 0 {
            for y in rc_at[c]..rc_at[c + 1] {
                let d = rc[y as usize] as usize;
                if d as u32 == pre_b || d as u32 == can_b {
                    continue;
                }
                let mut f = fx[d] | fc;
                let mut w = wargs[d];
                if wc != 0 {
                    let x = rc_site[y as usize] as usize;
                    for ay in cs.arg_at[x]..cs.arg_at[x + 1] {
                        let q = cs.arg[ay as usize] & 0xFF;
                        if (wc >> q as u64 & 1) == 0 {
                            continue;
                        }
                        let r = (cs.arg[ay as usize] >> 8) as u8;
                        if r == ROOT_ARGS {
                            w |= cs.bits[ay as usize];
                            f |= FX_ARG;
                        } else if r == ROOT_ANY {
                            f |= FX_WRITE;
                        }
                    }
                }
                if f != fx[d] || w != wargs[d] {
                    fx[d] = f;
                    wargs[d] = w;
                    if !queued[d] {
                        queued[d] = true;
                        work.push(d as u32);
                    }
                }
            }
        }
        let sc = esc[c];
        if sc != 0 {
            for y in rp_at[c]..rp_at[c + 1] {
                let d = rp[y as usize] as usize;
                if d as u32 == pre_b || d as u32 == can_b {
                    continue;
                }
                let e = pass[rp_edge[y as usize] as usize];
                if (sc >> (e >> 8 & 0xFF) & 1) != 0 {
                    let ns = esc[d] | 1u64 << (e & 0xFF);
                    if ns != esc[d] {
                        esc[d] = ns;
                        if !queued[d] {
                            queued[d] = true;
                            work.push(d as u32);
                        }
                    }
                }
            }
        }
    }
    assert(false, "opt: the effect inference does not settle");
    return fx;
}

pub(module) fn spans(
    sp: &mut Vector<u64>,
    sp_at: &Vector<u32>,
    esc: &Vector<u64>,
    pass: &Vector<u64>,
    poff: &Vector<i64>,
    at: &Vector<u32>,
    held: usize,
) {
    let n = sp_at.len() - 1;
    for k in 0..held {
        for x in sp_at[k]..sp_at[k + 1] {
            if (esc[k] >> (x - sp_at[k]) as u64 & 1) != 0 {
                sp[x as usize] = SPAN_ANY;
            }
        }
    }
    let np = pass.len();
    let mut from = Vector::<u32>::with_capacity(np);
    for k in 0..held {
        for _ in at[k]..at[k + 1] {
            from.push(k as u32);
        }
    }
    let mut into_at = Vector::<u32>::new();
    into_at.resize_default(n + 1);
    for x in 0..np {
        into_at[(pass[x] >> 32) as usize + 1] += 1;
    }
    for c in 0..n {
        into_at[c + 1] += into_at[c];
    }
    let mut into = Vector::<u32>::new();
    into.resize_default(np);
    let mut fill_at = Vector::<u32>::new();
    fill_at.extend_copy(&into_at);
    for x in 0..np {
        let c = (pass[x] >> 32) as usize;
        into[fill_at[c] as usize] = x as u32;
        fill_at[c] += 1;
    }
    let mut queued = Vector::<bool>::new();
    queued.resize_default(n);
    let mut work = Vector::<u32>::with_capacity(n);
    for c in 0..n {
        queued[c] = true;
        work.push(c as u32);
    }
    let bound = n + (sp.len() + 1) * (4 * SPAN_MAX as usize + 2);
    for _ in 0..bound {
        if work.len() == 0 {
            return;
        }
        let c = work.pop().unwrap() as usize;
        queued[c] = false;
        for y in into_at[c]..into_at[c + 1] {
            let x = into[y as usize] as usize;
            let k = from[x] as usize;
            let q = (pass[x] >> 8 & 0xFF) as u32;
            let r = sp_at[k] + (pass[x] & 0xFF) as u32;
            let s = if sp_at[c] + q < sp_at[c + 1] {
                sp[(sp_at[c] + q) as usize]
            } else {
                SPAN_ANY
            };
            let v = span_join(sp[r as usize], span_shift(s, poff[x]));
            if v != sp[r as usize] {
                sp[r as usize] = v;
                if !queued[k] {
                    queued[k] = true;
                    work.push(k as u32);
                }
            }
        }
    }
    assert(work.len() == 0, "opt: the parameter ranges do not settle");
}

fn stalls(fx: &mut Vector<u8>, bs: &Vector<Body>, cs: &Calls, rc_at: &Vector<u32>, rc: &Vector<u32>, held: usize) {
    let n = fx.len();
    let mut back = Vector::<bool>::with_capacity(n);
    for k in 0..n {
        back.push(k >= held && (fx[k] & FX_STALL) == 0);
    }
    let mut left = Vector::<u32>::new();
    fill(&mut left, held, 0);
    let mut work = Vector::<u32>::with_capacity(held);
    for k in 0..held {
        if (bs[k].pflags & PF_TOTAL) != 0 && (fx[k] & FX_STALL) == 0 {
            back[k] = true;
            work.push(k as u32);
            continue;
        }
        for x in cs.at[k]..cs.at[k + 1] {
            if cs.live[x as usize] && !back[cs.callee[x as usize] as usize] {
                left[k] += 1;
            }
        }
        if left[k] == 0 && (fx[k] & FX_STALL) == 0 {
            back[k] = true;
            work.push(k as u32);
        }
    }
    for _ in 0..held + 1 {
        if work.len() == 0 {
            break;
        }
        let c = work.pop().unwrap() as usize;
        for y in rc_at[c]..rc_at[c + 1] {
            let k = rc[y as usize] as usize;
            if back[k] || (fx[k] & FX_STALL) != 0 {
                continue;
            }
            left[k] -= 1;
            if left[k] == 0 {
                back[k] = true;
                work.push(k as u32);
            }
        }
    }
    for k in 0..held {
        if !back[k] {
            fx[k] |= FX_STALL;
        }
    }
}

fn own_effects(p: &Package, b: &Body, w: &mut u64, fs: &mut FxScratch, known_acyclic: bool) u8 {
    let total = (b.pflags & PF_TOTAL) != 0;
    let mut f: u8 = ast::pick(!total && !known_acyclic && has_stall_cycle(b, fs), FX_STALL, 0);
    for k in 0..b.blocks.len() {
        let bk = b.blocks[k];
        let end = b.insts[(bk.start + bk.len - 1) as usize].op;
        if end == O_PANIC || end == O_UNREACHABLE {
            if !total {
                f |= FX_STALL;
            }
            continue;
        }
        for i in bk.start..bk.start + bk.len {
            let t = b.insts[i as usize];
            if t.op == O_LOAD {
                if (t.aux & MEM_VOLATILE) != 0 {
                    f |= FX_READ | FX_WRITE;
                } else if !in_frame(b, t.a) {
                    f |= FX_READ;
                }
            } else if t.op == O_STORE || t.op == O_MEMSET {
                f |= write_effect(b, t.a, w);
                if (t.aux & MEM_VOLATILE) != 0 && t.op == O_STORE {
                    f |= FX_WRITE;
                }
            } else if t.op == O_MEMCPY {
                f |= write_effect(b, t.a, w);
                if !in_frame(b, t.b) {
                    f |= FX_READ;
                }
            } else if t.op == O_CALL {
                if call_target(p, b, t) != NONE {
                    continue;
                }
                f |= p.syms[b.syms[t.a as usize] as usize].fx & ~(FX_ARG | FX_SLOW);
            } else if t.op == O_SYS && sys_write_bytes(t.aux) != 0 && sys_no_escape_ptr(t.aux) {
                f |= write_effect(b, t.a, w);
            } else if writes_memory(t) {
                f |= FX_READ | FX_WRITE;
                if t.op == O_CALLIND || t.op == O_ASM || t.op == O_SYS {
                    f |= FX_STALL | FX_PREEMPT;
                }
            }
        }
    }
    return f;
}

const BODY_CHUNKS: u64 = 64;

fn chunk_bounds(bodies: &Vector<Body>, held: usize, out: &mut Vector<u32>) {
    out.truncate(0);
    let mut tot: u64 = 0;
    for k in 0..held {
        tot += bodies[k].insts.len() as u64;
    }
    let mut acc: u64 = 0;
    for k in 0..held {
        acc += bodies[k].insts.len() as u64;
        if k + 1 == held || acc * BODY_CHUNKS >= tot * (out.len() as u64 + 1) {
            out.push(k as u32 + 1);
        }
    }
}

// Per-worker local effect, write-mask, and parameter-escape summary slice merged by `effects`.
pub(module) struct FxChunk {
    pub(module) lo: usize,
    pub(module) hi: usize,
    pub(module) fx: Vector<u8>,
    pub(module) w: Vector<u64>, // parameter write bitmask per body
    pub(module) esc: Vector<u64>, // parameter escape bitmask per body
    pub(module) pass: Vector<u64>, // packed `(callee, caller_param, callee_param)` forwarding edges
    pub(module) poff: Vector<i64>,
    pub(module) at: Vector<u32>,
    pub(module) sp: Vector<u64>,
    pub(module) sp_at: Vector<u32>,
}

extend FxChunk {
    pub(module) fn new(lo: usize, hi: usize) FxChunk {
        return FxChunk {
            lo: lo,
            hi: hi,
            fx: Vector::<u8>::with_capacity(hi - lo),
            w: Vector::<u64>::with_capacity(hi - lo),
            esc: Vector::<u64>::with_capacity(hi - lo),
            at: Vector::<u32>::with_capacity(hi - lo + 1),
            sp_at: Vector::<u32>::with_capacity(hi - lo + 1),
        };
    }
}

// Parallel dispatch context for `fx_chunk`.
struct FxCtx {
    p: *const Package,
    bodies: *const Vector<Body>,
    chunks: *mut FxChunk,
}

fn fx_chunk(ctx: *mut void, c: usize) {
    // Safety: `ctx` outlives `par::chunks`, `p`/`bodies` are read-only, and chunk `c` owns `x.chunks + c`.
    let x = unsafe &*(ctx as *const FxCtx);
    let p = unsafe &*x.p;
    let bodies = unsafe &*x.bodies;
    let ch = unsafe &mut *(x.chunks + c);
    let nb = ch.hi - ch.lo;
    ch.sp_at.reserve(nb + 1);
    ch.fx.reserve(nb);
    ch.w.reserve(nb);
    ch.at.reserve(nb + 1);
    ch.esc.reserve(nb);
    let mut fs = FxScratch::new();
    for k in ch.lo..ch.hi {
        ch.sp_at.push(ch.sp.len() as u32);
        let mut w: u64 = 0;
        ch.fx.push(own_effects(p, &bodies[k], &mut w, &mut fs, false));
        ch.w.push(w);
        ch.at.push(ch.pass.len() as u32);
        let np = (bodies[k].blocks[0].param_len as u64).min(64);
        ch.esc.push(
            own_escapes(p, &bodies[k], &mut ch.pass, &mut ch.poff, &mut ch.sp, &mut fs) | if np < 64 {
                ~0u64 << np
            } else {
                0u64
            },
        );
    }
    ch.sp_at.push(ch.sp.len() as u32);
    ch.at.push(ch.pass.len() as u32);
}

pub(package) const SHAPE_CHUNK: usize = 256;

/// Parallel dispatch context for `shape_chunk` evaluating inlineability (`il::shape_ok`) across held bodies.
pub(package) struct ShapeCtx {
    pub(package) p: *const Package,
    pub(package) bodies: *const Vector<Body>,
    pub(package) owner: *const u32,
    pub(package) held: usize,
    pub(package) shape: *mut bool,
}

/// Evaluate `il::shape_ok` for chunk `c` of `ShapeCtx` during parallel `Run::new` setup.
///
/// Safety: `ctx` must point to a live `ShapeCtx` outliving `par::chunks` with disjoint index ranges per chunk `c`.
pub(package) const fn shape_chunk(ctx: *mut void, c: usize) {
    // Safety: caller guarantees `ctx` outlives `par::chunks` and chunk `c` owns disjoint indices in `x.shape`.
    let x = unsafe &*(ctx as *const ShapeCtx);
    let p = unsafe &*x.p;
    let bodies = unsafe &*x.bodies;
    for k in c * SHAPE_CHUNK..(c * SHAPE_CHUNK + SHAPE_CHUNK).min(x.held) {
        let s = unsafe x.owner[k];
        if s != NONE {
            unsafe x.shape[k] = il::shape_ok(p, s, &bodies[k]);
        }
    }
}

// Reusable per-worker scratch vectors for `own_effects` and `own_escapes` intra-body scans.
pub(module) struct FxScratch {
    pub(module) state: Vector<u8>,
    pub(module) path: Vector<u64>,
    pub(module) es: Vector<u32>,
    pub(module) der: Vector<u64>,
    pub(module) doff: Vector<i64>,
    pub(module) uses: Vector<Value>,
    pub(module) edges: Vector<u32>,
}

extend FxScratch {
    pub(module) const fn new() FxScratch {
        return FxScratch {};
    }
}

const fn counted_backedge(b: &Body, s: u32, s_edge: u32, k: u32, edge: u32) bool {
    if s_edge != 0 {
        return false;
    }
    let sb = b.blocks[s as usize];
    let th = b.insts[(sb.start + sb.len - 1) as usize];
    if th.op != O_BR || (th.a & (VPARAM | VFLAG)) != 0 || th.a == VNONE {
        return false;
    }
    let ex = b.edge_target(th.c);
    if ex == s || ex == k {
        return false;
    }
    if b.edge_target(th.b) != k {
        let eb = b.blocks[ex as usize];
        let et = b.insts[(eb.start + eb.len - 1) as usize];
        if et.op != O_RET && et.op != O_UNREACHABLE {
            return false;
        }
    }
    let cmp = b.insts[th.a as usize];
    if cmp.op != O_ICMP {
        return false;
    }
    let up = cmp.aux == C_ULT || cmp.aux == C_SLT;
    let dn = cmp.aux == C_UGT || cmp.aux == C_SGT;
    if !up && !dn {
        return false;
    }
    let q = cmp.a;
    if (q & VPARAM) == 0 || (q & VFLAG) != 0 {
        return false;
    }
    let qp = q & ~VPARAM;
    if qp < sb.param_start || qp >= sb.param_start + sb.param_len as u32 {
        return false;
    }
    let lim = cmp.b;
    let inv = lim != VNONE && (lim & VFLAG) == 0 && (entry_param(b, lim) != NONE || (lim & VPARAM) == 0 && b.insts[lim as usize].op == O_ICONST);
    if !inv {
        return false;
    }
    let idx = qp - sb.param_start;
    if idx >= b.edge_nargs(edge) {
        return false;
    }
    let nxt = b.edge_arg(edge, idx);
    if nxt == VNONE || (nxt & (VPARAM | VFLAG)) != 0 {
        return false;
    }
    let st = b.insts[nxt as usize];
    if up {
        return (st.op == O_ADD || st.op == O_ADDO) && (st.a == q && int_bits(b, st.b).is_some_and(|v| v == 1) || st.b == q && int_bits(
            b,
            st.a,
        ).is_some_and(|v| v == 1));
    }
    return (st.op == O_SUB || st.op == O_SUBO) && st.a == q && int_bits(b, st.b).is_some_and(|v| v == 1);
}

fn has_stall_cycle(b: &Body, fs: &mut FxScratch) bool {
    let nb = b.blocks.len();
    fill(&mut fs.state, nb, 0);
    fs.path.truncate(0);
    fs.state[0] = 1;
    fs.path.push(0);
    while fs.path.len() != 0 {
        let top = fs.path[fs.path.len() - 1];
        let k = (top & 0xFFFFFFFF) as u32;
        let e = (top >> 32) as u32;
        let bk = b.blocks[k as usize];
        b.succ_edges(b.insts[(bk.start + bk.len - 1) as usize], &mut fs.es);
        if e as usize >= fs.es.len() {
            fs.state[k as usize] = 2;
            let _ = fs.path.pop();
            continue;
        }
        let at = fs.path.len() - 1;
        fs.path[at] = e as u64 + 1 << 32 | k as u64;
        let ed = fs.es[e as usize];
        let s = b.edge_target(ed);
        if fs.state[s as usize] == 1 {
            let mut s_edge = NONE;
            for p in 0..fs.path.len() {
                if (fs.path[p] & 0xFFFFFFFF) as u32 == s {
                    s_edge = (fs.path[p] >> 32) as u32 - 1;
                    break;
                }
            }
            if !counted_backedge(b, s, s_edge, k, ed) {
                return true;
            }
            continue;
        }
        if fs.state[s as usize] == 0 {
            fs.state[s as usize] = 1;
            fs.path.push(s);
        }
    }
    return false;
}

fn own_escapes(
    p: &Package,
    b: &Body,
    pass: &mut Vector<u64>,
    poff: &mut Vector<i64>,
    span: &mut Vector<u64>,
    fs: &mut FxScratch,
) u64 {
    let ni = b.insts.len();
    fill(&mut fs.der, ni, 0u64);
    fill(&mut fs.doff, ni, OFF_ANY);
    for _ in 0..ni + 1 {
        let mut changed = false;
        for i in 0..ni {
            let t = b.insts[i];
            if t.op == O_PTRADD {
                let m = der_mask(b, &fs.der, t.a);
                if m != 0 {
                    let nm = fs.der[i] | m;
                    let mut no = OFF_ANY;
                    if (nm & nm - 1) == 0 {
                        let o = off_of(&fs.doff, t.a);
                        let n = if t.b == VNONE {
                            Option::<u64>::Some(0)
                        } else {
                            int_bits(b, t.b)
                        };
                        if o != OFF_ANY && n.is_some() {
                            let x = if t.b != VNONE && b.type_of(t.b) == T_I32 {
                                ((n.unwrap() as u32) as i32) as i64
                            } else {
                                n.unwrap() as i64
                            };
                            let d = o.wrapping_add(x.wrapping_mul(scale_of(t))).wrapping_add(t.c as i32);
                            if d >= -SPAN_MAX && d <= SPAN_MAX {
                                no = d;
                            }
                        }
                    }
                    if nm != fs.der[i] || fs.doff[i] != OFF_ANY && no == OFF_ANY {
                        fs.der[i] = nm;
                        fs.doff[i] = no;
                        changed = true;
                    }
                }
            } else if t.op == O_BITCAST && t.ty == T_PTR {
                let m = der_mask(b, &fs.der, t.a);
                if m != 0 {
                    let nm = fs.der[i] | m;
                    let no = ast::pick((nm & nm - 1) == 0, off_of(&fs.doff, t.a), OFF_ANY);
                    if nm != fs.der[i] || fs.doff[i] != OFF_ANY && no == OFF_ANY {
                        fs.der[i] = nm;
                        fs.doff[i] = no;
                        changed = true;
                    }
                }
            } else if t.op == O_SELECT && t.ty == T_PTR {
                let mb = der_mask(b, &fs.der, t.b);
                let mc = der_mask(b, &fs.der, t.c);
                let nm = fs.der[i] | mb | mc;
                if nm != 0 {
                    let mut no = OFF_ANY;
                    if mb != 0 && mb == mc && (nm & nm - 1) == 0 && off_of(&fs.doff, t.b) == off_of(&fs.doff, t.c) {
                        no = off_of(&fs.doff, t.b);
                    }
                    if nm != fs.der[i] || fs.doff[i] != OFF_ANY && no == OFF_ANY {
                        fs.der[i] = nm;
                        fs.doff[i] = no;
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    let e = b.blocks[0];
    let np = (e.param_len as usize).min(64);
    let s0 = span.len();
    for _ in 0..np {
        span.push(SPAN_NONE);
    }
    let mut out: u64 = 0;
    for k in 0..b.blocks.len() {
        let bk = b.blocks[k];
        let end = b.insts[(bk.start + bk.len - 1) as usize].op;
        if end == O_PANIC || end == O_UNREACHABLE {
            continue;
        }
        for i in bk.start..bk.start + bk.len {
            let t = b.insts[i as usize];
            let c = call_target(p, b, t);
            if c != NONE {
                for q in 0..t.aux as u32 {
                    let arg = b.pool[(t.c + q) as usize];
                    let m = der_mask(b, &fs.der, arg);
                    if m == 0 {
                        continue;
                    }
                    if q < 64 {
                        let o = ast::pick((m & m - 1) == 0, off_of(&fs.doff, arg), OFF_ANY);
                        let mut r = m;
                        while r != 0 {
                            let x = r.trailing_zeros() as u32;
                            r &= r - 1;
                            pass.push(c as u64 << 32 | q as u64 << 8 | x as u64);
                            poff.push(o);
                        }
                    } else {
                        out |= m;
                    }
                }
                continue;
            }
            if t.op == O_CALL {
                let sy = p.syms[b.syms[t.a as usize] as usize];
                for q in 0..t.aux as u32 {
                    let m = der_mask(b, &fs.der, b.pool[(t.c + q) as usize]);
                    if m == 0 {
                        continue;
                    }
                    if q >= 64 || (sy.esc >> q as u64 & 1) != 0 {
                        out |= m;
                    } else {
                        let mut r = m;
                        while r != 0 {
                            let x = r.trailing_zeros() as u32;
                            r &= r - 1;
                            span[s0 + x as usize] = SPAN_ANY;
                        }
                    }
                }
                continue;
            }
            lv::uses(b, t, &mut fs.uses);
            if is_terminator(t.op) {
                b.succ_edges(t, &mut fs.edges);
                for d in 0..fs.edges.len() {
                    for a in 0..b.edge_nargs(fs.edges[d]) {
                        fs.uses.push(b.edge_arg(fs.edges[d], a));
                    }
                }
            }
            for u in 0..fs.uses.len() {
                let v = fs.uses[u];
                let m = der_mask(b, &fs.der, v);
                if m == 0 {
                    continue;
                }
                let sel_ok = t.op == O_SELECT && t.ty == T_PTR && t.a != v && (t.b == v || t.c == v);
                let bc_ok = t.op == O_BITCAST && t.ty == T_PTR && t.a == v;
                let kept = t.op == O_LOAD && t.a == v && u == 0 || t.op == O_STORE && t.a == v && t.b != v || t.op == O_MEMCPY && (t.a == v || t.b == v) && t.c != v || t.op == O_MEMSET && t.a == v && t.b != v && t.c != v || t.op == O_PTRADD && t.a == v && t.b != v || sel_ok || bc_ok;
                if !kept {
                    if t.op == O_ICMP {
                        let mut r = m;
                        while r != 0 {
                            let x = r.trailing_zeros() as u32;
                            r &= r - 1;
                            if b.sig != NONE && x < b.pool[b.sig as usize] && (b.pool[(b.sig + 3 + x) as usize] & AGG) != 0 {
                                out |= 1u64 << x as u64;
                            }
                        }
                    } else {
                        out |= m;
                    }
                    continue;
                }
                if t.op == O_PTRADD || t.op == O_SELECT || t.op == O_BITCAST {
                    continue;
                }
                let o = ast::pick((m & m - 1) == 0, off_of(&fs.doff, v), OFF_ANY);
                let (lo, n) = if t.op == O_LOAD {
                    ((t.c as i32) as i64, type_bytes(t.ty, p.ptr_bytes) as i64)
                } else if t.op == O_STORE {
                    ((t.c as i32) as i64, type_bytes(b.type_of(t.b), p.ptr_bytes) as i64)
                } else {
                    let c = int_bits(b, t.c);
                    (
                        0i64,
                        if c.is_some() && c.unwrap() <= SPAN_MAX as u64 {
                            c.unwrap() as i64
                        } else {
                            OFF_ANY
                        }
                    )
                };
                let sp = if o == OFF_ANY || n == OFF_ANY {
                    SPAN_ANY
                } else {
                    span_of(o + lo, o + lo + n)
                };
                let mut r = m;
                while r != 0 {
                    let x = r.trailing_zeros() as u32;
                    r &= r - 1;
                    span[s0 + x as usize] = span_join(span[s0 + x as usize], sp);
                }
            }
        }
    }
    return out;
}

pub(module) const fn off_of(doff: &Vector<i64>, v: Value) i64 {
    return if (v & (VPARAM | VFLAG)) != 0 {
        0i64
    } else {
        doff[v as usize]
    };
}

const fn span_of(lo: i64, hi: i64) u64 {
    if lo >= hi {
        return SPAN_NONE;
    }
    if lo < -SPAN_MAX || hi > SPAN_MAX {
        return SPAN_ANY;
    }
    return ((lo as i32) as u32) as u64 << 32 | ((hi as i32) as u32) as u64;
}

pub(module) const fn span_lo(s: u64) i64 {
    return ((s >> 32) as u32) as i32;
}

pub(module) const fn span_hi(s: u64) i64 {
    return (s as u32) as i32;
}

const fn span_join(a: u64, c: u64) u64 {
    if a == SPAN_ANY || c == SPAN_ANY {
        return SPAN_ANY;
    }
    if a == SPAN_NONE || c == SPAN_NONE {
        return a | c;
    }
    return span_of(span_lo(a).min(span_lo(c)), span_hi(a).max(span_hi(c)));
}

const fn span_shift(s: u64, off: i64) u64 {
    if s == SPAN_NONE || s == SPAN_ANY {
        return s;
    }
    return if off == OFF_ANY {
        SPAN_ANY
    } else {
        span_of(span_lo(s) + off, span_hi(s) + off)
    };
}

const fn der_mask(b: &Body, der: &Vector<u64>, v: Value) u64 {
    if v == VNONE || (v & VFLAG) != 0 {
        return 0;
    }
    if (v & VPARAM) != 0 {
        let e = b.blocks[0];
        let x = v & ~VPARAM;
        return if x >= e.param_start && x - e.param_start < (e.param_len as u32).min(64) {
            1u64 << (x - e.param_start) as u64
        } else {
            0
        };
    }
    return der[v as usize];
}

pub(module) const fn in_frame(b: &Body, v: Value) bool {
    let mut w: u64 = 0;
    return root(b, v, &mut w) == ROOT_FRAME;
}

const fn write_effect(b: &Body, v: Value, w: &mut u64) u8 {
    let r = root(b, v, w);
    return if r == ROOT_FRAME {
        0u8
    } else if r == ROOT_ARGS {
        FX_ARG
    } else {
        FX_WRITE
    };
}

const ROOT_FRAME: u8 = 0;
const ROOT_ARGS: u8 = 1;
const ROOT_ANY: u8 = 2;
const ROOT_WORK: usize = FRAME_DEPTH as usize + 1;

pub(module) const fn root(b: &Body, v: Value, w: &mut u64) u8 {
    let mut work = StaticVector::<Value, ROOT_WORK>::new();
    work.push(v);
    let mut steps: u32 = 0;
    let mut r = ROOT_FRAME;
    let mut m: u64 = 0;
    while work.len() != 0 {
        let x = work.pop().unwrap();
        steps += 1;
        if steps > FRAME_DEPTH {
            *w = ~0u64;
            return ROOT_ANY;
        }
        if (x & VFLAG) != 0 || x == VNONE {
            return ROOT_ANY;
        }
        if (x & VPARAM) != 0 {
            let q = entry_param(b, x);
            if q == NONE || q >= 64 {
                return ROOT_ANY;
            }
            m |= 1u64 << q as u64;
            r = ROOT_ARGS;
            continue;
        }
        let t = b.insts[x as usize];
        if t.op == O_PTRADD {
            work.push(t.a);
        } else if t.op == O_SELECT {
            work.push(t.b);
            work.push(t.c);
        } else if t.op != O_SLOTADDR {
            return ROOT_ANY;
        }
    }
    *w |= m;
    return r;
}

/// Assign bottom-up optimization levels via Tarjan SCC decomposition over direct calls.
///
/// Note: canonical order by `(symbol name, unit)` ensures level assignments are independent of worker scheduling.
pub(package) fn levels(
    p: &Package,
    pre_insts: &Vector<u32>,
    n: usize,
    call_at: &Vector<u32>,
    calls: &Vector<u32>,
    shape: &Vector<bool>,
    level: &mut Vector<u32>,
) {
    level.truncate(0);
    level.resize_default(n);
    if n == 0 {
        return;
    }
    let mut fns = Vector::<u32>::new();
    for k in 0..p.syms.len() {
        if p.syms[k].kind == SK_FUNC && p.syms[k].def != NONE {
            fns.push(k as u32);
        }
    }
    fns.sort_stable_in_place_by(
        |x: &u32, y: &u32| {
            let ny = p.spell(p.syms[(*y) as usize].name);
            let c = p.spell(p.syms[(*x) as usize].name).cmp(&ny);
            return if c != 0 {
                c
            } else {
                (p.syms[(*x) as usize].unit > p.syms[(*y) as usize].unit) as i32 - (p.syms[(*x) as usize].unit < p.syms[(*y) as usize].unit) as i32
            };
        },
    );
    let mut rank = Vector::<u32>::new();
    fill(&mut rank, n, NONE);
    let mut roots = Vector::<u32>::with_capacity(n);
    for k in 0..fns.len() {
        let d = p.syms[fns[k] as usize].def as usize;
        if d < n && rank[d] == NONE {
            rank[d] = roots.len() as u32;
            roots.push(d as u32);
        }
    }
    for r in 0..n {
        if rank[r] == NONE {
            rank[r] = roots.len() as u32;
            roots.push(r as u32);
        }
    }
    // Phase 1: Iterative Tarjan SCC decomposition in canonical `(name, unit)` root order.
    let mut idx = Vector::<u32>::new();
    fill(&mut idx, n, NONE);
    let mut low = Vector::<u32>::new();
    low.resize_default(n);
    let mut on_stk = Vector::<bool>::new();
    on_stk.resize_default(n);
    let mut tar_stk = Vector::<u32>::with_capacity(n);
    let mut dfs_v = Vector::<u32>::with_capacity(n);
    let mut dfs_e = Vector::<u32>::with_capacity(n);
    let mut sccs = Vector::<u32>::with_capacity(n);
    let mut scc_at = Vector::<u32>::with_capacity(n + 1);
    let mut next_idx: u32 = 0;
    let bound = 2 * n + calls.len() + 1;
    for r_i in 0..roots.len() {
        let r = roots[r_i];
        if idx[r as usize] != NONE {
            continue;
        }
        idx[r as usize] = next_idx;
        low[r as usize] = next_idx;
        next_idx += 1;
        tar_stk.push(r);
        on_stk[r as usize] = true;
        dfs_v.push(r);
        dfs_e.push(call_at[r as usize]);
        for _ in 0..bound {
            if dfs_v.len() == 0 {
                break;
            }
            let top = dfs_v.len() - 1;
            let v = dfs_v[top];
            let ei = dfs_e[top];
            if ei < call_at[v as usize + 1] {
                dfs_e[top] = ei + 1;
                let w = calls[ei as usize];
                if w == v {
                    continue;
                }
                if idx[w as usize] == NONE {
                    idx[w as usize] = next_idx;
                    low[w as usize] = next_idx;
                    next_idx += 1;
                    tar_stk.push(w);
                    on_stk[w as usize] = true;
                    dfs_v.push(w);
                    dfs_e.push(call_at[w as usize]);
                } else if on_stk[w as usize] && idx[w as usize] < low[v as usize] {
                    low[v as usize] = idx[w as usize];
                }
            } else {
                let _ = dfs_v.pop();
                let _ = dfs_e.pop();
                if dfs_v.len() != 0 {
                    let pv = dfs_v[dfs_v.len() - 1];
                    if low[v as usize] < low[pv as usize] {
                        low[pv as usize] = low[v as usize];
                    }
                }
                if low[v as usize] == idx[v as usize] {
                    scc_at.push(sccs.len() as u32);
                    for _ in 0..n {
                        let w = tar_stk.pop().unwrap();
                        on_stk[w as usize] = false;
                        sccs.push(w);
                        if w == v {
                            break;
                        }
                    }
                }
            }
        }
    }
    // Phase 2: Order multi-node SCCs deterministically and assign bottom-up call-depth levels.
    scc_at.push(sccs.len() as u32);
    let mut done = Vector::<bool>::new();
    done.resize_default(n);
    let mut comp = Vector::<u32>::new();
    for s in 0..scc_at.len() - 1 {
        let s0 = scc_at[s] as usize;
        let s1 = scc_at[s + 1] as usize;
        if s1 - s0 > 1 {
            comp.truncate(0);
            comp.extend_from_slice(sccs[s0..s1]);
            comp.sort_stable_in_place_by(
                |x: &u32, y: &u32| {
                    let a = (*x) as usize;
                    let b = (*y) as usize;
                    let na = (!shape[a]) as u32;
                    let nb = (!shape[b]) as u32;
                    if na != nb {
                        return (na > nb) as i32 - (na < nb) as i32;
                    }
                    let sa = pre_insts[a];
                    let sb = pre_insts[b];
                    if sa != sb {
                        return (sa > sb) as i32 - (sa < sb) as i32;
                    }
                    return (rank[a] > rank[b]) as i32 - (rank[a] < rank[b]) as i32;
                },
            );
            for q in 0..comp.len() {
                sccs[s0 + q] = comp[q];
            }
        }
        for q in s0..s1 {
            let k = sccs[q] as usize;
            let mut lv: u32 = 0;
            for e in call_at[k]..call_at[k + 1] {
                let c = calls[e as usize];
                if done[c as usize] && c as usize != k && level[c as usize] + 1 > lv {
                    lv = level[c as usize] + 1;
                }
            }
            level[k] = lv;
            done[k] = true;
        }
    }
}

fn ret_val_range(p: &Package, b: &Body, has_csum: &Vector<bool>, csums: &Vector<BodySum>, v: Value, w: u32, depth: u32) Option<
    (i64, i64)
> {
    if v == VNONE || (v & VFLAG) != 0 || w == 0 || w > 64 {
        return None;
    }
    let m = mask_of(w);
    let tmax = (m >> 1) as i64;
    let tmin = -tmax - 1;
    if let Some(k) = int_bits(b, v) {
        let c = sign_extend(k, w);
        return Some((c, c));
    }
    if let Some((sg, plo, phi)) = param_range(b, v) {
        if sg {
            return Some((sign_extend(plo, w), sign_extend(phi, w)));
        }
        if phi <= tmax as u64 {
            return Some((plo as i64, phi as i64));
        }
    }
    if (v & VPARAM) != 0 {
        return if zero_one(b, v, 0) {
            Some((0, 1))
        } else {
            None
        };
    }
    let t = b.insts[v as usize];
    if t.op == O_ICMP {
        return Some((0, 1));
    }
    if t.op == O_LOAD {
        let mut r = load_bound(t, m);
        if r.is_none() {
            r = view_len_max(b, t, p.ptr_bytes);
        }
        if r.is_some() && r.unwrap() <= tmax as u64 {
            return Some((0, r.unwrap() as i64));
        }
        return None;
    }
    if t.op == O_CALL {
        if t.a as usize < has_csum.len() && has_csum[t.a as usize] {
            let s = csums[t.a as usize];
            if (s.ret_flags & RET_RANGE) != 0 {
                let clo = clamp_i64(s.ret_lo, tmin, tmax);
                let chi = clamp_i64(s.ret_hi, tmin, tmax);
                if clo <= chi {
                    return Some((clo, chi));
                }
            }
            if (s.ret_flags & RET_BOOL) != 0 {
                return Some((0, 1));
            }
        }
        if (b.pool[t.b as usize + 2] & (AGG | SIG_BOOL)) == SIG_BOOL {
            return Some((0, 1));
        }
        return None;
    }
    if t.op == O_CALLIND && (b.pool[t.b as usize + 2] & (AGG | SIG_BOOL)) == SIG_BOOL {
        return Some((0, 1));
    }
    if t.op == O_CLZ || t.op == O_CTZ || t.op == O_POPCNT {
        let bw = type_bits(b.type_of(t.a), p.ptr_bytes) as i64;
        if bw <= tmax {
            return Some((0, bw));
        }
        return None;
    }
    if t.op == O_ZEXT {
        let sw = type_bits(b.type_of(t.a), p.ptr_bytes);
        if sw != 0 && sw < w {
            if depth != 0 {
                if let Some((alo, ahi)) = ret_val_range(p, b, has_csum, csums, t.a, sw, depth - 1) {
                    if alo >= 0 {
                        return Some((alo, ahi));
                    }
                }
            }
            return Some((0, mask_of(sw) as i64));
        }
        return None;
    }
    if t.op == O_SEXT {
        let sw = type_bits(b.type_of(t.a), p.ptr_bytes);
        if sw != 0 && sw < w {
            if depth != 0 {
                if let Some((alo, ahi)) = ret_val_range(p, b, has_csum, csums, t.a, sw, depth - 1) {
                    return Some((alo, ahi));
                }
            }
            let sh = (mask_of(sw) >> 1) as i64;
            return Some((-sh - 1, sh));
        }
        return None;
    }
    if t.op == O_AND {
        if let Some(kb) = int_bits(b, t.b) {
            let u = kb & m;
            if u <= tmax as u64 {
                return Some((0, u as i64));
            }
        }
        if let Some(ka) = int_bits(b, t.a) {
            let u = ka & m;
            if u <= tmax as u64 {
                return Some((0, u as i64));
            }
        }
        return None;
    }
    if depth == 0 {
        return None;
    }
    if t.op == O_SELECT {
        if let Some((blo, bhi)) = ret_val_range(p, b, has_csum, csums, t.b, w, depth - 1) {
            if let Some((clo, chi)) = ret_val_range(p, b, has_csum, csums, t.c, w, depth - 1) {
                return Some((blo.min(clo), bhi.max(chi)));
            }
        }
        return None;
    }
    if (t.op == O_ADD || t.op == O_SUB) && int_bits(b, t.b).is_some() {
        let c = sign_extend(int_bits(b, t.b).unwrap(), w) as i128;
        if let Some((alo, ahi)) = ret_val_range(p, b, has_csum, csums, t.a, w, depth - 1) {
            let (nlo, nhi) = if t.op == O_ADD {
                (alo as i128 + c, ahi as i128 + c)
            } else {
                (alo as i128 - c, ahi as i128 - c)
            };
            if nlo >= tmin && nhi <= tmax {
                return Some((nlo as i64, nhi as i64));
            }
        }
    }
    return None;
}

extend Opt {
    /// Compute post-optimization `BodySum` for `b` (`sym`), reusing pooled scratch and `K_CFG` when live.
    pub(package) fn compute_summary(self: &mut Self, p: &Package, b: &Body, sym: u32) BodySum {
        if sym != NONE {
            let nm = p.spell(p.syms[sym as usize].name);
            if nm == "__sc_preempt_check" {
                return BodySum {
                    fx: FX_PREEMPT,
                    ret_flags: 0,
                    ret_rel: 0,
                    wargs: 0,
                    esc: 0,
                    ret_lo: 0,
                    ret_hi: 0,
                    rel0: 0,
                    rel1: 0,
                };
            }
            if nm == "__sc_cancel_tick" {
                return BodySum {
                    fx: FX_READ | FX_PREEMPT,
                    ret_flags: 0,
                    ret_rel: 0,
                    wargs: 0,
                    esc: 0,
                    ret_lo: 0,
                    ret_hi: 0,
                    rel0: 0,
                    rel1: 0,
                };
            }
        }
        let acyclic = self.known_acyclic();
        let mut w: u64 = 0;
        let mut f = own_effects(p, b, &mut w, &mut self.fx_sc, acyclic);
        self.sum_pass.truncate(0);
        self.sum_poff.truncate(0);
        self.sum_sp.truncate(0);
        let np = (b.blocks[0].param_len as u64).min(64);
        let mut esc = own_escapes(p, b, &mut self.sum_pass, &mut self.sum_poff, &mut self.sum_sp, &mut self.fx_sc) | if np < 64 {
            ~0u64 << np
        } else {
            0u64
        };
        // Phase 1: Aggregate own effects/escapes with callee summaries from `csums` or `p.syms`.
        let has_csum = &self.has_csum;
        let csums = &self.csums;
        for k in 0..b.blocks.len() {
            let bk = b.blocks[k];
            if bk.len == 0 {
                continue;
            }
            let end = b.insts[(bk.start + bk.len - 1) as usize].op;
            if end == O_PANIC || end == O_UNREACHABLE {
                continue;
            }
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op != O_CALL || call_target(p, b, t) == NONE {
                    continue;
                }
                if b.syms[t.a as usize] == sym && (b.pflags & PF_TOTAL) == 0 {
                    f |= FX_STALL;
                }
                let (cfx, cwargs) = if t.a as usize < has_csum.len() && has_csum[t.a as usize] {
                    let cs = csums[t.a as usize];
                    (cs.fx, cs.wargs)
                } else {
                    let sy = p.syms[b.syms[t.a as usize] as usize];
                    (sy.fx, sy.wargs)
                };
                f |= cfx & ~(FX_ARG | FX_SLOW);
                for q in 0..(t.aux as u32).min(64) {
                    if (cwargs >> q as u64 & 1) == 0 {
                        continue;
                    }
                    let mut m: u64 = 0;
                    let r = root(b, b.pool[(t.c + q) as usize], &mut m);
                    if r == ROOT_ARGS {
                        w |= m;
                        f |= FX_ARG;
                    } else if r == ROOT_ANY {
                        f |= FX_WRITE;
                    }
                }
            }
        }
        for x in 0..self.sum_pass.len() {
            let e = self.sum_pass[x];
            let cbody = (e >> 32) as u32;
            let cp = e >> 8 & 0xFF;
            let myp = e & 0xFF;
            let mut cesc = ~0u64;
            for ls in 0..b.syms.len() {
                let sy = p.syms[b.syms[ls] as usize];
                if sy.kind == SK_FUNC && sy.def == cbody {
                    cesc = if ls < has_csum.len() && has_csum[ls] {
                        csums[ls].esc
                    } else {
                        sy.esc
                    };
                    break;
                }
            }
            if (cesc >> cp & 1) != 0 {
                esc |= 1u64 << myp;
            }
        }
        let empty_fx: []u8 = [];
        let mut slow_edges = Vector::<u32>::new();
        if is_slow_body(p, b, empty_fx, has_csum.as_slice(), csums.as_slice(), &mut slow_edges) {
            f |= FX_SLOW;
        }
        // Phase 2: Derive return non-null, boolean, signed interval, and param/field relation summaries.
        let mut ret_flags: u16 = 0;
        let mut ret_lo: i64 = 0;
        let mut ret_hi: i64 = 0;
        let mut rel0: u64 = 0;
        let mut rel1: u64 = 0;
        if b.sig != NONE {
            let rc = b.pool[b.sig as usize + 2];
            if (rc & AGG) == 0 && (rc & 0xFF) != T_NONE as u32 {
                let rty = (rc & 0xFF) as u8;
                let mut nret: u32 = 0;
                if rty == T_PTR {
                    let mut all_nn = true;
                    for k in 0..b.blocks.len() {
                        let bk = b.blocks[k];
                        if bk.len == 0 {
                            continue;
                        }
                        let t = b.insts[(bk.start + bk.len - 1) as usize];
                        if t.op == O_RET {
                            nret += 1;
                            all_nn = all_nn && nonnull(b, t.a, p.ptr_bytes);
                        }
                    }
                    if (rc & SIG_NONNULL) != 0 || nret != 0 && all_nn {
                        ret_flags |= RET_NONNULL;
                    }
                } else if is_int(rty) {
                    let bw = type_bits(rty, p.ptr_bytes);
                    if bw != 0 && bw <= 64 {
                        let tmax = (mask_of(bw) >> 1) as i64;
                        let tmin = -tmax - 1;
                        let mut all_bool = rty == T_I8;
                        let mut all_rng = true;
                        let mut rlo = tmax;
                        let mut rhi = tmin;
                        for k in 0..b.blocks.len() {
                            let bk = b.blocks[k];
                            if bk.len == 0 {
                                continue;
                            }
                            let t = b.insts[(bk.start + bk.len - 1) as usize];
                            if t.op != O_RET {
                                continue;
                            }
                            nret += 1;
                            if all_bool {
                                let is_b = zero_one(b, t.a, ZO_DEPTH) || (t.a & (VPARAM | VFLAG)) == 0 && b.insts[t.a as usize].op == O_CALL && b.insts[t.a as usize].a as usize < has_csum.len() && has_csum[b.insts[t.a as usize].a as usize] && (csums[b.insts[t.a as usize].a as usize].ret_flags & RET_BOOL) != 0 || int_bits(
                                    b,
                                    t.a,
                                ).is_some() && (int_bits(b, t.a).unwrap() & mask_of(bw)) <= 1;
                                all_bool = is_b;
                            }
                            if all_rng {
                                if let Some((vlo, vhi)) = ret_val_range(p, b, has_csum, csums, t.a, bw, 4) {
                                    rlo = rlo.min(vlo);
                                    rhi = rhi.max(vhi);
                                } else {
                                    all_rng = false;
                                }
                            }
                        }
                        if nret != 0 && all_bool {
                            ret_flags |= RET_BOOL;
                        }
                        if nret != 0 {
                            for x in 0..b.ranges.len() / 3 {
                                if b.ranges[3 * x] >> 1 == RET_RANGE_PARAM {
                                    let sg = (b.ranges[3 * x] & 1) != 0;
                                    let elo = b.ranges[3 * x + 1];
                                    let ehi = b.ranges[3 * x + 2];
                                    if sg {
                                        let clo = sign_extend(elo, bw);
                                        let chi = sign_extend(ehi, bw);
                                        if clo <= chi {
                                            if all_rng {
                                                rlo = rlo.max(clo);
                                                rhi = rhi.min(chi);
                                            } else {
                                                all_rng = true;
                                                rlo = clo;
                                                rhi = chi;
                                            }
                                        }
                                    } else if ehi <= tmax as u64 && elo <= ehi {
                                        let clo = elo as i64;
                                        let chi = ehi as i64;
                                        if all_rng {
                                            rlo = rlo.max(clo);
                                            rhi = rhi.min(chi);
                                        } else {
                                            all_rng = true;
                                            rlo = clo;
                                            rhi = chi;
                                        }
                                    }
                                    break;
                                }
                            }
                        }
                        if nret != 0 && all_rng && rlo <= rhi && (rlo > tmin || rhi < tmax) {
                            ret_flags |= RET_RANGE;
                            ret_lo = rlo;
                            ret_hi = rhi;
                        }
                        if nret != 0 && rty != T_I128 {
                            let mut nrel: u32 = 0;
                            for x in 0..b.rels.len() {
                                if nrel >= 2 {
                                    break;
                                }
                                let rec = b.rels[x];
                                let k1 = (rec >> 36 & 0xFFFFFF) as u32;
                                let k2 = (rec >> 12 & 0xFFFFFF) as u32;
                                let r1 = k1 as u64 == REL_RET_PARAM;
                                let r2 = k2 as u64 == REL_RET_PARAM;
                                if r1 != r2 {
                                    let ak = ast::pick(r1, k2, k1);
                                    if ak < 32768 {
                                        let packed = ak as u64 << 48 | r2 as u64 << 9 | rec & 0x1FF;
                                        if nrel == 0 {
                                            ret_flags |= RET_REL;
                                            rel0 = packed;
                                        } else {
                                            ret_flags |= RET_REL2;
                                            rel1 = packed;
                                        }
                                        nrel += 1;
                                    }
                                }
                            }
                            for x in 0..b.field_rels.len() / 2 {
                                if nrel >= 2 {
                                    break;
                                }
                                let w0 = b.field_rels[2 * x];
                                let w1 = b.field_rels[2 * x + 1];
                                let f1 = (w0 & FREL_IS_FIELD) != 0;
                                let f2 = (w1 & FREL_IS_FIELD) != 0;
                                let k1 = (w0 >> FREL_K_SHIFT & FREL_K_MASK) as u32;
                                let k2 = (w1 >> FREL_K_SHIFT & FREL_K_MASK) as u32;
                                let r1 = !f1 && k1 == FREL_RET;
                                let r2 = !f2 && k2 == FREL_RET;
                                if r1 != r2 {
                                    let (ak, off) = if r1 {
                                        (k2, (w1 >> FREL_OFF_SHIFT & FREL_OFF_MASK) as u32)
                                    } else {
                                        (k1, (w0 >> FREL_OFF_SHIFT & FREL_OFF_MASK) as u32)
                                    };
                                    let mty = w0 >> 9 & 0x7F;
                                    if ak < 32768 {
                                        let packed = 1u64 << 63 | ak as u64 << 48 | off as u64 << 24 | mty << 16 | r2 as u64 << 9 | w0 & 0x1FF;
                                        if nrel == 0 {
                                            ret_flags |= RET_REL;
                                            rel0 = packed;
                                        } else {
                                            ret_flags |= RET_REL2;
                                            rel1 = packed;
                                        }
                                        nrel += 1;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        let sf = b.seed_ret_flags;
        if (sf & RET_NONNULL) != 0 {
            ret_flags |= RET_NONNULL;
        }
        if (sf & RET_BOOL) != 0 {
            ret_flags |= RET_BOOL;
        }
        ret_flags |= sf & (RET_FLOAT_NONNAN | RET_FLOAT_FINITE | RET_FLOAT_NONNEG | RET_FLOAT_NONEG0);
        if (sf & RET_RANGE) != 0 {
            if (ret_flags & RET_RANGE) != 0 {
                let nlo = ret_lo.max(b.seed_ret_lo);
                let nhi = ret_hi.min(b.seed_ret_hi);
                if nlo <= nhi {
                    ret_lo = nlo;
                    ret_hi = nhi;
                }
            } else {
                ret_flags |= RET_RANGE;
                ret_lo = b.seed_ret_lo;
                ret_hi = b.seed_ret_hi;
            }
        }
        if is_pure_free_p0(p, b, &self.csums, &self.has_csum) {
            ret_flags |= RET_FREE_P0;
        }
        return BodySum {
            fx: f,
            ret_flags: ret_flags,
            ret_rel: b.seed_ret_rel,
            wargs: w,
            esc: esc,
            ret_lo: ret_lo,
            ret_hi: ret_hi,
            rel0: rel0,
            rel1: rel1,
        };
    }
}

const fn is_pure_free_p0(p: &Package, b: &Body, csums: &Vector<BodySum>, has_csum: &Vector<bool>) bool {
    if b.blocks.len() != 1 || b.sig == NONE || b.pool[b.sig as usize + 2] != T_NONE {
        return false;
    }
    let bk = b.blocks[0];
    if bk.param_len == 0 || b.params[bk.param_start as usize] != T_PTR {
        return false;
    }
    let p0 = VPARAM | bk.param_start;
    let mut frees: u32 = 0;
    for i in bk.start..bk.start + bk.len {
        let t = b.insts[i as usize];
        let op = t.op;
        if op == O_RET {
            continue;
        }
        if op == O_CALL {
            if frees != 0 || t.ty != T_NONE || t.aux == 0 || b.pool[t.c as usize] != p0 {
                return false;
            }
            for q in 1..t.aux as u32 {
                if b.pool[(t.c + q) as usize] == p0 {
                    return false;
                }
            }
            let is_f = named_alloc(p, b, t) == ALLOC_FREE || t.a as usize < has_csum.len() && has_csum[t.a as usize] && (csums[t.a as usize].ret_flags & RET_FREE_P0) != 0;
            if !is_f {
                return false;
            }
            frees += 1;
            continue;
        }
        if op == O_CALLIND || op == O_LOAD || op == O_STORE || op == O_MEMCPY || op == O_MEMSET || op == O_PANIC || op == O_UNREACHABLE || op == O_ASM || op == O_SYS || op >= O_ALOAD && op <= O_FENCE || op >= O_VASTART && op <= O_VAEND || op == O_VOP {
            return false;
        }
        if t.a == p0 || t.b == p0 || t.c == p0 {
            return false;
        }
    }
    return frees == 1;
}

/// Stamp `SIG_NONNULL` / `SIG_BOOL` onto `b`'s return signature when proven by `ret_flags`.
pub(package) fn stamp_ret_flags(b: &mut Body, ret_flags: u16) {
    if b.sig == NONE {
        return;
    }
    let rc = b.pool[b.sig as usize + 2];
    let add = if (ret_flags & RET_NONNULL) != 0 && (rc & AGG) == 0 && (rc & 0xFF) == T_PTR as u32 && (rc & SIG_NONNULL) == 0 {
        SIG_NONNULL
    } else if (ret_flags & RET_BOOL) != 0 && rc == T_I8 as u32 {
        SIG_BOOL
    } else {
        0u32
    };
    if add == 0 {
        return;
    }
    let mut shared = false;
    for i in 0..b.insts.len() {
        let t = b.insts[i];
        if (t.op == O_CALL || t.op == O_CALLIND) && t.b == b.sig {
            shared = true;
            break;
        }
    }
    if !shared {
        b.pool[b.sig as usize + 2] = rc | add;
        return;
    }
    let np = b.pool[b.sig as usize];
    let fl = b.pool[b.sig as usize + 1];
    let mut ps = Vector::<u32>::with_capacity(np as usize);
    for q in 0..np {
        ps.push(b.pool[(b.sig + 3 + q) as usize]);
    }
    b.sig = b.signature(&ps, fl & ~SIG_VARIADIC, (fl & SIG_VARIADIC) != 0, rc | add);
}

/// Stamp `SIG_NONNULL` / `SIG_BOOL` onto direct calls in `b` whose callee `BodySum` proves them.
pub(package) fn stamp_call_flags(b: &mut Body, has_csum: &Vector<bool>, csums: &Vector<BodySum>) {
    let mut ps = Vector::<u32>::new();
    for i in 0..b.insts.len() {
        let t = b.insts[i];
        if t.op != O_CALL || t.a as usize >= has_csum.len() || !has_csum[t.a as usize] {
            continue;
        }
        let rf = csums[t.a as usize].ret_flags;
        let rc = b.pool[t.b as usize + 2];
        let add = if (rf & RET_NONNULL) != 0 && (rc & AGG) == 0 && (rc & 0xFF) == T_PTR as u32 && (rc & SIG_NONNULL) == 0 {
            SIG_NONNULL
        } else if (rf & RET_BOOL) != 0 && rc == T_I8 as u32 {
            SIG_BOOL
        } else {
            0u32
        };
        if add == 0 {
            continue;
        }
        let np = b.pool[t.b as usize];
        let fl = b.pool[t.b as usize + 1];
        ps.truncate(0);
        for q in 0..np {
            ps.push(b.pool[(t.b + 3 + q) as usize]);
        }
        let nsig = b.signature(&ps, fl & ~SIG_FLAGS, (fl & SIG_VARIADIC) != 0, rc | add);
        b.pool[nsig as usize + 1] |= fl & SIG_NOINLINE;
        b.insts[i].b = nsig;
    }
}

/// Replace `O_ASSUME` instructions (and dead pure feeders in `-O0`) with dead `iconst.i8 0` before codegen.
pub(package) fn strip_assumes(b: &mut Body) bool {
    let n = b.insts.len();
    let mut any = false;
    for i in 0..n {
        if b.insts[i].op == O_ASSUME {
            b.insts[i] = iconst(T_I8, 0);
            any = true;
        }
    }
    if !any {
        return false;
    }
    let mut uses = Vector::<u32>::new();
    fill(&mut uses, n, 0);
    let mut us = Vector::<Value>::new();
    for i in 0..n {
        lv::uses_edges(b, b.insts[i], &mut us);
        for q in 0..us.len() {
            let v = us[q];
            if v != VNONE && (v & VPARAM) == 0 {
                let ix = (v & ~VFLAG) as usize;
                if ix < n {
                    uses[ix] += 1;
                }
            }
        }
    }
    for x in 0..b.scopes.len() {
        let v = b.scopes[x].root;
        if v != VNONE && (v & VPARAM) == 0 {
            let ix = (v & ~VFLAG) as usize;
            if ix < n {
                uses[ix] += 1;
            }
        }
    }
    let mut idx = n;
    while idx > 0 {
        idx -= 1;
        if uses[idx] != 0 {
            continue;
        }
        let t = b.insts[idx];
        if t.op == O_ICONST && t.ty == T_I8 && t.a == 0 && t.b == 0 {
            continue;
        }
        let droppable = pure_op(t.op) && !(t.op >= O_SDIV && t.op <= O_UREM) || t.op == O_LOAD && (t.aux & MEM_VOLATILE) == 0;
        if !droppable {
            continue;
        }
        lv::uses_edges(b, t, &mut us);
        for q in 0..us.len() {
            let v = us[q];
            if v != VNONE && (v & VPARAM) == 0 {
                let ix = (v & ~VFLAG) as usize;
                if ix < n && uses[ix] != 0 {
                    uses[ix] -= 1;
                }
            }
        }
        b.insts[idx] = iconst(T_I8, 0);
    }
    return true;
}
