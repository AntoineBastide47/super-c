// Wasm32 scalar, memory, 128-bit integer, call, data, and inline-asm lowering.
import lir::ir as *;
import lir::verify as lver;
import codegen::live as lv;
import codegen::place as pl;
import target::wasm as w;
import target::wasmobj as wo;
import codegen::obj as ob;
import target::wasmabi as wa;
import target::assembler as asmr;
import target::wasmasm as wasm_asm;
import target::intrin as intrin;
import std::float as fl;
import ast::ast as ast;
import target::wasmgen::core as *;
import target::wasmgen::simd as *;

extend Gen {
    pub(module) fn get(self: &mut Self, v: Value) {
        if (v & VFLAG) != 0 && (v & VPARAM) == 0 && (v & ~VFLAG) == self.lazy.0 {
            let (i, x, xa, xb) = self.lazy;
            let t = self.b().insts[i as usize];
            self.ovf_flag(t.op == O_ADDO, t.aux == OV_SIGNED, t.ty == T_I64, x, xa, xb);
            self.lazy.0 = NONE;
            return;
        }
        if (v & (VPARAM | VFLAG)) == 0 && self.remat[v as usize] {
            self.remat_value(v);
            return;
        }
        if (v & (VPARAM | VFLAG)) == 0 && self.lv.pfold[v as usize] {
            let t = self.b().insts[v as usize];
            if t.op == O_ICMP {
                self.cmp_push(t, t.aux, !self.lv.sunk[v as usize]);
            } else if self.lv.sunk[v as usize] {
                if is_vec(t.ty) {
                    assert(self.vreg[v as usize], "wasmgen: a moved vector in memory");
                    if t.op == O_LOAD {
                        self.vload_push(t);
                    } else {
                        self.vpush(v, t);
                    }
                } else if t.op == O_LOAD {
                    self.load_push(t);
                } else if t.op == O_SELECT {
                    self.select_push(t);
                } else if t.op >= O_FADD && t.op <= O_FNEG || t.op == O_FSQRT {
                    self.float_push(t);
                } else if t.op == O_PTRADD {
                    self.ptradd_push(t);
                } else {
                    self.int_push(v, t);
                }
            } else if t.ty != T_I64 || t.op != O_ZEXT && t.op != O_SEXT || !self.ext_load_push(t) {
                self.get(t.a);
                if t.ty == T_I64 && (t.op == O_ZEXT || t.op == O_SEXT) {
                    self.c.op(ast::pick(t.op == O_ZEXT, w::I64_EXTEND_I32_U, w::I64_EXTEND_I32_S));
                } else if t.op == O_TRUNC && self.vt(t.a) == T_I64 {
                    self.c.op(w::I32_WRAP_I64);
                }
            }
            return;
        }
        let x = self.vx(v);
        let l = if x == NONE {
            NONE
        } else {
            self.local_of[x as usize]
        };
        if l == NONE {
            let _ = self.refuse("internal: a value without a local");
            self.c.i32_const(0);
            return;
        }
        self.c.local(w::LOCAL_GET, l);
    }

    fn remat_value(self: &mut Self, i: u32) {
        let t = self.b().insts[i as usize];
        let op = t.op;
        if op == O_ICONST {
            let bits = t.b as u64 << 32 | t.a as u64;
            if t.ty == T_I64 {
                self.c.i64_const(bits as i64);
            } else {
                self.c.i32_const(t.a as i32);
            }
        } else if op == O_FCONST {
            if t.ty == T_F32 {
                self.c.f32_const(t.a);
            } else {
                self.c.f64_const(t.b as u64 << 32 | t.a as u64);
            }
        } else if op == O_SYMADDR {
            let ps = self.p().syms[self.b().syms[t.a as usize] as usize];
            let k = self.osym_of(t.a);
            if ps.kind == SK_TLS && self.atomics {
                self.tls_base();
                self.c.op(w::I32_CONST);
                self.reloc(w::R_MEMORY_ADDR_TLS_SLEB, k, t.b as i32);
                self.c.sleb5(0);
                self.c.op(w::I32_ADD);
            } else {
                self.c.op(w::I32_CONST);
                if ps.kind == SK_FUNC {
                    if t.b != 0 {
                        let _ = self.refuse("an offset into a function's address");
                    }
                    self.fn_type_known(self.b().syms[t.a as usize], k);
                    self.reloc(w::R_TABLE_INDEX_SLEB, k, 0);
                } else {
                    self.reloc(w::R_MEMORY_ADDR_SLEB, k, t.b as i32);
                }
                self.c.sleb5(0);
            }
        } else if op == O_SLOTADDR {
            self.c.local(w::LOCAL_GET, self.fp);
            let off = self.slot_off[t.a as usize];
            if off != 0 {
                self.c.i32_const(off as i32);
                self.c.op(w::I32_ADD);
            }
        } else {
            self.c.i32_const(0);
        }
    }

    fn fn_type_known(self: &mut Self, ps: u32, k: u32) {
        if self.obj().syms[k as usize].ty != wo::NONE {
            return;
        }
        let p = self.p();
        let y = p.syms[ps as usize];
        let mut sg = wa::WSig::new();
        let mut found = false;
        if y.def != NONE {
            let cb = &p.bodies[y.def as usize];
            wa::classify(cb, cb.sig, self.vregs, &mut sg);
            found = true;
        } else if y.sig != NONE {
            let db = &p.decls[y.sig as usize];
            wa::classify(db, db.sig, self.vregs, &mut sg);
            found = true;
        } else {
            for bi in 0..p.bodies.len() {
                let cb = &p.bodies[bi];
                for j in 0..cb.insts.len() {
                    let ct = cb.insts[j];
                    if ct.op == O_CALL && cb.syms[ct.a as usize] == ps {
                        wa::classify(cb, ct.b, self.vregs, &mut sg);
                        found = true;
                        break;
                    }
                }
                if found {
                    break;
                }
            }
        }
        if !found {
            let _ = self.refuse("the address of an external function no call shows the signature of");
            return;
        }
        let mut enc = Vector::<u8>::new();
        wa::encode(&sg, &mut enc);
        let ty = self.obj().type_index(&enc);
        self.obj().import_type(k, ty);
    }

    pub(module) fn put(self: &mut Self, i: u32) {
        let l = self.local_of[i as usize];
        if l == NONE {
            self.c.op(w::DROP);
            return;
        }
        self.c.local(w::LOCAL_SET, l);
        self.value_write(self.vx(i));
    }

    pub(module) const fn value_write(self: &mut Self, x: u32) {
        let n = self.c.acc_op.len();
        self.c.acc_op[n - 1] = w::LOCAL_SET | VW_VALUE | ast::pick(self.lv.reads(x) == 1, VW_ONE, 0);
    }

    pub(module) fn mhome(self: &mut Self, v: Value) u32 {
        let x = self.vx(v);
        let h = if x == NONE {
            NONE
        } else {
            self.home[x as usize]
        };
        if h == NONE {
            let _ = self.refuse("internal: a memory value without a home");
            return 0;
        }
        return h;
    }

    fn maddr(self: &mut Self, v: Value) {
        let h = self.mhome(v);
        self.c.local(w::LOCAL_GET, self.fp);
        if h != 0 {
            self.c.i32_const(h as i32);
            self.c.op(w::I32_ADD);
        }
    }

    pub(module) fn mword(self: &mut Self, v: Value, k: u32) {
        let h = self.mhome(v);
        self.c.local(w::LOCAL_GET, self.fp);
        self.load_op(T_I64, h + 8 * k);
    }

    pub(module) fn load_op(self: &mut Self, t: u8, off: u32) {
        self.load_al(t, off, 15);
    }

    pub(module) fn load_al(self: &mut Self, t: u8, off: u32, al: u32) {
        let (op, nat) = if t == T_I8 {
            (w::I32_LOAD8_U, 0u32)
        } else if t == T_I16 {
            (w::I32_LOAD16_U, 1u32)
        } else if t == T_I64 {
            (w::I64_LOAD, 3u32)
        } else if t == T_F32 {
            (w::F32_LOAD, 2u32)
        } else if t == T_F64 {
            (w::F64_LOAD, 3u32)
        } else {
            (w::I32_LOAD, 2u32)
        };
        self.c.op(op);
        self.c.memarg(ast::pick(al < nat, al, nat), off);
    }

    pub(module) fn store_op(self: &mut Self, t: u8, off: u32) {
        self.store_al(t, off, 15);
    }

    pub(module) fn store_al(self: &mut Self, t: u8, off: u32, al: u32) {
        let (op, nat) = if t == T_I8 {
            (w::I32_STORE8, 0u32)
        } else if t == T_I16 {
            (w::I32_STORE16, 1u32)
        } else if t == T_I64 {
            (w::I64_STORE, 3u32)
        } else if t == T_F32 {
            (w::F32_STORE, 2u32)
        } else if t == T_F64 {
            (w::F64_STORE, 3u32)
        } else {
            (w::I32_STORE, 2u32)
        };
        self.c.op(op);
        self.c.memarg(ast::pick(al < nat, al, nat), off);
    }

    fn copy_chunk_load(self: &mut Self, kind: u8, off: u32) {
        if kind == T_NONE {
            self.sop(w::V128_LOAD);
            self.c.memarg(0, off);
        } else {
            self.load_al(kind, off, 0);
        }
    }

    fn copy_chunk_store(self: &mut Self, kind: u8, off: u32) {
        if kind == T_NONE {
            self.sop(w::V128_STORE);
            self.c.memarg(0, off);
        } else {
            self.store_al(kind, off, 0);
        }
    }

    pub(module) fn copy_mem(self: &mut Self, dl: u32, doff: u32, sl: u32, soff: u32, n: u32) {
        self.copy_mem_ex(dl, doff, sl, soff, n, false);
    }

    fn copy_mem_ex(self: &mut Self, dl: u32, doff: u32, sl: u32, soff: u32, n: u32, overlap: bool) {
        if n == 0 {
            return;
        }
        let mut offs: [u32; 10] = [0; 10];
        let mut kinds: [u8; 10] = [0; 10];
        let mut m: usize = 0;
        if self.simd && n >= 16 {
            let mut k: u32 = 0;
            while k + 16 <= n && m < 10 {
                offs[m] = k;
                kinds[m] = T_NONE;
                m += 1;
                k += 16;
            }
            if k < n && m < 10 {
                offs[m] = n - 16;
                kinds[m] = T_NONE;
                m += 1;
            }
        } else if n >= 8 {
            let mut k: u32 = 0;
            while k + 8 <= n && m < 10 {
                offs[m] = k;
                kinds[m] = T_I64;
                m += 1;
                k += 8;
            }
            if k < n && m < 10 {
                offs[m] = n - 8;
                kinds[m] = T_I64;
                m += 1;
            }
        } else if n >= 4 {
            offs[0] = 0;
            kinds[0] = T_I32;
            m = 1;
            if n > 4 {
                offs[1] = n - 4;
                kinds[1] = T_I32;
                m = 2;
            }
        } else {
            let mut k: u32 = 0;
            if n >= 2 {
                offs[m] = 0;
                kinds[m] = T_I16;
                m += 1;
                k = 2;
            }
            if k < n {
                offs[m] = k;
                kinds[m] = T_I8;
                m += 1;
            }
        }
        if overlap {
            for q in 0..m {
                self.c.local(w::LOCAL_GET, dl);
                self.c.local(w::LOCAL_GET, sl);
                self.copy_chunk_load(kinds[q], soff + offs[q]);
            }
            let mut q = m;
            while q > 0 {
                q -= 1;
                self.copy_chunk_store(kinds[q], doff + offs[q]);
            }
        } else {
            for q in 0..m {
                self.c.local(w::LOCAL_GET, dl);
                self.c.local(w::LOCAL_GET, sl);
                self.copy_chunk_load(kinds[q], soff + offs[q]);
                self.copy_chunk_store(kinds[q], doff + offs[q]);
            }
        }
    }

    fn mem_base(self: &mut Self, v: Value, n: u32) (u32, u32) {
        let mut so: u32 = 0;
        if self.slot_addr_of(v, 0, &mut so) && so <= 0xFFFFFFFFu32 - n {
            return (self.fp, so);
        }
        self.get(v);
        let l = self.tmp(w::I32);
        self.c.local(w::LOCAL_SET, l);
        return (l, 0);
    }

    // Emit an unrolled constant-length memset of `n` bytes at `dl + doff` using SIMD `v128.store`,
    // `i64.store`, `i32.store`, or `i16`/`i8` stores with an overlapping tail store to avoid a loop.
    fn fill_mem(self: &mut Self, dl: u32, doff: u32, byte: Value, n: u32) {
        if n == 0 {
            return;
        }
        let mut kv: u64 = 0;
        let is_const = self.const_of(byte, &mut kv);
        let b8 = kv & 0xFF;
        if self.simd && n >= 16 {
            let vl = if n > 16 {
                let l = self.tmp(w::V128);
                if is_const {
                    let bb = b8 * 0x0101010101010101u64;
                    self.vconst(bb, bb);
                } else {
                    self.get(byte);
                    self.sop(V_SPLAT[0]);
                }
                self.c.local(w::LOCAL_SET, l);
                l
            } else {
                NONE
            };
            let mut k: u32 = 0;
            while k + 16 <= n {
                self.c.local(w::LOCAL_GET, dl);
                if vl != NONE {
                    self.c.local(w::LOCAL_GET, vl);
                } else if is_const {
                    let bb = b8 * 0x0101010101010101u64;
                    self.vconst(bb, bb);
                } else {
                    self.get(byte);
                    self.sop(V_SPLAT[0]);
                }
                self.sop(w::V128_STORE);
                self.c.memarg(0, doff + k);
                k += 16;
            }
            if k < n {
                self.c.local(w::LOCAL_GET, dl);
                self.c.local(w::LOCAL_GET, vl);
                self.sop(w::V128_STORE);
                self.c.memarg(0, doff + n - 16);
            }
            return;
        }
        if n >= 8 {
            let wl = if n > 8 {
                let l = self.tmp(w::I64);
                if is_const {
                    self.c.i64_const((b8 * 0x0101010101010101u64) as i64);
                } else {
                    self.get(byte);
                    self.c.i32_const(0xFF);
                    self.c.op(w::I32_AND);
                    self.c.op(w::I64_EXTEND_I32_U);
                    self.c.i64_const(0x0101010101010101i64);
                    self.c.op(w::I64_MUL);
                }
                self.c.local(w::LOCAL_SET, l);
                l
            } else {
                NONE
            };
            let mut k: u32 = 0;
            while k + 8 <= n {
                self.c.local(w::LOCAL_GET, dl);
                if wl != NONE {
                    self.c.local(w::LOCAL_GET, wl);
                } else if is_const {
                    self.c.i64_const((b8 * 0x0101010101010101u64) as i64);
                } else {
                    self.get(byte);
                    self.c.i32_const(0xFF);
                    self.c.op(w::I32_AND);
                    self.c.op(w::I64_EXTEND_I32_U);
                    self.c.i64_const(0x0101010101010101i64);
                    self.c.op(w::I64_MUL);
                }
                self.store_al(T_I64, doff + k, 0);
                k += 8;
            }
            if k < n {
                self.c.local(w::LOCAL_GET, dl);
                self.c.local(w::LOCAL_GET, wl);
                self.store_al(T_I64, doff + n - 8, 0);
            }
            return;
        }
        if n >= 4 {
            let bl = if n > 4 {
                let l = self.tmp(w::I32);
                if is_const {
                    self.c.i32_const((b8 * 0x01010101u64) as i32);
                } else {
                    self.get(byte);
                    self.c.i32_const(0xFF);
                    self.c.op(w::I32_AND);
                    self.c.i32_const(0x01010101i32);
                    self.c.op(w::I32_MUL);
                }
                self.c.local(w::LOCAL_SET, l);
                l
            } else {
                NONE
            };
            self.c.local(w::LOCAL_GET, dl);
            if bl != NONE {
                self.c.local(w::LOCAL_GET, bl);
            } else if is_const {
                self.c.i32_const((b8 * 0x01010101u64) as i32);
            } else {
                self.get(byte);
                self.c.i32_const(0xFF);
                self.c.op(w::I32_AND);
                self.c.i32_const(0x01010101i32);
                self.c.op(w::I32_MUL);
            }
            self.store_al(T_I32, doff, 0);
            if n > 4 {
                self.c.local(w::LOCAL_GET, dl);
                self.c.local(w::LOCAL_GET, bl);
                self.store_al(T_I32, doff + n - 4, 0);
            }
            return;
        }
        let mut k: u32 = 0;
        let bl = if !is_const && n == 3 {
            let l = self.tmp(w::I32);
            self.get(byte);
            self.c.local(w::LOCAL_SET, l);
            l
        } else {
            NONE
        };
        if n >= 2 {
            self.c.local(w::LOCAL_GET, dl);
            if is_const {
                self.c.i32_const((b8 * 0x0101u64) as i32);
            } else {
                if bl != NONE {
                    self.c.local(w::LOCAL_GET, bl);
                } else {
                    self.get(byte);
                }
                self.c.i32_const(0xFF);
                self.c.op(w::I32_AND);
                self.c.i32_const(0x0101i32);
                self.c.op(w::I32_MUL);
            }
            self.store_al(T_I16, doff, 0);
            k = 2;
        }
        if k < n {
            self.c.local(w::LOCAL_GET, dl);
            if is_const {
                self.c.i32_const(b8 as i32);
            } else if bl != NONE {
                self.c.local(w::LOCAL_GET, bl);
            } else {
                self.get(byte);
            }
            self.store_al(T_I8, doff + k, 0);
        }
    }

    pub(module) fn sx(self: &mut Self, t: u8) {
        if t == T_I8 {
            self.c.op(w::I32_EXTEND8_S);
        } else if t == T_I16 {
            self.c.op(w::I32_EXTEND16_S);
        }
    }

    fn canon(self: &mut Self, t: u8) {
        let m = narrow_mask(t);
        if m != 0 {
            self.c.i32_const(m as i32);
            self.c.op(w::I32_AND);
        }
    }

    fn get_ext(self: &mut Self, v: Value, signed: bool) {
        self.get(v);
        if signed {
            let t = self.vt(v);
            self.sx(t);
        }
    }
}

extend Gen {
    // Lower one LIR instruction `i` to Wasm bytecode, skipping rematerialized/folded values and
    // dispatching SIMD/vector ops, scalar arithmetic/conversions, memory/atomics, bulk memory, and calls.
    pub(module) fn inst(self: &mut Self, i: u32) bool {
        let b = self.b();
        let t = b.insts[i as usize];
        let op = t.op;
        if wasm_is_mem_or_sync(op) && op != O_FENCE && self.wasm_atomic_builtin(t) != 3 {
            self.fence_active = false;
        }
        if self.remat[i as usize] || self.lv.pfold[i as usize] {
            return true;
        }
        if op == O_SYMADDR {
            if self.local_of[i as usize] != NONE {
                self.remat_value(i);
                self.put(i);
            }
            return true;
        }
        if op == O_WCONST {
            if self.local_of[i as usize] == NONE && self.home[i as usize] == NONE {
                return true;
            }
            if self.simd && (t.b == 2 || vfit(t.ty)) {
                self.vpre(i);
                self.vconst(b.words[t.a as usize], ast::pick(t.b == 2, b.words[t.a as usize + t.b as usize - 1], 0));
                self.vpost(i);
                return true;
            }
            let h = self.home[i as usize];
            for k in 0..t.b {
                self.c.local(w::LOCAL_GET, self.fp);
                self.c.i64_const(b.words[(t.a + k) as usize] as i64);
                self.store_op(T_I64, h + 8 * k);
            }
            return true;
        }
        if op == O_VEXTRACT && !self.mem_v(t.a) {
            self.vget(t.a);
            self.lane_op(VL_EXTRACT, t.ty);
            self.c.byte(t.aux as u8);
            self.put(i);
            return true;
        }
        if op == O_VEXTRACT {
            self.ld_lane(t.a, t.aux, t.ty, false, false);
            if !is_float(t.ty) && wa::wtype(t.ty) == w::I32 {
                self.c.op(w::I32_WRAP_I64);
            }
            self.put(i);
            return true;
        }
        if is_vec(t.ty) && op != O_LOAD && op != O_SELECT && op != O_CALL && op != O_CALLIND && op != O_VAARG && op != O_BITCAST || op == O_VOP {
            return self.vector(i, t);
        }
        if op == O_HTOF || op == O_FTOH {
            return self.refuse("a binary16 conversion");
        }
        if op >= O_ADD && op <= O_NOT {
            if t.ty == T_I128 {
                return self.int128(i, t);
            }
            self.int_push(i, t);
            self.put(i);
            return true;
        }
        if op == O_CLZ || op == O_CTZ || op == O_POPCNT {
            self.count_push(t);
            self.put(i);
            return true;
        }
        if op == O_BSWAP {
            return self.byte_swap(i, t);
        }
        if op == O_ADDO || op == O_SUBO || op == O_MULO {
            return self.ovf(i, t);
        }
        if op == O_ICMP {
            return self.icmp(i, t);
        }
        if op == O_FCMP {
            return self.fcmp(i, t);
        }
        if op == O_MULHU || op == O_MULHS {
            return self.mulhu(i, t);
        }
        if op == O_FMA {
            self.get(t.a);
            self.get(t.b);
            self.get(t.c);
            if t.ty == T_F64 {
                self.call_rt("fma", [w::F64, w::F64, w::F64], [w::F64]);
            } else {
                self.call_rt("fmaf", [w::F32, w::F32, w::F32], [w::F32]);
            }
            self.put(i);
            return true;
        }
        if op >= O_FADD && op <= O_FNEG || op == O_FSQRT {
            self.float_push(t);
            self.put(i);
            return true;
        }
        if op >= O_SEXT && op <= O_INTTOPTR {
            return self.convert(i, t);
        }
        if op == O_PTRADD {
            self.ptradd_push(t);
            self.put(i);
            return true;
        }
        if op == O_LOAD || op == O_ALOAD {
            if op == O_ALOAD && self.atomics {
                return self.atomic_load(i, t);
            }
            return self.load(i, t);
        }
        if op == O_STORE || op == O_ASTORE {
            if op == O_ASTORE && self.atomics {
                return self.atomic_store(t);
            }
            return self.store(t);
        }
        if op == O_ARMW || op == O_ACAS {
            return self.atomic(i, t);
        }
        if op == O_FENCE {
            self.emit_fence(i, t.aux);
            return true;
        }
        if op == O_VAEND {
            return true;
        }
        if op == O_SYS {
            if t.aux == SYS_SPIN || t.aux == SYS_BARRIER || t.aux == SYS_KEEP || sys_is_prefetch(t.aux) || t.aux == SYS_SFENCE {
                return true;
            }
            return self.refuse("a system operation of another processor");
        }
        if op == O_ASM {
            return self.asm_inst(t);
        }
        if op == O_MEMCPY || op == O_MEMSET {
            let mut n: u64 = 0;
            let overlap = op == O_MEMCPY && t.aux == MEM_OVERLAP;
            let lim: u64 = ast::pick(self.simd, 128u64, 64u64);
            if self.const_of(t.c, &mut n) && n > 0 && n <= lim {
                let nu = n as u32;
                let (dl, doff) = self.mem_base(t.a, nu);
                if op == O_MEMSET {
                    self.fill_mem(dl, doff, t.b, nu);
                } else {
                    let (sl, soff) = self.mem_base(t.b, nu);
                    self.copy_mem_ex(dl, doff, sl, soff, nu, overlap);
                }
                return true;
            }
            self.get(t.a);
            self.get(t.b);
            self.get(t.c);
            if self.vt(t.c) == T_I64 {
                self.c.op(w::I32_WRAP_I64);
            }
            self.c.op(0xFC);
            if op == O_MEMSET {
                self.c.uleb(0xB);
                self.c.uleb(0);
            } else {
                self.c.uleb(0xA);
                self.c.uleb(0);
                self.c.uleb(0);
            }
            self.obj().bulk = true;
            return true;
        }
        if op == O_SELECT {
            return self.select_op(i, t);
        }
        if op == O_CALL || op == O_CALLIND {
            return self.call(i, t);
        }
        if op == O_VASTART {
            self.get(t.a);
            if self.va_local == NONE {
                return self.refuse("va_start in a function that is not variadic");
            }
            self.c.local(w::LOCAL_GET, self.va_local);
            self.store_op(T_PTR, 0);
            return true;
        }
        if op == O_VAARG {
            return self.va_arg(i, t);
        }
        return self.refuse("an instruction the wasm generator does not compile");
    }

    fn float_push(self: &mut Self, t: Inst) {
        let op = t.op;
        let d = t.ty == T_F64;
        if op == O_FNEG {
            self.get(t.a);
            self.c.op(ast::pick(d, w::F64_NEG, w::F32_NEG));
        } else if op == O_FSQRT {
            self.get(t.a);
            self.c.op(ast::pick(d, w::F64_SQRT, w::F32_SQRT));
        } else {
            let swap = (op == O_FADD || op == O_FMUL) && self.swap_reads(t.a, t.b);
            self.get(ast::pick(swap, t.b, t.a));
            self.get(ast::pick(swap, t.a, t.b));
            self.c.op(ast::pick(d, w::F64_ADD, w::F32_ADD) + (op - O_FADD));
        }
    }

    fn ptradd_push(self: &mut Self, t: Inst) {
        self.get(t.a);
        if t.b != VNONE {
            self.get(t.b);
            if scale_of(t) != 1 {
                self.c.i32_const(scale_of(t) as i32);
                self.c.op(w::I32_MUL);
            }
            self.c.op(w::I32_ADD);
        }
        if t.c != 0 {
            self.c.i32_const(t.c as i32);
            self.c.op(w::I32_ADD);
        }
    }

    fn int_push(self: &mut Self, i: u32, t: Inst) {
        let op = t.op;
        if op >= O_CLZ && op <= O_POPCNT {
            self.count_push(t);
            return;
        }
        let ty = t.ty;
        let wide = ty == T_I64;
        if (op == O_OR || op == O_XOR || op == O_ADD) && (ty == T_I32 || ty == T_PTR || ty == T_I64) && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && (t.b & (VPARAM | VFLAG)) == 0 && t.b != VNONE && self.lv.pfold[t.a as usize] && self.lv.pfold[t.b as usize] && !self.lv.sunk[t.a as usize] && !self.lv.sunk[t.b as usize] {
            let rot = lv::rotate_of(self.b(), i);
            if rot.x != VNONE {
                if rot.x == rot.y {
                    self.get(rot.x);
                    if rot.amt == VNONE {
                        if wide {
                            self.c.i64_const(rot.k);
                        } else {
                            self.c.i32_const(rot.k as i32);
                        }
                    } else {
                        let ra = lv::rot_amount(self.b(), &self.lv.pfold, rot);
                        self.get(ra);
                        let rt = self.vt(ra);
                        if wide && rt != T_I64 {
                            self.c.op(w::I64_EXTEND_I32_U);
                        } else if !wide && rt == T_I64 {
                            self.c.op(w::I32_WRAP_I64);
                        }
                    }
                    self.c.op(
                        if wide {
                            ast::pick(rot.right, w::I64_ROTR, w::I64_ROTL)
                        } else {
                            ast::pick(rot.right, w::I32_ROTR, w::I32_ROTL)
                        },
                    );
                    return;
                }
                let bits: i64 = ast::pick(wide, 64i64, 32i64);
                self.get(rot.x);
                if wide {
                    self.c.i64_const(rot.k);
                    self.c.op(w::I64_SHL);
                } else {
                    self.c.i32_const(rot.k as i32);
                    self.c.op(w::I32_SHL);
                }
                self.get(rot.y);
                if wide {
                    self.c.i64_const(bits - rot.k as i64);
                    self.c.op(w::I64_SHR_U);
                } else {
                    self.c.i32_const((bits - rot.k as i64) as i32);
                    self.c.op(w::I32_SHR_U);
                }
                let join = if op == O_OR {
                    w::I32_OR
                } else if op == O_XOR {
                    w::I32_XOR
                } else {
                    w::I32_ADD
                };
                self.c.op(
                    if wide {
                        join + (w::I64_ADD - w::I32_ADD)
                    } else {
                        join
                    },
                );
                return;
            }
        }
        let signed = op == O_SDIV || op == O_SREM || op == O_ASHR;
        if op == O_NEG {
            if wide {
                self.c.i64_const(0);
            } else {
                self.c.i32_const(0);
            }
            self.get(t.a);
            self.c.op(ast::pick(wide, w::I64_SUB, w::I32_SUB));
        } else if op == O_NOT {
            self.get(t.a);
            if wide {
                self.c.i64_const(-1);
                self.c.op(w::I64_XOR);
            } else {
                self.c.i32_const(-1);
                self.c.op(w::I32_XOR);
            }
        } else {
            let comm = op == O_ADD || op == O_MUL || op >= O_AND && op <= O_XOR;
            let swap = comm && self.swap_reads(t.a, t.b);
            self.get_ext(ast::pick(swap, t.b, t.a), signed);
            if op == O_ASHR {
                self.get(t.b);
            } else {
                self.get_ext(ast::pick(swap, t.a, t.b), signed);
            }
            let k = op - O_ADD;
            let o32 = INT_OPS[k as usize];
            self.c.op(
                if wide {
                    o32 + (w::I64_ADD - w::I32_ADD)
                } else {
                    o32
                },
            );
        }
        let keeps = op == O_AND || op == O_OR || op == O_XOR || op == O_UDIV || op == O_UREM || op == O_LSHR;
        if !wide && !keeps {
            self.canon(ty);
        }
    }

    fn mulhu(self: &mut Self, i: u32, t: Inst) bool {
        let sgn = t.op == O_MULHS;
        if t.ty != T_I64 {
            let bits = type_bits(t.ty, 4);
            let ext = ast::pick(sgn, w::I64_EXTEND_I32_S, w::I64_EXTEND_I32_U);
            self.get_ext(t.a, sgn);
            self.c.op(ext);
            self.get_ext(t.b, sgn);
            self.c.op(ext);
            self.c.op(w::I64_MUL);
            self.c.i64_const(bits);
            self.c.op(ast::pick(sgn, w::I64_SHR_S, w::I64_SHR_U));
            self.c.op(w::I32_WRAP_I64);
            if sgn {
                self.canon(t.ty);
            }
            self.put(i);
            return true;
        }
        let la = self.plain_local(t.a);
        let lb = self.plain_local(t.b);
        if sgn {
            let x = self.local_for(t.a, la);
            let y = self.local_for(t.b, lb);
            self.mulh64(sgn, x, y, VNONE, VNONE);
        } else {
            self.mulh64(false, la, lb, t.a, t.b);
        }
        self.put(i);
        return true;
    }

    fn mulh64(self: &mut Self, sgn: bool, x: u32, y: u32, va: Value, vb: Value) {
        let al = self.tmp(w::I64);
        let ah = self.tmp(w::I64);
        let bl = self.tmp(w::I64);
        let bh = self.tmp(w::I64);
        let hl = self.tmp(w::I64);
        if x == NONE {
            self.get(va);
        }
        self.halves(x, al, ah);
        if y == NONE {
            self.get(vb);
        }
        self.halves(y, bl, bh);
        self.c.local(w::LOCAL_GET, ah);
        self.c.local(w::LOCAL_GET, bl);
        self.c.op(w::I64_MUL);
        self.c.local(w::LOCAL_SET, hl);
        self.c.local(w::LOCAL_GET, ah);
        self.c.local(w::LOCAL_GET, bh);
        self.c.op(w::I64_MUL);
        self.c.local(w::LOCAL_GET, hl);
        self.c.i64_const(32);
        self.c.op(w::I64_SHR_U);
        self.c.op(w::I64_ADD);
        self.c.local(w::LOCAL_GET, al);
        self.c.local(w::LOCAL_GET, bl);
        self.c.op(w::I64_MUL);
        self.c.i64_const(32);
        self.c.op(w::I64_SHR_U);
        self.c.local(w::LOCAL_GET, hl);
        self.c.i64_const(0xFFFFFFFF);
        self.c.op(w::I64_AND);
        self.c.op(w::I64_ADD);
        self.c.local(w::LOCAL_GET, al);
        self.c.local(w::LOCAL_GET, bh);
        self.c.op(w::I64_MUL);
        self.c.op(w::I64_ADD);
        self.c.i64_const(32);
        self.c.op(w::I64_SHR_U);
        self.c.op(w::I64_ADD);
        if sgn {
            for k in 0..2u32 {
                let (p, q) = if k == 0 {
                    (x, y)
                } else {
                    (y, x)
                };
                self.c.local(w::LOCAL_GET, p);
                self.c.i64_const(63);
                self.c.op(w::I64_SHR_S);
                self.c.local(w::LOCAL_GET, q);
                self.c.op(w::I64_AND);
                self.c.op(w::I64_SUB);
            }
        }
    }

    pub(module) fn vec_mulh(self: &mut Self, i: u32, t: Inst) {
        let sgn = t.op == O_MULHS;
        let lt = lane_type(t.ty);
        let lb = type_bits(lt, 4);
        let d = self.vdef(i);
        let x = self.tmp(w::I64);
        let y = self.tmp(w::I64);
        for k in 0..lanes(t.ty) {
            self.ld_lane_to(x, t.a, k, lt, sgn, false);
            self.ld_lane_to(y, t.b, k, lt, sgn, false);
            if lb == 64 {
                self.mulh64(sgn, x, y, VNONE, VNONE);
            } else {
                self.c.local(w::LOCAL_GET, x);
                self.c.local(w::LOCAL_GET, y);
                self.c.op(w::I64_MUL);
                self.c.i64_const(lb);
                self.c.op(ast::pick(sgn, w::I64_SHR_S, w::I64_SHR_U));
            }
            self.c.local(w::LOCAL_SET, x);
            self.st_lane(x, d, k, lt, false);
        }
    }

    fn halves(self: &mut Self, v: u32, lo: u32, hi: u32) {
        let src = if v != NONE {
            self.c.local(w::LOCAL_GET, v);
            v
        } else {
            self.c.local(w::LOCAL_TEE, lo);
            lo
        };
        self.c.i64_const(32);
        self.c.op(w::I64_SHR_U);
        self.c.local(w::LOCAL_SET, hi);
        self.c.local(w::LOCAL_GET, src);
        self.c.i64_const(0xFFFFFFFF);
        self.c.op(w::I64_AND);
        self.c.local(w::LOCAL_SET, lo);
    }

    fn byte_swap(self: &mut Self, i: u32, t: Inst) bool {
        let own = self.plain_local(t.a);
        if t.ty == T_I16 {
            let x = self.copy_of(t.a, own);
            self.c.i32_const(8);
            self.c.op(w::I32_SHL);
            self.c.local(w::LOCAL_GET, x);
            self.c.i32_const(8);
            self.c.op(w::I32_SHR_U);
            self.c.op(w::I32_OR);
            self.c.i32_const(0xFFFF);
            self.c.op(w::I32_AND);
        } else if t.ty == T_I32 || t.ty == T_PTR {
            let x = self.copy_of(t.a, own);
            self.c.i32_const(0x00FF00FF);
            self.c.op(w::I32_AND);
            self.c.i32_const(8);
            self.c.op(w::I32_ROTR);
            self.c.local(w::LOCAL_GET, x);
            self.c.i32_const(24);
            self.c.op(w::I32_ROTR);
            self.c.i32_const(0x00FF00FF);
            self.c.op(w::I32_AND);
            self.c.op(w::I32_OR);
        } else {
            let x = self.tmp(w::I64);
            self.get(t.a);
            let steps: [(i64, i64); 2] = [(0x00FF00FF00FF00FF, 8), (0x0000FFFF0000FFFF, 16)];
            for k in 0..2usize {
                let (m, s) = steps[k];
                self.c.local(w::LOCAL_TEE, x);
                self.c.i64_const(m);
                self.c.op(w::I64_AND);
                self.c.i64_const(s);
                self.c.op(w::I64_SHL);
                self.c.local(w::LOCAL_GET, x);
                self.c.i64_const(s);
                self.c.op(w::I64_SHR_U);
                self.c.i64_const(m);
                self.c.op(w::I64_AND);
                self.c.op(w::I64_OR);
            }
            self.c.i64_const(32);
            self.c.op(w::I64_ROTL);
        }
        self.put(i);
        return true;
    }

    fn count_push(self: &mut Self, t: Inst) {
        let ty = t.ty;
        let bits = type_bits(ty, 4);
        if ty == T_I64 {
            self.get(t.a);
            self.c.op(w::I64_CLZ + (t.op - O_CLZ));
        } else if t.op == O_CLZ {
            self.get(t.a);
            self.c.op(w::I32_CLZ);
            if bits < 32 {
                self.c.i32_const((32 - bits) as i32);
                self.c.op(w::I32_SUB);
            }
        } else if t.op == O_CTZ {
            self.get(t.a);
            if bits < 32 {
                self.c.i32_const((1u32 << bits) as i32);
                self.c.op(w::I32_OR);
            }
            self.c.op(w::I32_CTZ);
        } else {
            self.get(t.a);
            self.c.op(w::I32_POPCNT);
        }
    }

    fn local_for(self: &mut Self, v: Value, own: u32) u32 {
        if own != NONE {
            return own;
        }
        let x = self.tmp(w::I64);
        self.get(v);
        self.c.local(w::LOCAL_SET, x);
        return x;
    }

    fn copy_of(self: &mut Self, v: Value, own: u32) u32 {
        self.get(v);
        if own != NONE {
            return own;
        }
        let x = self.tmp(w::I32);
        self.c.local(w::LOCAL_TEE, x);
        return x;
    }

    pub(module) const fn plain_local(self: &Self, v: Value) u32 {
        if v == VNONE || (v & VFLAG) != 0 || (v & VPARAM) == 0 && (self.remat[v as usize] || self.lv.pfold[v as usize]) {
            return NONE;
        }
        let x = self.vx(v);
        return if x == NONE {
            NONE
        } else {
            self.local_of[x as usize]
        };
    }

    fn ovf(self: &mut Self, i: u32, t: Inst) bool {
        let ty = t.ty;
        let op = t.op;
        let signed = t.aux == OV_SIGNED;
        let fx = self.lv.flag_of[i as usize];
        let fl = if fx == NONE {
            NONE
        } else {
            self.local_of[fx as usize]
        };
        if ty == T_I64 && op == O_MULO {
            return self.mulo64(i, t, signed, fx, fl);
        }
        let wide = ty == T_I64;
        let bits = type_bits(ty, 4);
        let big = op == O_MULO && bits == 32;
        if fl == NONE {
            if self.local_of[i as usize] == NONE {
                return true;
            }
            self.get(t.a);
            self.get(t.b);
            let o = if op == O_ADDO {
                w::I32_ADD
            } else if op == O_SUBO {
                w::I32_SUB
            } else {
                w::I32_MUL
            };
            let d = if wide {
                w::I64_ADD - w::I32_ADD
            } else {
                0u8
            };
            self.c.op(o + d);
            if bits < 32 {
                self.canon(ty);
            }
            self.put(i);
            return true;
        }
        let wt = ast::pick(wide || big, w::I64, w::I32);
        if bits < 32 || big {
            let x = self.tmp(wt);
            let big_r = big;
            for q in 0..2 {
                let v = ast::pick(q == 0, t.a, t.b);
                self.get_ext(v, signed);
                if big_r {
                    self.c.op(ast::pick(signed, w::I64_EXTEND_I32_S, w::I64_EXTEND_I32_U));
                }
            }
            let o = if op == O_ADDO {
                w::I32_ADD
            } else if op == O_SUBO {
                w::I32_SUB
            } else {
                w::I32_MUL
            };
            self.c.op(
                if big_r {
                    o + (w::I64_ADD - w::I32_ADD)
                } else {
                    o
                },
            );
            self.c.local(w::LOCAL_SET, x);
            if self.local_of[i as usize] != NONE {
                self.c.local(w::LOCAL_GET, x);
                if big_r {
                    self.c.op(w::I32_WRAP_I64);
                } else {
                    self.canon(ty);
                }
                self.c.local(w::LOCAL_SET, self.local_of[i as usize]);
                self.value_write(i);
            }
            self.c.local(w::LOCAL_GET, x);
            if big_r {
                self.c.local(w::LOCAL_GET, x);
                self.c.op(w::I32_WRAP_I64);
                self.c.op(ast::pick(signed, w::I64_EXTEND_I32_S, w::I64_EXTEND_I32_U));
                self.c.op(w::I64_NE);
            } else {
                self.c.local(w::LOCAL_GET, x);
                self.canon(ty);
                if signed {
                    self.sx(ty);
                }
                self.c.op(w::I32_NE);
            }
            self.c.local(w::LOCAL_SET, fl);
            self.value_write(fx);
            return true;
        }
        let add = op == O_ADDO;
        let la = self.plain_local(t.a);
        let lb = self.plain_local(t.b);
        self.get(t.a);
        let xa = if la != NONE {
            la
        } else {
            let ra = self.tmp(wt);
            self.c.local(w::LOCAL_TEE, ra);
            ra
        };
        self.get(t.b);
        let xb = if lb != NONE || add && !signed {
            lb
        } else {
            let rb = self.tmp(wt);
            self.c.local(w::LOCAL_TEE, rb);
            rb
        };
        let li = self.local_of[i as usize];
        let x = if li != NONE && li != la && (li != lb || add && !signed) {
            li
        } else {
            self.tmp(wt)
        };
        let o = ast::pick(add, w::I32_ADD, w::I32_SUB);
        let d = if wide {
            w::I64_ADD - w::I32_ADD
        } else {
            0u8
        };
        self.c.op(o + d);
        self.c.local(w::LOCAL_SET, x);
        if x == li && la != NONE && (add && !signed || lb != NONE) && self.next_reads_flag(i) {
            self.value_write(i);
            self.lazy = (i, x, xa, xb);
            return true;
        }
        if x == li && li != NONE {
            self.value_write(i);
        }
        self.ovf_flag(add, signed, wide, x, xa, xb);
        self.c.local(w::LOCAL_SET, fl);
        self.value_write(fx);
        if li != NONE && x != li {
            self.c.local(w::LOCAL_GET, x);
            self.c.local(w::LOCAL_SET, li);
            self.value_write(i);
        }
        return true;
    }

    fn ovf_flag(self: &mut Self, add: bool, signed: bool, wide: bool, x: u32, xa: u32, xb: u32) {
        if signed {
            self.c.local(w::LOCAL_GET, xb);
            if wide {
                self.c.i64_const(0);
            } else {
                self.c.i32_const(0);
            }
            self.c.op(ast::pick(wide, w::I64_LT_S, w::I32_LT_S));
            self.c.local(w::LOCAL_GET, ast::pick(add, x, xa));
            self.c.local(w::LOCAL_GET, ast::pick(add, xa, x));
            self.c.op(ast::pick(wide, w::I64_LT_S, w::I32_LT_S));
            self.c.op(w::I32_XOR);
        } else {
            self.c.local(w::LOCAL_GET, ast::pick(add, x, xa));
            self.c.local(w::LOCAL_GET, ast::pick(add, xa, xb));
            self.c.op(ast::pick(wide, w::I64_LT_U, w::I32_LT_U));
        }
    }

    fn next_reads_flag(self: &Self, i: u32) bool {
        let b = self.b();
        let k = self.lv.def_blk[i as usize];
        let bk = b.blocks[k as usize];
        let f = VFLAG | i;
        if i + 1 >= bk.start + bk.len {
            return false;
        }
        let n = b.insts[i as usize + 1];
        if n.op != O_SELECT || n.a != f || n.b == f || n.c == f {
            return false;
        }
        let mut us = Vector::<Value>::new();
        for j in 0..b.insts.len() as u32 {
            if j == i + 1 {
                continue;
            }
            lv::each_use(b, b.insts[j as usize], &mut us);
            for q in 0..us.len() {
                if us[q] == f {
                    return false;
                }
            }
        }
        return true;
    }

    fn mulo64(self: &mut Self, i: u32, t: Inst, signed: bool, fx: u32, fl: u32) bool {
        if fl == NONE {
            if self.local_of[i as usize] != NONE {
                self.get(t.a);
                self.get(t.b);
                self.c.op(w::I64_MUL);
                self.put(i);
            }
            return true;
        }
        let dst = self.local_of[i as usize];
        let mut kc: u64 = 0;
        let kb = self.const_of(t.b, &mut kc);
        let ka = !kb && self.const_of(t.a, &mut kc);
        if kb || ka {
            let va = ast::pick(kb, t.a, t.b);
            if kc == 0 {
                self.c.i32_const(0);
                self.c.local(w::LOCAL_SET, fl);
                self.value_write(fx);
                if dst != NONE {
                    self.c.i64_const(0);
                    self.c.local(w::LOCAL_SET, dst);
                    self.value_write(i);
                }
                return true;
            }
            if kc == 1 {
                self.c.i32_const(0);
                self.c.local(w::LOCAL_SET, fl);
                self.value_write(fx);
                if dst != NONE {
                    self.get(va);
                    self.c.local(w::LOCAL_SET, dst);
                    self.value_write(i);
                }
                return true;
            }
            let la = self.local_for(va, self.plain_local(va));
            let is_pow2 = (kc & kc - 1) == 0;
            if !signed {
                let limit = ~0u64 / kc;
                self.c.local(w::LOCAL_GET, la);
                self.c.i64_const(limit as i64);
                self.c.op(w::I64_GT_U);
                self.c.local(w::LOCAL_SET, fl);
                self.value_write(fx);
                if dst != NONE {
                    self.c.local(w::LOCAL_GET, la);
                    if is_pow2 {
                        self.c.i64_const(kc.trailing_zeros() as i64);
                        self.c.op(w::I64_SHL);
                    } else {
                        self.c.i64_const(kc as i64);
                        self.c.op(w::I64_MUL);
                    }
                    self.c.local(w::LOCAL_SET, dst);
                    self.value_write(i);
                }
                return true;
            }
            let cs = kc as i64;
            if cs == -1 {
                self.c.local(w::LOCAL_GET, la);
                self.c.i64_const(i64::MIN);
                self.c.op(w::I64_EQ);
                self.c.local(w::LOCAL_SET, fl);
                self.value_write(fx);
                if dst != NONE {
                    self.c.i64_const(0);
                    self.c.local(w::LOCAL_GET, la);
                    self.c.op(w::I64_SUB);
                    self.c.local(w::LOCAL_SET, dst);
                    self.value_write(i);
                }
                return true;
            }
            if cs > 1 && is_pow2 {
                let s = kc.trailing_zeros() as i64;
                let lp = if dst != NONE && dst != la {
                    dst
                } else {
                    self.tmp(w::I64)
                };
                self.c.local(w::LOCAL_GET, la);
                self.c.i64_const(s);
                self.c.op(w::I64_SHL);
                self.c.local(w::LOCAL_SET, lp);
                if lp == dst {
                    self.value_write(i);
                }
                self.c.local(w::LOCAL_GET, lp);
                self.c.i64_const(s);
                self.c.op(w::I64_SHR_S);
                self.c.local(w::LOCAL_GET, la);
                self.c.op(w::I64_NE);
                self.c.local(w::LOCAL_SET, fl);
                self.value_write(fx);
                if dst != NONE && lp != dst {
                    self.c.local(w::LOCAL_GET, lp);
                    self.c.local(w::LOCAL_SET, dst);
                    self.value_write(i);
                }
                return true;
            }
            let lo = if cs > 0 {
                i64::MIN / cs
            } else {
                i64::MAX / cs
            };
            let hi = if cs > 0 {
                i64::MAX / cs
            } else {
                i64::MIN / cs
            };
            let span = (hi as u64).wrapping_sub(lo as u64);
            self.c.local(w::LOCAL_GET, la);
            if lo != 0 {
                self.c.i64_const(lo);
                self.c.op(w::I64_SUB);
            }
            self.c.i64_const(span as i64);
            self.c.op(w::I64_GT_U);
            self.c.local(w::LOCAL_SET, fl);
            self.value_write(fx);
            if dst != NONE {
                self.c.local(w::LOCAL_GET, la);
                self.c.i64_const(cs);
                self.c.op(w::I64_MUL);
                self.c.local(w::LOCAL_SET, dst);
                self.value_write(i);
            }
            return true;
        }
        let la = self.local_for(t.a, self.plain_local(t.a));
        let lb = self.local_for(t.b, self.plain_local(t.b));
        let lp = if dst != NONE && dst != la && dst != lb {
            dst
        } else {
            self.tmp(w::I64)
        };
        self.c.local(w::LOCAL_GET, la);
        self.c.local(w::LOCAL_GET, lb);
        self.c.op(w::I64_MUL);
        self.c.local(w::LOCAL_SET, lp);
        if lp == dst {
            self.value_write(i);
        }
        if signed {
            self.c.local(w::LOCAL_GET, la);
            self.c.i64_const(32);
            self.c.op(w::I64_SHL);
            self.c.i64_const(32);
            self.c.op(w::I64_SHR_S);
            self.c.local(w::LOCAL_GET, la);
            self.c.op(w::I64_XOR);
            self.c.local(w::LOCAL_GET, lb);
            self.c.i64_const(32);
            self.c.op(w::I64_SHL);
            self.c.i64_const(32);
            self.c.op(w::I64_SHR_S);
            self.c.local(w::LOCAL_GET, lb);
            self.c.op(w::I64_XOR);
            self.c.op(w::I64_OR);
            self.c.op(w::I64_EQZ);
            self.c.op(w::IF);
            self.c.op(w::I32);
            self.c.i32_const(0);
            self.c.op(w::ELSE);
            self.c.local(w::LOCAL_GET, la);
            self.c.op(w::I64_EQZ);
            self.c.op(w::IF);
            self.c.op(w::I32);
            self.c.i32_const(0);
            self.c.op(w::ELSE);
            self.c.local(w::LOCAL_GET, la);
            self.c.i64_const(-1);
            self.c.op(w::I64_EQ);
            self.c.local(w::LOCAL_GET, lb);
            self.c.i64_const(i64::MIN);
            self.c.op(w::I64_EQ);
            self.c.op(w::I32_AND);
            self.c.op(w::IF);
            self.c.op(w::I32);
            self.c.i32_const(1);
            self.c.op(w::ELSE);
            self.c.local(w::LOCAL_GET, lp);
            self.c.local(w::LOCAL_GET, la);
            self.c.op(w::I64_DIV_S);
            self.c.local(w::LOCAL_GET, lb);
            self.c.op(w::I64_NE);
            self.c.op(w::END);
            self.c.op(w::END);
            self.c.op(w::END);
        } else {
            self.c.local(w::LOCAL_GET, la);
            self.c.local(w::LOCAL_GET, lb);
            self.c.op(w::I64_OR);
            self.c.i64_const(32);
            self.c.op(w::I64_SHR_U);
            self.c.op(w::I64_EQZ);
            self.c.op(w::IF);
            self.c.op(w::I32);
            self.c.i32_const(0);
            self.c.op(w::ELSE);
            self.c.local(w::LOCAL_GET, la);
            self.c.op(w::I64_EQZ);
            self.c.op(w::IF);
            self.c.op(w::I32);
            self.c.i32_const(0);
            self.c.op(w::ELSE);
            self.c.local(w::LOCAL_GET, lp);
            self.c.local(w::LOCAL_GET, la);
            self.c.op(w::I64_DIV_U);
            self.c.local(w::LOCAL_GET, lb);
            self.c.op(w::I64_NE);
            self.c.op(w::END);
            self.c.op(w::END);
        }
        self.c.local(w::LOCAL_SET, fl);
        self.value_write(fx);
        if dst != NONE && lp != dst {
            self.c.local(w::LOCAL_GET, lp);
            self.c.local(w::LOCAL_SET, dst);
            self.value_write(i);
        }
        return true;
    }

    fn icmp(self: &mut Self, i: u32, t: Inst) bool {
        let ty = self.vt(t.a);
        let c = t.aux;
        if ty == T_I128 {
            let al = self.tmp(w::I64);
            let ah = self.tmp(w::I64);
            let bl = self.tmp(w::I64);
            let bh = self.tmp(w::I64);
            self.mword(t.a, 0);
            self.c.local(w::LOCAL_SET, al);
            self.mword(t.a, 1);
            self.c.local(w::LOCAL_SET, ah);
            self.mword(t.b, 0);
            self.c.local(w::LOCAL_SET, bl);
            self.mword(t.b, 1);
            self.c.local(w::LOCAL_SET, bh);
            if c == C_EQ || c == C_NE {
                self.c.local(w::LOCAL_GET, al);
                self.c.local(w::LOCAL_GET, bl);
                self.c.op(w::I64_XOR);
                self.c.local(w::LOCAL_GET, ah);
                self.c.local(w::LOCAL_GET, bh);
                self.c.op(w::I64_XOR);
                self.c.op(w::I64_OR);
                self.c.op(w::I64_EQZ);
                if c == C_NE {
                    self.c.op(w::I32_EQZ);
                }
            } else {
                let strict: []u8 = [
                    0,
                    0,
                    w::I64_LT_S,
                    w::I64_LT_S,
                    w::I64_GT_S,
                    w::I64_GT_S,
                    w::I64_LT_U,
                    w::I64_LT_U,
                    w::I64_GT_U,
                    w::I64_GT_U,
                ];
                let low: []u8 = [
                    0,
                    0,
                    w::I64_LT_U,
                    w::I64_LE_U,
                    w::I64_GT_U,
                    w::I64_GE_U,
                    w::I64_LT_U,
                    w::I64_LE_U,
                    w::I64_GT_U,
                    w::I64_GE_U,
                ];
                self.c.local(w::LOCAL_GET, ah);
                self.c.local(w::LOCAL_GET, bh);
                self.c.op(strict[c as usize]);
                self.c.local(w::LOCAL_GET, ah);
                self.c.local(w::LOCAL_GET, bh);
                self.c.op(w::I64_EQ);
                self.c.local(w::LOCAL_GET, al);
                self.c.local(w::LOCAL_GET, bl);
                self.c.op(low[c as usize]);
                self.c.op(w::I32_AND);
                self.c.op(w::I32_OR);
            }
            self.put(i);
            return true;
        }
        self.cmp_push(t, c, false);
        self.put(i);
        return true;
    }

    fn cmp_push(self: &mut Self, t: Inst, c: u16, truth: bool) {
        let ty = self.vt(t.a);
        let mut z: u64 = 1;
        let x = if (c == C_EQ || c == C_NE) && self.const_of(t.b, &mut z) && z == 0 {
            t.a
        } else if (c == C_EQ || c == C_NE) && self.const_of(t.a, &mut z) && z == 0 {
            t.b
        } else {
            VNONE
        };
        if x != VNONE && (c == C_EQ || truth && ty != T_I64) {
            self.get(x);
            if c == C_EQ {
                self.c.op(ast::pick(ty == T_I64, w::I64_EQZ, w::I32_EQZ));
            }
            return;
        }
        let signed = c >= C_SLT && c <= C_SGE;
        self.get_ext(t.a, signed);
        self.get_ext(t.b, signed);
        let o = CMP_OPS[c as usize];
        self.c.op(
            if ty == T_I64 {
                o + (w::I64_EQ - w::I32_EQ)
            } else {
                o
            },
        );
    }

    pub(module) fn get_cond(self: &mut Self, v: Value, neg: bool, truth: bool) {
        if (v & (VPARAM | VFLAG)) == 0 && self.lv.pfold[v as usize] && self.b().insts[v as usize].op == O_ICMP {
            let t = self.b().insts[v as usize];
            self.cmp_push(
                t,
                if neg {
                    opposite(t.aux)
                } else {
                    t.aux
                },
                truth,
            );
            return;
        }
        self.get(v);
        if neg {
            self.c.op(w::I32_EQZ);
        }
    }

    fn fcmp(self: &mut Self, i: u32, t: Inst) bool {
        let d = if self.vt(t.a) == T_F64 {
            w::F64_EQ - w::F32_EQ
        } else {
            0u8
        };
        let c = t.aux;
        if c == C_UNO {
            self.get(t.a);
            self.get(t.a);
            self.c.op(w::F32_NE + d);
            self.get(t.b);
            self.get(t.b);
            self.c.op(w::F32_NE + d);
            self.c.op(w::I32_OR);
        } else if c == C_ONE || c == C_UEQ {
            self.get(t.a);
            self.get(t.b);
            self.c.op(w::F32_LT + d);
            self.get(t.a);
            self.get(t.b);
            self.c.op(w::F32_GT + d);
            self.c.op(w::I32_OR);
            if c == C_UEQ {
                self.c.op(w::I32_EQZ);
            }
        } else {
            self.get(t.a);
            self.get(t.b);
            let o = fcmp_op(c);
            self.c.op(o + d);
        }
        self.put(i);
        return true;
    }

    fn convert(self: &mut Self, i: u32, t: Inst) bool {
        let op = t.op;
        let from = self.vt(t.a);
        let to = t.ty;
        if op == O_BITCAST {
            return self.bitcast(i, t);
        }
        if from == T_I128 || to == T_I128 {
            return self.convert128(i, t);
        }
        if (op == O_SEXT || op == O_ZEXT) && self.ext_load_push(t) {
            if to != T_I64 {
                self.canon(to);
            }
            self.put(i);
            return true;
        }
        if op == O_SEXT || op == O_ZEXT || op == O_TRUNC || op == O_PTRTOINT || op == O_INTTOPTR {
            self.get(t.a);
            let fw = from == T_I64;
            let tw = to == T_I64;
            if op == O_SEXT && !fw {
                self.sx(from);
            }
            if !fw && tw {
                self.c.op(ast::pick(op == O_SEXT, w::I64_EXTEND_I32_S, w::I64_EXTEND_I32_U));
            } else if fw && !tw {
                self.c.op(w::I32_WRAP_I64);
            }
            if !tw {
                self.canon(to);
            }
            self.put(i);
            return true;
        }
        if op == O_FPEXT || op == O_FPTRUNC {
            self.get(t.a);
            self.c.op(ast::pick(op == O_FPEXT, w::F64_PROMOTE_F32, w::F32_DEMOTE_F64));
            self.put(i);
            return true;
        }
        if op == O_SITOFP || op == O_UITOFP {
            let s = op == O_SITOFP;
            self.get_ext(t.a, s);
            let base = ast::pick(to == T_F32, w::F32_CONVERT_I32_S, w::F64_CONVERT_I32_S);
            let k = ast::pick(from == T_I64, 2u8, 0) + ast::pick(s, 0u8, 1);
            self.c.op(base + k);
            self.put(i);
            return true;
        }
        return self.fp_to_int(i, t);
    }

    fn fp_to_int(self: &mut Self, i: u32, t: Inst) bool {
        let fd = self.vt(t.a) == T_F64;
        let tb = type_bits(t.ty, 4);
        if t.aux != CV_UNCHECKED && (tb == 32 || tb == 64) {
            self.get(t.a);
            self.c.op(0xFC);
            self.c.uleb(ast::pick(tb == 64, 4u8, 0) + ast::pick(fd, 2u8, 0) + ast::pick(t.op == O_FPTOSI, 0u8, 1));
            self.obj().nontrapping_fptoint = true;
            self.put(i);
            return true;
        }
        let x = self.tmp(ast::pick(fd, w::F64, w::F32));
        self.get(t.a);
        self.c.local(w::LOCAL_SET, x);
        self.trunc_sat(x, fd, t.ty, t.op == O_FPTOSI, t.aux == CV_UNCHECKED);
        self.put(i);
        return true;
    }

    fn trunc_sat(self: &mut Self, x: u32, fd: bool, to: u8, signed: bool, unchecked: bool) {
        let tb = type_bits(to, 4);
        let wide = to == T_I64;
        let tr = if wide {
            ast::pick(fd, w::I64_TRUNC_F64_S, w::I64_TRUNC_F32_S) + ast::pick(signed, 0u8, 1)
        } else {
            ast::pick(fd, w::I32_TRUNC_F64_S, w::I32_TRUNC_F32_S) + ast::pick(signed || tb < 32, 0u8, 1)
        };
        if unchecked {
            self.c.local(w::LOCAL_GET, x);
            self.c.op(tr);
            if !wide {
                self.canon(to);
            }
            return;
        }
        let rt = ast::pick(wide, w::I64, w::I32);
        let lo: f64 = if signed {
            -fpow2(tb - 1)
        } else {
            0.0
        };
        let hi: f64 = if signed {
            fpow2(tb - 1)
        } else {
            fpow2(tb)
        };
        let mn: u64 = if signed {
            (1u64 << (tb - 1) as u64).wrapping_neg()
        } else {
            0
        };
        let mx: u64 = if signed {
            (1u64 << (tb - 1) as u64) - 1
        } else {
            trunc_to(~0u64, tb)
        };
        self.c.local(w::LOCAL_GET, x);
        self.c.local(w::LOCAL_GET, x);
        self.c.op(ast::pick(fd, w::F64_NE, w::F32_NE));
        self.c.op(w::IF);
        self.c.op(rt);
        self.int_const(wide, 0);
        self.c.op(w::ELSE);
        self.c.local(w::LOCAL_GET, x);
        if !fd {
            self.c.op(w::F64_PROMOTE_F32);
        }
        self.c.f64_const(fl::f64_bits(lo - 1.0));
        self.c.op(w::F64_LE);
        self.c.op(w::IF);
        self.c.op(rt);
        self.int_const(wide, trunc_to(mn, tb));
        self.c.op(w::ELSE);
        self.c.local(w::LOCAL_GET, x);
        if !fd {
            self.c.op(w::F64_PROMOTE_F32);
        }
        self.c.f64_const(fl::f64_bits(hi));
        self.c.op(w::F64_GE);
        self.c.op(w::IF);
        self.c.op(rt);
        self.int_const(wide, trunc_to(mx, tb));
        self.c.op(w::ELSE);
        self.c.local(w::LOCAL_GET, x);
        self.c.op(tr);
        if !wide {
            self.canon(to);
        }
        self.c.op(w::END);
        self.c.op(w::END);
        self.c.op(w::END);
    }

    pub(module) fn int_const(self: &mut Self, wide: bool, v: u64) {
        if wide {
            self.c.i64_const(v as i64);
        } else {
            self.c.i32_const((v as u32) as i32);
        }
    }

    fn bitcast(self: &mut Self, i: u32, t: Inst) bool {
        let from = self.vt(t.a);
        let to = t.ty;
        if self.simd && self.cast_fits(t) {
            let vin = is_vec(from) || from == T_I128;
            let sc = ast::pick(vin, to, from);
            let lt = ast::pick(is_float(sc), sc, ast::pick(type_bytes(sc, 4) == 8, T_I64, T_I32));
            self.vpre(i);
            if vin {
                self.vget(t.a);
            } else {
                self.get(t.a);
                self.lane_op(VL_SPLAT, lt);
            }
            if is_vec(to) || to == T_I128 {
                self.vpost(i);
            } else {
                self.lane_op(VL_EXTRACT, lt);
                self.c.byte(0);
                self.put(i);
            }
            return true;
        }
        let mf = pl::in_mem(from);
        let mt = pl::in_mem(to);
        if mf && mt {
            if self.home[i as usize] != NONE {
                let n = type_bytes(to, 4);
                let d = self.home[i as usize];
                let s = self.mhome(t.a);
                if d != s {
                    self.copy_mem(self.fp, d, self.fp, s, n);
                }
            }
            return true;
        }
        if mf {
            let s = self.mhome(t.a);
            self.c.local(w::LOCAL_GET, self.fp);
            self.load_op(to, s);
            self.put(i);
            return true;
        }
        if mt {
            if self.home[i as usize] != NONE {
                self.c.local(w::LOCAL_GET, self.fp);
                self.get(t.a);
                self.store_op(from, self.home[i as usize]);
            }
            return true;
        }
        self.get(t.a);
        if from == T_F32 && to != T_F32 {
            self.c.op(w::I32_REINTERPRET_F32);
        } else if from == T_F64 && to != T_F64 {
            self.c.op(w::I64_REINTERPRET_F64);
        } else if to == T_F32 && from != T_F32 {
            self.c.op(w::F32_REINTERPRET_I32);
        } else if to == T_F64 && from != T_F64 {
            self.c.op(w::F64_REINTERPRET_I64);
        }
        self.put(i);
        return true;
    }

    fn convert128(self: &mut Self, i: u32, t: Inst) bool {
        let op = t.op;
        let from = self.vt(t.a);
        let to = t.ty;
        if op == O_SEXT || op == O_ZEXT {
            if self.home[i as usize] == NONE {
                return true;
            }
            let h = self.home[i as usize];
            let lo = self.tmp(w::I64);
            self.get(t.a);
            if from != T_I64 {
                if op == O_SEXT {
                    self.sx(from);
                }
                self.c.op(ast::pick(op == O_SEXT, w::I64_EXTEND_I32_S, w::I64_EXTEND_I32_U));
            }
            self.c.local(w::LOCAL_SET, lo);
            self.c.local(w::LOCAL_GET, self.fp);
            self.c.local(w::LOCAL_GET, lo);
            self.store_op(T_I64, h);
            self.c.local(w::LOCAL_GET, self.fp);
            if op == O_SEXT {
                self.c.local(w::LOCAL_GET, lo);
                self.c.i64_const(63);
                self.c.op(w::I64_SHR_S);
            } else {
                self.c.i64_const(0);
            }
            self.store_op(T_I64, h + 8);
            return true;
        }
        if op == O_TRUNC {
            self.mword(t.a, 0);
            if to != T_I64 {
                self.c.op(w::I32_WRAP_I64);
                self.canon(to);
            }
            self.put(i);
            return true;
        }
        let name = pl::rt128_conv(op, from, to);
        if op == O_SITOFP || op == O_UITOFP {
            self.mword(t.a, 0);
            self.mword(t.a, 1);
            let rt = ast::pick(to == T_F64, w::F64, w::F32);
            self.call_rt(name, [w::I64, w::I64], [rt]);
            self.put(i);
            return true;
        }
        let h = self.home[i as usize];
        self.c.local(w::LOCAL_GET, self.fp);
        if h != NONE && h != 0 {
            self.c.i32_const(h as i32);
            self.c.op(w::I32_ADD);
        }
        self.get(t.a);
        let ft = ast::pick(from == T_F64, w::F64, w::F32);
        self.call_rt(name, [w::I32, ft], []);
        return true;
    }

    fn int128(self: &mut Self, i: u32, t: Inst) bool {
        let op = t.op;
        let h = self.home[i as usize];
        if h == NONE {
            return true;
        }
        if op == O_MUL || op >= O_SDIV && op <= O_UREM {
            let name = pl::rt128_arith(op);
            self.c.local(w::LOCAL_GET, self.fp);
            self.c.i32_const(h as i32);
            self.c.op(w::I32_ADD);
            self.mword(t.a, 0);
            self.mword(t.a, 1);
            self.mword(t.b, 0);
            self.mword(t.b, 1);
            self.call_rt(name, [w::I32, w::I64, w::I64, w::I64, w::I64], []);
            return true;
        }
        let al = self.tmp(w::I64);
        let ah = self.tmp(w::I64);
        let bl = self.tmp(w::I64);
        let bh = self.tmp(w::I64);
        let rl = self.tmp(w::I64);
        let rh = self.tmp(w::I64);
        self.mword(t.a, 0);
        self.c.local(w::LOCAL_SET, al);
        self.mword(t.a, 1);
        self.c.local(w::LOCAL_SET, ah);
        if op != O_NEG && op != O_NOT {
            self.mword(t.b, 0);
            self.c.local(w::LOCAL_SET, bl);
            if op < O_SHL || op > O_ASHR {
                self.mword(t.b, 1);
                self.c.local(w::LOCAL_SET, bh);
            }
        }
        if op == O_ADD || op == O_SUB {
            let add = op == O_ADD;
            self.c.local(w::LOCAL_GET, al);
            self.c.local(w::LOCAL_GET, bl);
            self.c.op(ast::pick(add, w::I64_ADD, w::I64_SUB));
            self.c.local(w::LOCAL_SET, rl);
            self.c.local(w::LOCAL_GET, ah);
            self.c.local(w::LOCAL_GET, bh);
            self.c.op(ast::pick(add, w::I64_ADD, w::I64_SUB));
            if add {
                self.c.local(w::LOCAL_GET, rl);
                self.c.local(w::LOCAL_GET, al);
            } else {
                self.c.local(w::LOCAL_GET, al);
                self.c.local(w::LOCAL_GET, bl);
            }
            self.c.op(w::I64_LT_U);
            self.c.op(w::I64_EXTEND_I32_U);
            self.c.op(ast::pick(add, w::I64_ADD, w::I64_SUB));
            self.c.local(w::LOCAL_SET, rh);
        } else if op == O_AND || op == O_OR || op == O_XOR {
            let o = if op == O_AND {
                w::I64_AND
            } else if op == O_OR {
                w::I64_OR
            } else {
                w::I64_XOR
            };
            self.c.local(w::LOCAL_GET, al);
            self.c.local(w::LOCAL_GET, bl);
            self.c.op(o);
            self.c.local(w::LOCAL_SET, rl);
            self.c.local(w::LOCAL_GET, ah);
            self.c.local(w::LOCAL_GET, bh);
            self.c.op(o);
            self.c.local(w::LOCAL_SET, rh);
        } else if op == O_NOT {
            self.c.local(w::LOCAL_GET, al);
            self.c.i64_const(-1);
            self.c.op(w::I64_XOR);
            self.c.local(w::LOCAL_SET, rl);
            self.c.local(w::LOCAL_GET, ah);
            self.c.i64_const(-1);
            self.c.op(w::I64_XOR);
            self.c.local(w::LOCAL_SET, rh);
        } else if op == O_NEG {
            self.c.i64_const(0);
            self.c.local(w::LOCAL_GET, al);
            self.c.op(w::I64_SUB);
            self.c.local(w::LOCAL_SET, rl);
            self.c.i64_const(0);
            self.c.local(w::LOCAL_GET, ah);
            self.c.op(w::I64_SUB);
            self.c.local(w::LOCAL_GET, al);
            self.c.i64_const(0);
            self.c.op(w::I64_NE);
            self.c.op(w::I64_EXTEND_I32_U);
            self.c.op(w::I64_SUB);
            self.c.local(w::LOCAL_SET, rh);
        } else {
            self.shift128(op, al, ah, bl, rl, rh);
        }
        self.c.local(w::LOCAL_GET, self.fp);
        self.c.local(w::LOCAL_GET, rl);
        self.store_op(T_I64, h);
        self.c.local(w::LOCAL_GET, self.fp);
        self.c.local(w::LOCAL_GET, rh);
        self.store_op(T_I64, h + 8);
        return true;
    }

    fn shift128(self: &mut Self, op: u8, al: u32, ah: u32, n: u32, rl: u32, rh: u32) {
        let left = op == O_SHL;
        let sh_hi = ast::pick(op == O_ASHR, w::I64_SHR_S, w::I64_SHR_U);
        if left {
            self.c.local(w::LOCAL_GET, al);
            self.c.local(w::LOCAL_GET, n);
            self.c.op(w::I64_SHL);
            self.c.local(w::LOCAL_SET, rl);
            self.c.local(w::LOCAL_GET, ah);
            self.c.local(w::LOCAL_GET, n);
            self.c.op(w::I64_SHL);
            self.c.local(w::LOCAL_GET, al);
            self.c.i64_const(1);
            self.c.op(w::I64_SHR_U);
            self.c.i64_const(63);
            self.c.local(w::LOCAL_GET, n);
            self.c.op(w::I64_SUB);
            self.c.op(w::I64_SHR_U);
            self.c.op(w::I64_OR);
            self.c.local(w::LOCAL_SET, rh);
        } else {
            self.c.local(w::LOCAL_GET, al);
            self.c.local(w::LOCAL_GET, n);
            self.c.op(w::I64_SHR_U);
            self.c.local(w::LOCAL_GET, ah);
            self.c.i64_const(1);
            self.c.op(w::I64_SHL);
            self.c.i64_const(63);
            self.c.local(w::LOCAL_GET, n);
            self.c.op(w::I64_SUB);
            self.c.op(w::I64_SHL);
            self.c.op(w::I64_OR);
            self.c.local(w::LOCAL_SET, rl);
            self.c.local(w::LOCAL_GET, ah);
            self.c.local(w::LOCAL_GET, n);
            self.c.op(sh_hi);
            self.c.local(w::LOCAL_SET, rh);
        }
        self.c.local(w::LOCAL_GET, n);
        self.c.i64_const(64);
        self.c.op(w::I64_GE_U);
        self.c.op(w::IF);
        self.c.op(w::BLOCK_EMPTY);
        if left {
            self.c.local(w::LOCAL_GET, al);
            self.c.local(w::LOCAL_GET, n);
            self.c.op(w::I64_SHL);
            self.c.local(w::LOCAL_SET, rh);
            self.c.i64_const(0);
            self.c.local(w::LOCAL_SET, rl);
        } else {
            self.c.local(w::LOCAL_GET, ah);
            self.c.local(w::LOCAL_GET, n);
            self.c.op(sh_hi);
            self.c.local(w::LOCAL_SET, rl);
            if op == O_ASHR {
                self.c.local(w::LOCAL_GET, ah);
                self.c.i64_const(63);
                self.c.op(w::I64_SHR_S);
            } else {
                self.c.i64_const(0);
            }
            self.c.local(w::LOCAL_SET, rh);
        }
        self.c.op(w::END);
    }

    const fn slot_addr_of(self: &Self, v: Value, off: i32, out_off: &mut u32) bool {
        if (v & (VPARAM | VFLAG)) != 0 || !self.remat[v as usize] {
            return false;
        }
        let at = self.b().insts[v as usize];
        if at.op != O_SLOTADDR {
            return false;
        }
        let sum = self.slot_off[at.a as usize] as i64 + off as i64;
        if sum < 0 || sum > 0xFFFFFFFF {
            return false;
        }
        *out_off = sum as u32;
        return true;
    }

    fn addr_push(self: &mut Self, v: Value, off: i32) u32 {
        let mut so: u32 = 0;
        if self.slot_addr_of(v, off, &mut so) {
            self.c.local(w::LOCAL_GET, self.fp);
            return so;
        }
        self.get(v);
        if off == 0 {
            return 0;
        }
        // Wasm memarg.offset adds in 33-bit unsigned arithmetic (no mod 2^32 wrap), so only
        // fold positive offsets when `v` is not a potentially wrapped address.
        let safe = if (v & (VPARAM | VFLAG)) != 0 {
            true
        } else {
            let vt = self.b().insts[v as usize];
            !(vt.op == O_PTRADD && (vt.aux & PTR_INBOUNDS) == 0 || vt.op == O_INTTOPTR)
        };
        if off > 0 && safe {
            return off as u32;
        }
        self.c.i32_const(off);
        self.c.op(w::I32_ADD);
        return 0;
    }

    fn vload_push(self: &mut Self, t: Inst) {
        let off = t.c as i32;
        let al = if t.op == O_LOAD {
            (t.aux & 15) as u32
        } else {
            15u32
        };
        let n = type_bytes(t.ty, 4);
        let mo = self.addr_push(t.a, off);
        self.sop(ast::pick(n == 16, w::V128_LOAD, ast::pick(n == 8, 0x5Du32, 0x5C)));
        self.c.memarg(ast::pick(al < log2u(n), al, log2u(n)), mo);
    }

    fn load(self: &mut Self, i: u32, t: Inst) bool {
        let off = t.c as i32;
        if self.vreg[i as usize] {
            self.vload_push(t);
            self.put(i);
            return true;
        }
        if pl::in_mem(t.ty) {
            if self.home[i as usize] == NONE {
                return true;
            }
            let nb = type_bytes(t.ty, 4);
            let mut so: u32 = 0;
            if self.slot_addr_of(t.a, off, &mut so) && so as u64 + nb as u64 <= 0xFFFFFFFF {
                self.copy_mem(self.fp, self.home[i as usize], self.fp, so, nb);
                return true;
            }
            let a = self.tmp(w::I32);
            self.addr_into(t.a, off, a);
            self.copy_mem(self.fp, self.home[i as usize], a, 0, nb);
            return true;
        }
        self.load_push(t);
        self.put(i);
        return true;
    }

    fn load_push(self: &mut Self, t: Inst) {
        let off = t.c as i32;
        if let Some(wl) = self.par_local_piece(t.a, off) {
            self.c.local(w::LOCAL_GET, wl);
            if t.ty == T_I8 || t.ty == T_I16 {
                self.canon(t.ty);
            }
            return;
        }
        let al = if t.op == O_LOAD {
            (t.aux & 15) as u32
        } else {
            15u32
        };
        let mo = self.addr_push(t.a, off);
        self.load_al(t.ty, mo, al);
    }

    fn ext_load_push(self: &mut Self, t: Inst) bool {
        let v = t.a;
        if (v & (VPARAM | VFLAG)) != 0 || !self.lv.pfold[v as usize] || !self.lv.sunk[v as usize] {
            return false;
        }
        let x = self.b().insts[v as usize];
        if x.op != O_LOAD || x.ty != T_I8 && x.ty != T_I16 && x.ty != T_I32 {
            return false;
        }
        let sg = t.op == O_SEXT;
        if let Some(wl) = self.par_local_piece(x.a, x.c as i32) {
            self.c.local(w::LOCAL_GET, wl);
            if sg && x.ty != T_I32 {
                self.sx(x.ty);
            } else if !sg && (x.ty == T_I8 || x.ty == T_I16) {
                self.canon(x.ty);
            }
            if t.ty == T_I64 {
                self.c.op(ast::pick(sg, w::I64_EXTEND_I32_S, w::I64_EXTEND_I32_U));
            }
            return true;
        }
        let op = if t.ty == T_I64 {
            if x.ty == T_I8 {
                ast::pick(sg, w::I64_LOAD8_S, w::I64_LOAD8_U)
            } else if x.ty == T_I16 {
                ast::pick(sg, w::I64_LOAD16_S, w::I64_LOAD16_U)
            } else {
                ast::pick(sg, w::I64_LOAD32_S, w::I64_LOAD32_U)
            }
        } else if sg && x.ty == T_I8 {
            w::I32_LOAD8_S
        } else if sg && x.ty == T_I16 {
            w::I32_LOAD16_S
        } else {
            return false;
        };
        let off = x.c as i32;
        let al = (x.aux & 15) as u32;
        let mo = self.addr_push(x.a, off);
        let nat = log2u(type_bytes(x.ty, 4));
        self.c.op(op);
        self.c.memarg(ast::pick(al < nat, al, nat), mo);
        return true;
    }

    fn addr_into(self: &mut Self, v: Value, off: i32, a: u32) {
        let mut so: u32 = 0;
        if self.slot_addr_of(v, off, &mut so) {
            self.c.local(w::LOCAL_GET, self.fp);
            if so != 0 {
                self.c.i32_const(so as i32);
                self.c.op(w::I32_ADD);
            }
            self.c.local(w::LOCAL_SET, a);
            return;
        }
        self.get(v);
        if off != 0 {
            self.c.i32_const(off);
            self.c.op(w::I32_ADD);
        }
        self.c.local(w::LOCAL_SET, a);
    }

    const fn is_canon_narrow(self: &Self, v: Value, vt: u8) bool {
        if (v & VFLAG) != 0 {
            return true;
        }
        if (v & VPARAM) != 0 || v == VNONE {
            return false;
        }
        let x = self.b().insts[v as usize];
        let op = x.op;
        if op == O_ICONST {
            return (x.a & ~narrow_mask(vt)) == 0;
        }
        return op == O_ICMP || op == O_FCMP || op == O_LOAD || op == O_ALOAD || op == O_TRUNC || op == O_ZEXT || op == O_SEXT || op == O_ADD || op == O_SUB || op == O_MUL || op == O_SHL || op == O_NEG || op == O_NOT || op == O_SDIV || op == O_SREM || op == O_ASHR || op >= O_CLZ && op <= O_POPCNT || op == O_BSWAP;
    }

    pub(module) fn store(self: &mut Self, t: Inst) bool {
        let off = t.c as i32;
        let vt = self.vt(t.b);
        if self.res_local_n != 0 && t.op == O_STORE {
            let b = self.b();
            let rval = VPARAM | b.blocks[0].param_start + b.pool[b.sig as usize];
            if t.a == rval && off >= 0 {
                let uoff = off as u32;
                if self.me.ret.kind == wa::P_DIRECT {
                    if uoff == 0 {
                        self.get(t.b);
                        if (vt == T_I8 || vt == T_I16) && !self.is_canon_narrow(t.b, vt) {
                            self.canon(vt);
                        }
                        self.c.local(w::LOCAL_SET, self.res_local[0]);
                        return true;
                    }
                } else {
                    let vsz = type_bytes(vt, 4);
                    for q in 0..self.res_local_n as usize {
                        let mty = self.me.mret_ty[q];
                        let moff = self.me.mret_off[q];
                        let msz = type_bytes(mty, 4);
                        if uoff == moff && vsz == msz && wa::wtype(vt) == wa::wtype(mty) {
                            self.get(t.b);
                            if (vt == T_I8 || vt == T_I16) && !self.is_canon_narrow(t.b, vt) {
                                self.canon(vt);
                            }
                            self.c.local(w::LOCAL_SET, self.res_local[q]);
                            self.res_local_dirty[q] = ((1u32 << msz) - 1) as u8;
                            return true;
                        }
                        if !is_float(vt) && !pl::in_mem(vt) && !is_float(mty) && uoff >= moff && uoff + vsz <= moff + msz && vsz < msz && (mty == T_I64 || mty == T_I32) {
                            let sh = (uoff - moff) * 8;
                            let rl = self.res_local[q];
                            let single_blk = b.blocks.len() == 1;
                            let bbits = ((1u32 << vsz) - 1 << uoff - moff) as u8;
                            let first_w = single_blk && self.res_local_dirty[q] == 0;
                            let disj_w = single_blk && (self.res_local_dirty[q] & bbits) == 0;
                            if single_blk {
                                self.res_local_dirty[q] |= bbits;
                            }
                            if mty == T_I64 {
                                if !first_w {
                                    self.c.local(w::LOCAL_GET, rl);
                                    if !disj_w {
                                        let mask = (~((1u64 << (vsz * 8) as u64) - 1 << sh as u64)) as i64;
                                        self.c.i64_const(mask);
                                        self.c.op(w::I64_AND);
                                    }
                                }
                                self.get(t.b);
                                if vt == T_I8 || vt == T_I16 {
                                    self.canon(vt);
                                }
                                self.c.op(w::I64_EXTEND_I32_U);
                                if sh != 0 {
                                    self.c.i64_const(sh);
                                    self.c.op(w::I64_SHL);
                                }
                                if !first_w {
                                    self.c.op(w::I64_OR);
                                }
                                self.c.local(w::LOCAL_SET, rl);
                                return true;
                            }
                            if !first_w {
                                self.c.local(w::LOCAL_GET, rl);
                                if !disj_w {
                                    let mask = (~((1u32 << vsz * 8) - 1 << sh)) as i32;
                                    self.c.i32_const(mask);
                                    self.c.op(w::I32_AND);
                                }
                            }
                            self.get(t.b);
                            if vt == T_I8 || vt == T_I16 {
                                self.canon(vt);
                            }
                            if sh != 0 {
                                self.c.i32_const(sh as i32);
                                self.c.op(w::I32_SHL);
                            }
                            if !first_w {
                                self.c.op(w::I32_OR);
                            }
                            self.c.local(w::LOCAL_SET, rl);
                            return true;
                        }
                    }
                }
            }
        }
        let al = if t.op == O_STORE {
            (t.aux & 15) as u32
        } else {
            15u32
        };
        if self.mem_v(t.b) {
            let nb = type_bytes(vt, 4);
            let h = self.mhome(t.b);
            let mut so: u32 = 0;
            if self.slot_addr_of(t.a, off, &mut so) && so as u64 + nb as u64 <= 0xFFFFFFFF {
                self.copy_mem(self.fp, so, self.fp, h, nb);
                return true;
            }
            let a = self.tmp(w::I32);
            self.addr_into(t.a, off, a);
            self.copy_mem(a, 0, self.fp, h, nb);
            return true;
        }
        let o = self.addr_push(t.a, off);
        if is_vec(vt) {
            let n = type_bytes(vt, 4);
            self.get(t.b);
            self.sop(ast::pick(n == 16, w::V128_STORE, ast::pick(n == 8, 0x5Bu32, 0x5A)));
            self.c.memarg(ast::pick(al < log2u(n), al, log2u(n)), o);
            if n != 16 {
                self.c.byte(0);
            }
            return true;
        }
        self.get(t.b);
        self.store_al(vt, o, al);
        return true;
    }

    fn atomic_load(self: &mut Self, i: u32, t: Inst) bool {
        let (sub, al) = if t.ty == T_I8 {
            (w::I32_ATOMIC_LOAD8_U, 0u32)
        } else if t.ty == T_I16 {
            (w::I32_ATOMIC_LOAD16_U, 1u32)
        } else if t.ty == T_I32 || t.ty == T_PTR {
            (w::I32_ATOMIC_LOAD, 2u32)
        } else if t.ty == T_I64 {
            (w::I64_ATOMIC_LOAD, 3u32)
        } else {
            return self.refuse("unsupported atomic load type on wasm32");
        };
        let mo = self.addr_push(t.a, t.c as i32);
        self.c.atomic(sub);
        self.c.memarg(al, mo);
        self.put(i);
        return true;
    }

    fn atomic_store(self: &mut Self, t: Inst) bool {
        let vt = self.vt(t.b);
        let (sub, al) = if vt == T_I8 {
            (w::I32_ATOMIC_STORE8, 0u32)
        } else if vt == T_I16 {
            (w::I32_ATOMIC_STORE16, 1u32)
        } else if vt == T_I32 || vt == T_PTR {
            (w::I32_ATOMIC_STORE, 2u32)
        } else if vt == T_I64 {
            (w::I64_ATOMIC_STORE, 3u32)
        } else {
            return self.refuse("unsupported atomic store type on wasm32");
        };
        let mo = self.addr_push(t.a, t.c as i32);
        self.get(t.b);
        self.c.atomic(sub);
        self.c.memarg(al, mo);
        return true;
    }

    fn atomic(self: &mut Self, i: u32, t: Inst) bool {
        let ty = if t.op == O_ACAS {
            self.vt(t.b)
        } else {
            t.ty
        };
        let wide = ty == T_I64;
        let wt = ast::pick(wide, w::I64, w::I32);
        let off = if t.op == O_ARMW {
            t.c as i32
        } else {
            0
        };
        let used = self.lv.uses[i as usize] != 0;
        if self.atomics {
            let (delta, al) = if ty == T_I8 {
                (2u32, 0u32)
            } else if ty == T_I16 {
                (3u32, 1u32)
            } else if ty == T_I32 || ty == T_PTR {
                (0u32, 2u32)
            } else if ty == T_I64 {
                (1u32, 3u32)
            } else {
                return self.refuse("unsupported atomic operation type on wasm32");
            };
            if t.op == O_ACAS {
                let mo = self.addr_push(t.a, 0);
                let exp = if used {
                    let e = self.tmp(wt);
                    self.get(t.b);
                    if ty == T_I8 || ty == T_I16 {
                        self.canon(ty);
                    }
                    self.c.local(w::LOCAL_TEE, e);
                    e
                } else {
                    self.get(t.b);
                    NONE
                };
                self.get(t.c);
                self.c.atomic(w::I32_ATOMIC_RMW_CMPXCHG + delta);
                self.c.memarg(al, mo);
                if used {
                    self.c.local(w::LOCAL_GET, exp);
                    self.c.op(ast::pick(wide, w::I64_EQ, w::I32_EQ));
                    self.put(i);
                } else {
                    self.c.op(w::DROP);
                }
                return true;
            }
            let r = t.aux >> 4;
            let base = if r == RMW_ADD {
                w::I32_ATOMIC_RMW_ADD
            } else if r == RMW_SUB {
                w::I32_ATOMIC_RMW_SUB
            } else if r == RMW_AND {
                w::I32_ATOMIC_RMW_AND
            } else if r == RMW_OR {
                w::I32_ATOMIC_RMW_OR
            } else if r == RMW_XOR {
                w::I32_ATOMIC_RMW_XOR
            } else {
                w::I32_ATOMIC_RMW_XCHG
            };
            let mo = self.addr_push(t.a, off);
            self.get(t.b);
            self.c.atomic(base + delta);
            self.c.memarg(al, mo);
            if used {
                self.put(i);
            } else {
                self.c.op(w::DROP);
            }
            return true;
        }
        let a = self.tmp(w::I32);
        self.addr_into(t.a, off, a);
        if t.op == O_ACAS {
            self.c.local(w::LOCAL_GET, a);
            self.load_op(ty, 0);
            self.get(t.b);
            self.c.op(ast::pick(wide, w::I64_EQ, w::I32_EQ));
            let hit = if used {
                let h = self.tmp(w::I32);
                self.c.local(w::LOCAL_TEE, h);
                h
            } else {
                NONE
            };
            self.c.op(w::IF);
            self.c.op(w::BLOCK_EMPTY);
            self.c.local(w::LOCAL_GET, a);
            self.get(t.c);
            self.store_op(ty, 0);
            self.c.op(w::END);
            if used {
                self.c.local(w::LOCAL_GET, hit);
                self.put(i);
            }
            return true;
        }
        let r = t.aux >> 4;
        if r == RMW_XCHG && !used {
            self.c.local(w::LOCAL_GET, a);
            self.get(t.b);
            self.store_op(ty, 0);
            return true;
        }
        let old = self.tmp(wt);
        self.c.local(w::LOCAL_GET, a);
        self.load_op(ty, 0);
        self.c.local(w::LOCAL_SET, old);
        self.c.local(w::LOCAL_GET, a);
        if r == RMW_XCHG {
            self.get(t.b);
        } else {
            self.c.local(w::LOCAL_GET, old);
            self.get(t.b);
            let o = if r == RMW_ADD {
                w::I32_ADD
            } else if r == RMW_SUB {
                w::I32_SUB
            } else if r == RMW_AND {
                w::I32_AND
            } else if r == RMW_OR {
                w::I32_OR
            } else {
                w::I32_XOR
            };
            self.c.op(
                if wide {
                    o + (w::I64_ADD - w::I32_ADD)
                } else {
                    o
                },
            );
        }
        self.store_op(ty, 0);
        if used {
            self.c.local(w::LOCAL_GET, old);
            self.put(i);
        }
        return true;
    }

    fn select_op(self: &mut Self, i: u32, t: Inst) bool {
        if self.simd && vfit(t.ty) {
            self.vpre(i);
            self.vget(t.b);
            self.vget(t.c);
            self.get_cond(t.a, false, true);
            self.c.op(w::SELECT);
            self.vpost(i);
            return true;
        }
        if pl::in_mem(t.ty) {
            let d = self.home[i as usize];
            if d == NONE {
                return true;
            }
            let n = type_bytes(t.ty, 4);
            let hb = self.mhome(t.b);
            let hc = self.mhome(t.c);
            self.get(t.a);
            self.c.op(w::IF);
            self.c.op(w::BLOCK_EMPTY);
            if d != hb {
                self.copy_mem(self.fp, d, self.fp, hb, n);
            }
            self.c.op(w::ELSE);
            if d != hc {
                self.copy_mem(self.fp, d, self.fp, hc, n);
            }
            self.c.op(w::END);
            return true;
        }
        self.select_push(t);
        self.put(i);
        return true;
    }

    const fn minus_or_bit(self: &Self, t: Inst) bool {
        let b = self.b();
        let mut z: u64 = 0;
        if t.ty != T_I32 || !self.const_of(t.b, &mut z) || z as u32 != 0xFFFFFFFF || (t.a & (VPARAM | VFLAG)) != 0 || (t.c & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let mut x = b.insts[t.c as usize];
        if x.op == O_ZEXT && (x.a & (VPARAM | VFLAG)) == 0 {
            x = b.insts[x.a as usize];
        }
        let c = b.insts[t.a as usize];
        if c.op != O_ICMP || x.op != O_ICMP {
            return false;
        }
        let other = if c.aux == C_SLT {
            C_SGT
        } else if c.aux == C_SGT {
            C_SLT
        } else if c.aux == C_ULT {
            C_UGT
        } else if c.aux == C_UGT {
            C_ULT
        } else {
            return false;
        };
        return x.a == c.a && x.b == c.b && x.aux == other || x.a == c.b && x.b == c.a && x.aux == c.aux;
    }

    fn select_push(self: &mut Self, t: Inst) {
        let s = self.inc_fold(t);
        if s != 0 {
            self.get(ast::pick(s == 1, t.c, t.b));
            self.get_cond(t.a, s == 2, false);
            if t.ty == T_I64 {
                self.c.op(w::I64_EXTEND_I32_U);
                self.c.op(w::I64_ADD);
            } else {
                self.c.op(w::I32_ADD);
            }
            return;
        }
        if self.minus_or_bit(t) {
            self.get(t.c);
            self.get_cond(t.a, false, false);
            self.c.op(w::I32_SUB);
            return;
        }
        let a = t.a;
        let swap = (a & (VPARAM | VFLAG)) == 0 && self.lv.pfold[a as usize] && self.b().insts[a as usize].op == O_ICMP && self.is_remat(
            t.b,
        ) && !self.is_remat(t.c);
        self.get(ast::pick(swap, t.c, t.b));
        self.get(ast::pick(swap, t.b, t.c));
        self.get_cond(a, swap, true);
        self.c.op(w::SELECT);
    }

    pub(module) const fn inc_fold(self: &Self, t: Inst) u8 {
        let s = lv::inc_side(self.b(), t);
        return ast::pick(s != 0 && self.lv.pfold[ast::pick(s == 1, t.b, t.c) as usize], s, 0);
    }

    const fn is_remat(self: &Self, v: Value) bool {
        return (v & (VPARAM | VFLAG)) == 0 && self.remat[v as usize];
    }

    fn va_arg(self: &mut Self, i: u32, t: Inst) bool {
        let ty = t.ty;
        let (sz, al) = if ty == T_I128 {
            (16u32, 16u32)
        } else {
            (type_bytes(ty, 4).max(4), type_align(ty, 4).max(4))
        };
        let la = self.tmp(w::I32);
        let pa = self.tmp(w::I32);
        self.get(t.a);
        self.c.local(w::LOCAL_TEE, la);
        self.load_op(T_PTR, 0);
        if al > 4 {
            self.c.i32_const((al - 1) as i32);
            self.c.op(w::I32_ADD);
            self.c.i32_const(-(al as i32));
            self.c.op(w::I32_AND);
        }
        self.c.local(w::LOCAL_SET, pa);
        if pl::in_mem(ty) {
            if self.home[i as usize] != NONE {
                self.copy_mem(self.fp, self.home[i as usize], pa, 0, sz);
            }
        } else {
            self.c.local(w::LOCAL_GET, pa);
            self.load_op(ty, 0);
            self.put(i);
        }
        self.c.local(w::LOCAL_GET, la);
        self.c.local(w::LOCAL_GET, pa);
        self.c.i32_const(sz as i32);
        self.c.op(w::I32_ADD);
        self.store_op(T_PTR, 0);
        return true;
    }
}
const fn peel_ptr(b: &Body, v: Value) (Value, i64) {
    let mut x = v;
    let mut off: i64 = 0;
    for _ in 0..8 {
        if x == VNONE || (x & (VPARAM | VFLAG)) != 0 {
            break;
        }
        let t = b.insts[x as usize];
        if t.op != O_PTRADD || t.b != VNONE {
            break;
        }
        off += t.c as i32;
        x = t.a;
    }
    return (x, off);
}

const fn same_ret_type(b: &Body, a: u32, c: u32) bool {
    if a == c {
        return true;
    }
    if (a & AGG) == 0 || (c & AGG) == 0 {
        return false;
    }
    let la = (a & ~AGG) as usize;
    let lc = (c & ~AGG) as usize;
    if b.pool[la] != b.pool[lc] || b.pool[la + 1] != b.pool[lc + 1] || b.pool[la + 2] != b.pool[lc + 2] {
        return false;
    }
    let nl = b.pool[la + 2] as usize;
    for q in 0..nl {
        if b.pool[la + 3 + 2 * q] != b.pool[lc + 3 + 2 * q] || b.pool[la + 4 + 2 * q] != b.pool[lc + 4 + 2 * q] {
            return false;
        }
    }
    return true;
}

// Classify tail-return calls: 0 = not tail, 1 = directly followed by `O_RET` (or `sret` alias),
// 2 = followed only by a copy from a staging result slot to caller's `sret` and `O_RET`.
fn tail_call_kind(b: &Body, blk: Block, i: u32, t: Inst) u8 {
    if blk.len < 2 {
        return 0;
    }
    let ti = blk.start + blk.len - 1;
    if i >= ti {
        return 0;
    }
    let r = b.insts[ti as usize];
    if r.op != O_RET {
        return 0;
    }
    let np = b.pool[t.b as usize];
    let rt = b.pool[t.b as usize + 2];
    let mrt = b.pool[b.sig as usize + 2];
    if i + 1 == ti {
        if r.a == i && t.ty != T_NONE || r.a == VNONE && t.ty == T_NONE && (rt & AGG) == 0 && mrt == T_NONE as u32 {
            return 1;
        }
        if r.a == VNONE && t.ty == T_NONE && (rt & AGG) != 0 && same_ret_type(b, rt, mrt) {
            let own = VPARAM | b.blocks[0].param_start + b.pool[b.sig as usize];
            let (base, off) = peel_ptr(b, b.pool[(t.c + np) as usize]);
            if base == own && off == 0 {
                return 1;
            }
        }
        return 0;
    }
    if r.a != VNONE || t.ty != T_NONE || (rt & AGG) == 0 || !same_ret_type(b, rt, mrt) {
        return 0;
    }
    let own = VPARAM | b.blocks[0].param_start + b.pool[b.sig as usize];
    let (dbase, doff) = peel_ptr(b, b.pool[(t.c + np) as usize]);
    if dbase == VNONE || (dbase & (VPARAM | VFLAG)) != 0 || b.insts[dbase as usize].op != O_SLOTADDR || doff != 0 {
        return 0;
    }
    let sl = b.insts[dbase as usize].a;
    for k in 0..np {
        if slot_of(b, b.pool[(t.c + k) as usize]) == sl {
            return 0;
        }
    }
    let l = (rt & ~AGG) as usize;
    let size = b.pool[l];
    let nleaf = b.pool[l + 2];
    let mut copied_all = false;
    let mut cov: u64 = 0;
    let mut lds = Vector::<(u32, u32, u32)>::new();
    for j in i + 1..ti {
        let u = b.insts[j as usize];
        if u.op == O_ICONST || u.op == O_PTRADD || u.op == O_SLOTADDR {
            continue;
        }
        if u.op == O_MEMCPY {
            let (da, do1) = peel_ptr(b, u.a);
            let (sa, so1) = peel_ptr(b, u.b);
            let cb = const_bits(b, u.c);
            if da == own && do1 == 0 && (sa & (VPARAM | VFLAG)) == 0 && b.insts[sa as usize].op == O_SLOTADDR && b.insts[sa as usize].a == sl && so1 == 0 && cb.is_some() && cb.unwrap() == size as u64 {
                copied_all = true;
                continue;
            }
            return 0;
        }
        if u.op == O_LOAD {
            let (lb, lo) = peel_ptr(b, u.a);
            let off = lo + u.c as i32;
            let nb = type_bytes(u.ty, 4);
            if (lb & (VPARAM | VFLAG)) != 0 || b.insts[lb as usize].op != O_SLOTADDR || b.insts[lb as usize].a != sl || off < 0 || off + nb as i64 > size as i64 {
                return 0;
            }
            lds.push((j, off as u32, nb));
            continue;
        }
        if u.op == O_STORE {
            let (sb, so) = peel_ptr(b, u.a);
            let off = so + u.c as i32;
            if sb != own || off < 0 {
                return 0;
            }
            let nb = type_bytes(b.type_of(u.b), 4);
            let mut found = false;
            for q in 0..lds.len() {
                if lds[q].0 == u.b && lds[q].1 == off as u32 && lds[q].2 == nb {
                    found = true;
                    break;
                }
            }
            if !found {
                return 0;
            }
            if size <= 64 {
                for q in 0..nb {
                    cov |= 1u64 << (off as u32 + q) as u64;
                }
            }
            continue;
        }
        return 0;
    }
    if copied_all {
        return 2;
    }
    if size == 0 || size > 64 {
        return 0;
    }
    if nleaf != 0 {
        for q in 0..nleaf as usize {
            let loff = b.pool[l + 3 + 2 * q];
            let lb = type_bytes(b.pool[l + 4 + 2 * q] as u8, 4);
            for k in 0..lb {
                if (cov >> (loff + k) as u64 & 1) == 0 {
                    return 0;
                }
            }
        }
        return 2;
    }
    for k in 0..size {
        if (cov >> k as u64 & 1) == 0 {
            return 0;
        }
    }
    return 2;
}

const fn wasm_derived(d: &Vector<bool>, ni: usize, v: Value) bool {
    if v == VNONE || (v & VFLAG) != 0 {
        return false;
    }
    if (v & VPARAM) != 0 {
        return d[ni + (v & ~VPARAM) as usize];
    }
    return d[v as usize];
}

extend Gen {
    // Like `lver::frame_escapes`, excluding tail-call aggregate arguments loaded before `epilogue()` and
    // staging return slots forwarded directly to caller's `sret` (`tail_call_kind == 2`).
    pub(module) fn wasm_frame_escapes(self: &Self) bool {
        let pk = self.p();
        let b = self.b();
        if b.slots.len() == 0 {
            return false;
        }
        let ni = b.insts.len();
        let mut d = Vector::<bool>::new();
        d.resize_default(ni + b.params.len());
        let mut uses_ = Vector::<Value>::new();
        let mut edges = Vector::<u32>::new();
        for round in 0..9u32 {
            if round == 8 {
                return true;
            }
            let mut changed = false;
            for k in 0..b.blocks.len() {
                let bk = b.blocks[k];
                for i in bk.start..bk.start + bk.len {
                    let t = b.insts[i as usize];
                    let der = t.op == O_SLOTADDR || t.op == O_PTRADD && wasm_derived(&d, ni, t.a) || t.op == O_SELECT && (wasm_derived(
                        &d,
                        ni,
                        t.b,
                    ) || wasm_derived(&d, ni, t.c));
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
                        if wasm_derived(&d, ni, b.edge_arg(edges[e], q)) && !d[p] {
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
        let mut csg = wa::WSig::new();
        for k in 0..b.blocks.len() {
            let bk = b.blocks[k];
            let end = b.insts[(bk.start + bk.len - 1) as usize].op;
            if end == O_PANIC || end == O_UNREACHABLE {
                continue;
            }
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op == O_PTRADD || t.op == O_SELECT || t.op == O_ICMP || t.op == O_LOAD || t.op == O_JMP || t.op == O_BR || t.op == O_SWITCH {
                    continue;
                }
                if t.op == O_STORE && wasm_derived(&d, ni, t.b) || (t.op == O_MEMCPY || t.op == O_MEMSET) && wasm_derived(
                    &d,
                    ni,
                    t.c,
                ) {
                    return true;
                }
                if t.op == O_STORE || t.op == O_MEMCPY || t.op == O_MEMSET {
                    continue;
                }
                if t.op == O_CALL || t.op == O_CALLIND {
                    if t.op == O_CALL && self.wasm_atomic_builtin(t) != 0 {
                        continue;
                    }
                    let tpl = if t.op == O_CALL {
                        self.intrinsic(t.a)
                    } else {
                        ""
                    };
                    let tck = if b.tail_call && tpl.len() == 0 {
                        tail_call_kind(b, bk, i, t)
                    } else {
                        0u8
                    };
                    if tck != 0 {
                        let mv = t.op == O_CALL && self.is_mv(b.syms[t.a as usize] as usize);
                        wa::classify_mv(b, t.b, self.vregs, mv, &mut csg);
                        if t.op == O_CALLIND && wasm_derived(&d, ni, t.a) {
                            return true;
                        }
                        let np = b.pool[t.b as usize];
                        for q in 0..np {
                            let v = b.pool[(t.c + q) as usize];
                            if wasm_derived(&d, ni, v) {
                                if q >= csg.nfixed {
                                    return true;
                                }
                                let pa = csg.params[q as usize];
                                let pt = b.pool[(t.b + 3 + q) as usize];
                                if !((pt & AGG) != 0 && (pa.kind == wa::P_SKIP || pa.kind == wa::P_DIRECT || pa.kind == wa::P_I128 || pa.kind == wa::P_MULTI)) {
                                    return true;
                                }
                            }
                        }
                        continue;
                    }
                    if t.op == O_CALL {
                        let esc = pk.syms[b.syms[t.a as usize] as usize].esc;
                        for q in 0..t.aux as u32 {
                            let v = b.pool[(t.c + q) as usize];
                            if wasm_derived(&d, ni, v) && (q >= 64 || (esc & 1u64 << q as u64) != 0) {
                                return true;
                            }
                        }
                        continue;
                    }
                }
                lver::uses(b, t, &mut uses_);
                for u in 0..uses_.len() {
                    if wasm_derived(&d, ni, uses_[u]) {
                        return true;
                    }
                }
            }
        }
        return false;
    }

    pub(module) const fn intrinsic(self: &Self, s: u32) str<'static> {
        return self.itpl[s as usize];
    }

    pub(module) const fn const_of(self: &Self, v: Value, out: &mut u64) bool {
        return lv::const_of(self.b(), v, out);
    }

    fn intrinsic_call(self: &mut Self, t: Inst, tpl: str) bool {
        let b = self.b();
        let np = b.pool[t.b as usize];
        let mut imm = Vector::<i64>::with_capacity(np as usize);
        let mut known = Vector::<bool>::with_capacity(np as usize);
        for k in 0..np {
            let mut u: u64 = 0;
            known.push(self.const_of(b.pool[(t.c + k) as usize], &mut u));
            imm.push(u as i64);
        }
        let mut text = String::new();
        if !intrin::expand(tpl, imm[0..imm.len()], known[0..known.len()], &mut text) {
            return self.refuse("an intrinsic's immediate argument of no constant value");
        }
        let mut lines = Vector::<str>::new();
        let mut it = text.as_str().split("\n");
        loop {
            switch it.next() {
                Some(l) => lines.push(l),
                None => {
                    break;
                },
            }
        }
        let mut args = Vector::<u32>::new();
        for k in 0..np {
            if reads_arg(tpl, k) {
                args.push(k);
            }
        }
        let mut lead: usize = 0;
        while lead < lines.len() && lead < args.len() && lines[lead] == format("local.get {}", args[lead]).as_str() {
            lead += 1;
        }
        let mut rest = false;
        for q in lead..lines.len() {
            rest = rest || lines[q].starts_with("local.");
        }
        let mut body = String::new();
        if lead == args.len() && !rest {
            let mut has_ctl = false;
            for q in lead..lines.len() {
                has_ctl = has_ctl || wasm_ctl_or_local(lines[q]);
                body.push_str(lines[q]);
                body.push_byte(b'\n');
            }
            self.obj().simd = true;
            return self.asm_text_opt(&body, has_ctl);
        }
        let mut tmps = Vector::<u32>::new();
        fill(&mut tmps, np as usize, NONE);
        for q in 0..args.len() {
            let k = args[q];
            let pa = self.cs.params[k as usize];
            tmps[k as usize] = self.tmp(
                if pa.kind == wa::P_V128 {
                    w::V128
                } else {
                    wa::wtype(pa.ty)
                },
            );
        }
        let mut q = args.len();
        while q > 0 {
            q -= 1;
            self.c.local(w::LOCAL_SET, tmps[args[q] as usize]);
        }
        let mut has_ctl = false;
        for q in 0..lines.len() {
            let l = lines[q];
            if !l.starts_with("local.get ") {
                has_ctl = has_ctl || wasm_ctl_or_local(l);
            }
        }
        self.obj().simd = true;
        if !has_ctl {
            for q in 0..lines.len() {
                let l = lines[q];
                if l.starts_with("local.get ") {
                    let n = l.slice(10, l.len()).parse_i64().unwrap_or(-1);
                    assert(
                        n >= 0 && n < np as i64 && tmps[n as usize] != NONE,
                        "wasm: an intrinsic reads its arguments alone",
                    );
                    self.c.local(w::LOCAL_GET, tmps[n as usize]);
                } else if l.trim().len() != 0 {
                    if !self.asm_text_opt(l, false) {
                        return false;
                    }
                }
            }
            return true;
        }
        for q in 0..lines.len() {
            let l = lines[q];
            if l.starts_with("local.get ") {
                let n = l.slice(10, l.len()).parse_i64().unwrap_or(-1);
                assert(
                    n >= 0 && n < np as i64 && tmps[n as usize] != NONE,
                    "wasm: an intrinsic reads its arguments alone",
                );
                body.format_into("local.get {}\n", tmps[n as usize]);
            } else {
                body.push_str(l);
                body.push_byte(b'\n');
            }
        }
        return self.asm_text(&body);
    }

    // Recognize direct calls to Wasm atomic primitives (`sc_wasm_wait32`, `sc_wasm_notify`, `sc_wasm_fence`)
    // when `+atomics` is enabled so they lower inline without a call or spurious symbol import.
    pub(module) const fn wasm_atomic_builtin(self: &Self, t: Inst) u8 {
        if !self.atomics || t.op != O_CALL || t.b == NONE {
            return 0;
        }
        let b = self.b();
        let ps = b.syms[t.a as usize];
        let y = self.p().syms[ps as usize];
        if y.kind != SK_FUNC || self.p().defines(ps) {
            return 0;
        }
        let nm0 = self.p().spell(y.name);
        let nm = if nm0.starts_with("__sc_x_") {
            nm0.slice(7, nm0.len())
        } else {
            nm0
        };
        let sig = t.b as usize;
        let np = b.pool[sig];
        let nf = b.pool[sig + 1];
        if (nf & SIG_VARIADIC) != 0 || (nf & ~SIG_FLAGS) != np {
            return 0;
        }
        let rt = b.pool[sig + 2];
        if nm == "sc_wasm_wait32" {
            if np == 3 && rt == T_I32 as u32 {
                let p0 = b.pool[sig + 3];
                let p1 = b.pool[sig + 4];
                let p2 = b.pool[sig + 5];
                if (p0 == T_PTR as u32 || p0 == T_I32 as u32) && p1 == T_I32 as u32 && p2 == T_I64 as u32 {
                    return 1;
                }
            }
            return 0;
        }
        if nm == "sc_wasm_notify" {
            if np == 2 && rt == T_I32 as u32 {
                let p0 = b.pool[sig + 3];
                let p1 = b.pool[sig + 4];
                if (p0 == T_PTR as u32 || p0 == T_I32 as u32) && p1 == T_I32 as u32 {
                    return 2;
                }
            }
            return 0;
        }
        if nm == "sc_wasm_fence" {
            if np == 0 && rt == T_NONE as u32 {
                return 3;
            }
            return 0;
        }
        return 0;
    }

    // Emit `atomic.fence 0` unless redundant within the current basic block:
    // every Wasm `*.atomic.*` op is sequentially consistent (`seq_cst`), so fences adjacent to RMW/CAS/wait/notify,
    // acquire fences immediately after atomic loads, release fences immediately before atomic stores,
    // fences strictly between two atomic ops, relaxed fences, and back-to-back fences can be elided safely.
    fn emit_fence(self: &mut Self, i: u32, mo: u16) {
        if !self.atomics || mo == MO_RELAXED {
            return;
        }
        if self.fence_active || self.redundant_fence(i, mo) {
            return;
        }
        self.c.atomic(w::ATOMIC_FENCE);
        self.c.byte(0);
        self.fence_active = true;
    }

    const fn redundant_fence(self: &Self, i: u32, mo: u16) bool {
        let b = self.b();
        let blk = b.blocks[self.lv.def_blk[i as usize] as usize];
        let mut prev_load = false;
        let mut prev_store = false;
        let mut prev_rmw = false;
        let mut j = i;
        while j > blk.start {
            j -= 1;
            let tj = b.insts[j as usize];
            if !wasm_is_mem_or_sync(tj.op) {
                continue;
            }
            let bi = self.wasm_atomic_builtin(tj);
            if tj.op == O_FENCE || bi == 3 {
                continue;
            }
            if tj.op == O_ALOAD {
                prev_load = true;
            } else if tj.op == O_ASTORE {
                prev_store = true;
            } else if tj.op == O_ARMW || tj.op == O_ACAS || bi == 1 || bi == 2 {
                prev_rmw = true;
            }
            break;
        }
        let mut next_load = false;
        let mut next_store = false;
        let mut next_rmw = false;
        let end = blk.start + blk.len - 1;
        let mut k = i + 1;
        while k < end {
            let tk = b.insts[k as usize];
            k += 1;
            if !wasm_is_mem_or_sync(tk.op) {
                continue;
            }
            let bi = self.wasm_atomic_builtin(tk);
            if tk.op == O_FENCE || bi == 3 {
                continue;
            }
            if tk.op == O_ALOAD {
                next_load = true;
            } else if tk.op == O_ASTORE {
                next_store = true;
            } else if tk.op == O_ARMW || tk.op == O_ACAS || bi == 1 || bi == 2 {
                next_rmw = true;
            }
            break;
        }
        if prev_rmw || next_rmw {
            return true;
        }
        if mo == MO_ACQUIRE && prev_load {
            return true;
        }
        if mo == MO_RELEASE && next_store {
            return true;
        }
        return (prev_load || prev_store) && (next_load || next_store);
    }

    // Lower a direct (`O_CALL`), indirect (`O_CALLIND`), or inline-intrinsic call under `wasmabi`:
    // stages by-ref and variadic arguments onto the shadow stack, validates `@tail_call` eligibility
    // for `return_call`/`return_call_indirect`, marshals fixed arguments, and stores scalar/multi-value results.
    fn call(self: &mut Self, i: u32, t: Inst) bool {
        let at_bi = self.wasm_atomic_builtin(t);
        if at_bi != 0 {
            let b = self.b();
            if at_bi == 1 {
                self.get(b.pool[t.c as usize]);
                self.get(b.pool[(t.c + 1) as usize]);
                self.get(b.pool[(t.c + 2) as usize]);
                self.c.atomic(w::MEMORY_ATOMIC_WAIT32);
                self.c.memarg(2, 0);
                self.put(i);
            } else if at_bi == 2 {
                self.get(b.pool[t.c as usize]);
                self.get(b.pool[(t.c + 1) as usize]);
                self.c.atomic(w::MEMORY_ATOMIC_NOTIFY);
                self.c.memarg(2, 0);
                self.put(i);
            } else {
                self.emit_fence(i, MO_SEQ_CST);
            }
            return true;
        }
        let b = self.b();
        let sig = t.b;
        let tpl = if t.op == O_CALL {
            self.intrinsic(t.a)
        } else {
            ""
        };
        // Classify callee signature and stage by-ref copies plus variadic argument buffer in the shadow frame.
        let mv = t.op == O_CALL && tpl.len() == 0 && self.is_mv(b.syms[t.a as usize] as usize);
        wa::classify_mv(b, sig, ast::pick(tpl.len() != 0, 16u32, self.vregs), mv, &mut self.cs);
        if self.cs.ret.kind == wa::P_MULTI && self.cs.mret_n > 1 {
            self.obj().multivalue = true;
        }
        let np = b.pool[sig as usize];
        let rt = b.pool[sig as usize + 2];
        let mut at: u32 = 0;
        let mut refs = Vector::<u32>::new();
        fill(&mut refs, np as usize, NONE);
        for k in 0..ast::pick(self.cs.variadic, np, self.cs.nfixed) {
            let pa = self.cs.params[k as usize];
            let pt = b.pool[(sig + 3 + k) as usize];
            if pa.kind == wa::P_REF && (pt & AGG) == 0 {
                at = at + 15 & ~15u32;
                let v = b.pool[(t.c + k) as usize];
                let h = self.mhome(v);
                self.copy_mem(self.fp, at, self.fp, h, type_bytes(pa.ty, 4));
                refs[k as usize] = at;
                at += type_bytes(pa.ty, 4);
            }
        }
        let mut vbuf = NONE;
        if self.cs.variadic {
            at = at + 15 & ~15u32;
            vbuf = at;
            let mut pos: u32 = 0;
            for k in self.cs.nfixed..np {
                let pa = self.cs.params[k as usize];
                let pt = b.pool[(sig + 3 + k) as usize];
                let v = b.pool[(t.c + k) as usize];
                let (sz, al) = wa::va_slot(b, pt, self.vregs);
                pos = pos + al - 1 & ~(al - 1);
                let o = vbuf + pos;
                if pa.kind == wa::P_DIRECT && !pa.leaf {
                    self.c.local(w::LOCAL_GET, self.fp);
                    self.get(v);
                    let st = if narrow_mask(pa.ty) != 0 {
                        if pa.sext {
                            self.sx(pa.ty);
                        }
                        T_I32
                    } else {
                        pa.ty
                    };
                    self.store_op(st, o);
                } else if pa.kind == wa::P_DIRECT {
                    self.c.local(w::LOCAL_GET, self.fp);
                    self.get(v);
                    self.load_op(pa.ty, 0);
                    self.store_op(pa.ty, o);
                } else if pa.kind == wa::P_I128 && !pa.leaf {
                    let h = self.mhome(v);
                    self.copy_mem(self.fp, o, self.fp, h, 16);
                } else if pa.kind == wa::P_I128 {
                    let a = self.tmp(w::I32);
                    self.get(v);
                    self.c.local(w::LOCAL_SET, a);
                    self.copy_mem(self.fp, o, a, 0, 16);
                } else if pa.kind == wa::P_V128 {
                    let h = self.mhome(v);
                    self.copy_mem(self.fp, o, self.fp, h, 16);
                } else if pa.kind == wa::P_REF {
                    self.c.local(w::LOCAL_GET, self.fp);
                    if (pt & AGG) != 0 {
                        self.get(v);
                    } else {
                        self.c.local(w::LOCAL_GET, self.fp);
                        self.c.i32_const(refs[k as usize] as i32);
                        self.c.op(w::I32_ADD);
                    }
                    self.store_op(T_PTR, o);
                }
                pos += sz;
            }
        }
        // Check `@tail_call` ABI compatibility (matching return/sret layout, no frame arg staging or varargs).
        let blk = b.blocks[self.lv.def_blk[i as usize] as usize];
        let tck = if b.tail_call && tpl.len() == 0 {
            tail_call_kind(b, blk, i, t)
        } else {
            0u8
        };
        let want_tail = tck != 0;
        let mut can_tail = false;
        let mut fwd_sret = false;
        if want_tail {
            let same_rt = same_ret_type(b, rt, b.pool[b.sig as usize + 2]);
            let same_ret = self.cs.ret.kind == self.me.ret.kind && self.cs.ret.ty == self.me.ret.ty && self.cs.ret.sext == self.me.ret.sext && self.cs.ret.leaf == self.me.ret.leaf && (!self.cs.ret.leaf || (rt & AGG) != 0 && same_rt);
            let mut same_mv = self.cs.ret.kind == wa::P_MULTI && self.me.ret.kind == wa::P_MULTI && self.cs.ret.leaf == self.me.ret.leaf && self.cs.mret_n == self.me.mret_n && (self.cs.ret.leaf && (rt & AGG) != 0 && same_rt || !self.cs.ret.leaf && rt == T_I128);
            if same_mv {
                for q in 0..self.cs.mret_n as usize {
                    same_mv = same_mv && self.cs.mret_ty[q] == self.me.mret_ty[q] && self.cs.mret_off[q] == self.me.mret_off[q];
                }
            }
            fwd_sret = self.cs.sret() && self.me.sret() && same_rt;
            can_tail = self.tail_ok && at == 0 && !self.cs.variadic && ((same_ret || same_mv) && !self.cs.sret() && !self.me.sret() || fwd_sret);
            if !can_tail {
                return self.refuse("tail call in '@tail_call' function cannot lower to wasm return_call");
            }
        }
        // Push sret pointer, fixed arguments, and varargs pointer, then emit intrinsic, tail call, or normal call.
        if self.cs.sret() {
            if can_tail && fwd_sret {
                self.c.local(w::LOCAL_GET, self.sret_local);
            } else if (rt & AGG) != 0 {
                self.get(b.pool[(t.c + np) as usize]);
            } else {
                self.maddr(i);
            }
        }
        for k in 0..self.cs.nfixed {
            let pa = self.cs.params[k as usize];
            let v = b.pool[(t.c + k) as usize];
            if tpl.len() != 0 && !reads_arg(tpl, k) {
                continue;
            }
            if pa.kind == wa::P_DIRECT && !pa.leaf {
                self.get(v);
                if pa.sext {
                    self.sx(pa.ty);
                }
            } else if pa.kind == wa::P_DIRECT {
                self.get(v);
                self.load_op(pa.ty, 0);
            } else if pa.kind == wa::P_I128 && !pa.leaf {
                self.mword(v, 0);
                self.mword(v, 1);
            } else if pa.kind == wa::P_I128 {
                self.get(v);
                self.load_op(T_I64, 0);
                self.get(v);
                self.load_op(T_I64, 8);
            } else if pa.kind == wa::P_MULTI {
                let pt = b.pool[(sig + 3 + k) as usize];
                let al = b.pool[(pt & ~AGG) as usize + 1];
                let at_ = self.cs.mpar_at[k as usize] as usize;
                let n = self.cs.mpar_n[k as usize] as usize;
                let mut so: u32 = 0;
                if self.slot_addr_of(v, 0, &mut so) && so as u64 + 16 <= 0xFFFFFFFF {
                    for q in 0..n {
                        self.c.local(w::LOCAL_GET, self.fp);
                        self.load_al(self.cs.mpar_ty[at_ + q], so + self.cs.mpar_off[at_ + q], al);
                    }
                } else if n == 1 {
                    self.get(v);
                    self.load_al(self.cs.mpar_ty[at_], self.cs.mpar_off[at_], al);
                } else {
                    let a = self.tmp(w::I32);
                    self.get(v);
                    self.c.local(w::LOCAL_SET, a);
                    for q in 0..n {
                        self.c.local(w::LOCAL_GET, a);
                        self.load_al(self.cs.mpar_ty[at_ + q], self.cs.mpar_off[at_ + q], al);
                    }
                }
            } else if pa.kind == wa::P_REF {
                if refs[k as usize] != NONE {
                    self.c.local(w::LOCAL_GET, self.fp);
                    self.c.i32_const(refs[k as usize] as i32);
                    self.c.op(w::I32_ADD);
                } else {
                    self.get(v);
                }
            } else if pa.kind == wa::P_V128 {
                self.vget(v);
            }
        }
        if self.cs.variadic {
            if self.fp == NONE {
                self.c.i32_const(0);
            } else {
                self.c.local(w::LOCAL_GET, self.fp);
                if vbuf != 0 {
                    self.c.i32_const(vbuf as i32);
                    self.c.op(w::I32_ADD);
                }
            }
        }
        if tpl.len() != 0 {
            if !self.intrinsic_call(t, tpl) {
                return false;
            }
        } else if can_tail {
            if t.op == O_CALL {
                wa::encode(&self.cs, &mut self.enc);
                let ty = self.obj().type_index(&self.enc);
                let k = self.osym_of(t.a);
                self.epilogue();
                self.return_call_sym(k, ty);
            } else {
                self.emit_call_indirect(t.a, true);
            }
            self.tail_ret = blk.start + blk.len - 1;
            self.tail_end = self.c.len();
            return true;
        } else if t.op == O_CALL {
            wa::encode(&self.cs, &mut self.enc);
            let ty = self.obj().type_index(&self.enc);
            let k = self.osym_of(t.a);
            self.call_sym(k, ty);
        } else {
            self.emit_call_indirect(t.a, false);
        }
        // Unpack direct, multi-value (`i128`/aggregate), or `v128` return values into their local or memory home.
        let r = self.cs.ret;
        if r.kind == wa::P_DIRECT && !r.leaf {
            if r.sext {
                self.canon(r.ty);
            }
            self.put(i);
        } else if r.kind == wa::P_DIRECT {
            let tv = self.tmp(wa::wtype(r.ty));
            self.c.local(w::LOCAL_SET, tv);
            self.get(b.pool[(t.c + np) as usize]);
            self.c.local(w::LOCAL_GET, tv);
            self.store_op(r.ty, 0);
        } else if r.kind == wa::P_MULTI && !r.leaf {
            if self.home[i as usize] == NONE {
                self.c.op(w::DROP);
                self.c.op(w::DROP);
            } else {
                let hi = self.tmp(w::I64);
                let lo = self.tmp(w::I64);
                self.c.local(w::LOCAL_SET, hi);
                self.c.local(w::LOCAL_SET, lo);
                let h = self.mhome(i);
                self.c.local(w::LOCAL_GET, self.fp);
                self.c.local(w::LOCAL_GET, lo);
                self.store_op(T_I64, h);
                self.c.local(w::LOCAL_GET, self.fp);
                self.c.local(w::LOCAL_GET, hi);
                self.store_op(T_I64, h + 8);
            }
        } else if r.kind == wa::P_MULTI {
            let n = self.cs.mret_n as usize;
            let mut tvs: [u32; 4] = [0; 4];
            let mut k = n;
            while k > 0 {
                k -= 1;
                tvs[k] = self.tmp(wa::wtype(self.cs.mret_ty[k]));
                self.c.local(w::LOCAL_SET, tvs[k]);
            }
            let al = b.pool[(rt & ~AGG) as usize + 1];
            let dst = b.pool[(t.c + np) as usize];
            if n == 1 {
                self.get(dst);
                self.c.local(w::LOCAL_GET, tvs[0]);
                self.store_al(self.cs.mret_ty[0], self.cs.mret_off[0], al);
            } else {
                let da = self.tmp(w::I32);
                self.get(dst);
                self.c.local(w::LOCAL_SET, da);
                for q in 0..n {
                    self.c.local(w::LOCAL_GET, da);
                    self.c.local(w::LOCAL_GET, tvs[q]);
                    self.store_al(self.cs.mret_ty[q], self.cs.mret_off[q], al);
                }
            }
        } else if r.kind == wa::P_V128 && !self.mem_x(i) {
            self.put(i);
        } else if r.kind == wa::P_V128 {
            let tv = self.tmp(w::V128);
            self.c.local(w::LOCAL_SET, tv);
            let h = self.mhome(i);
            self.c.local(w::LOCAL_GET, self.fp);
            self.c.local(w::LOCAL_GET, tv);
            self.c.simd(w::V128_STORE);
            self.c.memarg(4, h);
        }
        return true;
    }
}

const fn wasm_is_mem_or_sync(op: u8) bool {
    return op == O_LOAD || op == O_STORE || op == O_MEMCPY || op == O_MEMSET || op == O_CALL || op == O_CALLIND || op == O_ASM || op == O_SYS || op == O_VASTART || op == O_VAARG || op >= O_ALOAD && op <= O_FENCE;
}

const fn reads_arg(tpl: str, k: u32) bool {
    let mut it = tpl.split("\n");
    loop {
        let l = switch it.next() {
            Some(x) => x,
            None => {
                return false;
            },
        };
        if l.starts_with("local.get ") && l.slice(10, l.len()).parse_i64().unwrap_or(-1) == k as i64 {
            return true;
        }
    }
}

extend Gen {
    pub(package) fn data(self: &mut Self, s: u32, local: bool) bool {
        let p = self.p();
        let ps = p.syms[s as usize];
        let d = p.data[ps.def as usize];
        let mut zero = d.nrelocs == 0;
        for j in 0..d.nbytes {
            zero = zero && p.bytes[(d.bytes + j) as usize] == 0;
        }
        let nm = p.spell(ps.name);
        let is_tls = ps.kind == SK_TLS && self.atomics;
        let name = if ps.sect != NONE {
            String::from_str(p.spell(ps.sect))
        } else if is_tls {
            if zero {
                format(".tbss.{}", nm)
            } else {
                format(".tdata.{}", nm)
            }
        } else if zero && !d.readonly {
            format(".bss.{}", nm)
        } else if d.readonly && d.nrelocs == 0 {
            format(".rodata.{}", nm)
        } else {
            format(".data.{}", nm)
        };
        let mut g = wo::WSeg {
            name: name,
            align_log2: d.align_log2,
            bytes: Vector::<u8>::with_capacity(d.size as usize),
            rels: Vector::<wo::WRel>::new(),
            retain: ps.used && !ps.no_retain,
            tls: is_tls,
        };
        let bs = p.data_bytes(&d);
        g.bytes.extend_from_slice(bs);
        ob::pad(&mut g.bytes, d.size);
        for j in 0..d.nrelocs {
            let r = p.relocs[(d.relocs + j) as usize];
            let k = self.pkg_osym(r.sym);
            if p.syms[r.sym as usize].kind == SK_FUNC {
                if r.addend != 0 {
                    return self.refuse("an offset into a function's address");
                }
                self.fn_type_known(r.sym, k);
                if self.err.len() != 0 {
                    return false;
                }
                g.rels.push(wo::WRel { kind: w::R_TABLE_INDEX_I32, off: r.offset, sym: k, addend: 0 });
            } else {
                g.rels.push(wo::WRel { kind: w::R_MEMORY_ADDR_I32, off: r.offset, sym: k, addend: r.addend as i32 });
            }
        }
        let k = self.pkg_osym(s);
        let o = self.obj();
        if o.syms[k as usize].def != wo::NONE {
            return self.refuse("data defined twice in one object");
        }
        let mut fl = if local && (p.split & ob::SPLIT_DATA) != 0 {
            wo::F_WEAK | wo::F_HIDDEN
        } else if ps.linkage == SL_GLOBAL && !local {
            wo::F_HIDDEN
        } else {
            wo::F_LOCAL
        };
        if ps.used && !ps.no_retain {
            fl |= wo::F_NO_STRIP;
        }
        o.define_data(k, fl, g);
        return true;
    }
}

extend Gen {
    const fn msg_text(self: &Self, m: u32) str {
        let p = self.p();
        return p.spell(p.msgs[self.b().msgs[m as usize] as usize]);
    }

    fn asm_inst(self: &mut Self, t: Inst) bool {
        let b = self.b();
        if asm_nout(b, t.c) + asm_nin(b, t.c) != 0 {
            return self.refuse("inline assembly with operands on wasm");
        }
        let tpl = String::from_str(self.msg_text(asm_template(b, t.c)));
        return self.asm_text(&tpl);
    }

    fn asm_text(self: &mut Self, text: str) bool {
        return self.asm_text_opt(text, true);
    }

    fn asm_text_opt(self: &mut Self, text: str, mark_asm: bool) bool {
        if mark_asm {
            self.asm_code = true;
        }
        let mut sts = Vector::<asmr::Stmt>::new();
        asmr::statements(text, true, &mut sts);
        let none = Vector::<asmr::WasmType>::new();
        for k in 0..sts.len() {
            let body = sts[k].body.as_str();
            if sts[k].labels.len() != 0 || body.len() != 0 && body.byte_at(0) == b'.' {
                return self.refuse("inline assembly with a label or a directive on wasm");
            }
            if body.len() == 0 {
                continue;
            }
            let at = self.c.len();
            let mut fx = Vector::<wasm_asm::Fix>::new();
            let mut e = String::new();
            if !wasm_asm::assemble(body, &mut self.c.bytes, &mut fx, &mut e) {
                self.err.format_into("inline assembly: {}", e.as_str());
                return false;
            }
            if self.c.len() > at {
                let b0 = self.c.bytes[at as usize];
                if b0 == 0xFD || b0 == 0xFC {
                    let mut p = at as usize + 1;
                    let mut sub: u32 = 0;
                    let mut sh: u32 = 0;
                    while p < self.c.bytes.len() && sh < 28 {
                        let c = self.c.bytes[p];
                        p += 1;
                        sub |= (c & 0x7F) as u32 << sh;
                        if (c & 0x80) == 0 {
                            break;
                        }
                        sh += 7;
                    }
                    if b0 == 0xFD {
                        self.obj().simd = true;
                        if sub >= 0x100 {
                            self.obj().relaxed_simd = true;
                        }
                    } else if sub <= 7 {
                        self.obj().nontrapping_fptoint = true;
                    } else if sub >= 8 && sub <= 14 {
                        self.obj().bulk = true;
                    }
                } else if b0 == w::RETURN_CALL || b0 == w::RETURN_CALL_INDIRECT {
                    self.obj().tail_call = true;
                }
            }
            for q in 0..fx.len() {
                let mut rel = wo::WRel { kind: 0, off: 0, sym: 0, addend: 0 };
                if !asmr::wasm_reloc(self.obj(), &fx[q], at + fx[q].at, &none, &mut rel, &mut e) {
                    self.err.format_into("inline assembly: {}", e.as_str());
                    return false;
                }
                self.rels.push(rel);
            }
        }
        return true;
    }

    pub(module) fn naked(self: &mut Self, s: u32) bool {
        self.c.clear();
        self.rels.truncate(0);
        self.rows.truncate(0);
        self.locals.truncate(0);
        let b = self.b();
        for i in 0..b.insts.len() {
            if b.insts[i].op != O_ASM {
                continue;
            }
            let tpl = String::from_str(self.msg_text(asm_template(b, b.insts[i].c)));
            if !self.asm_text(&tpl) {
                return false;
            }
        }
        self.c.op(w::END);
        return self.finish(s);
    }
}
