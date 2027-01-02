// x86-64 object code generator orchestrating `x64mir_isel`, `codegen::greedy_ra`, `x64mir_emit`,
// post-emission block/tail layout, prologue/epilogue/shrink-wrap framing, and DWARF/Win64 unwind
// emission into `codegen::obj::Obj`. Targets System V/ELF and Microsoft x64/COFF, including
// CPU-level multiversion dispatchers and bottom-up IPRA clobber propagation.
import lir::ir as *;
import codegen::live as lv;
import codegen::postcfg as pcfg;
import codegen::greedy_ra as gra;
import lir::inline as inl;
import codegen::place;
import codegen::place as *;
import codegen::gen_core as gc;
import lir::verify as lver;
import codegen::obj as ob;
import codegen::dwarf as dw;
import codegen::abi as ab;
import target::x64 as x;
import target::x64mir as xmir;
import target::x64mir_isel as xisel;
import target::x64mir_simd as xsimd;
import target::x64mir_emit as xemit;
import target::sysv as cc;
import target::win64 as w64;
import stdlib;
import target::assembler as asmr;
import target::intrin as intrin;
import ast::ast as ast;

const V0: u8 = 16;
const FF_NONE: u8 = 0;
const FF_ABS: u8 = 1;
const FF_ROUND: u8 = 2;
const LINE: u32 = 64;
const X64_MEM_INLINE: u64 = 256;
const S0: u8 = 10;
const S1: u8 = 11;
const JT_CODE: u32 = 0x80000000;
const XFIX_SYSV: u64 = 0xF008;
const XFIX_WIN: u64 = 0xF0C8;
const VSAVE_WIN: u64 = 0xFFC00000;
const PM_X_SYSV: u64 = 0x0FC2;
const PM_X_WIN: u64 = 0x0F02;
const ABI_CLOB_SYSV: u64 = 0xFFFFFFFF0FC7;
const ABI_CLOB_WIN: u64 = 0xFFFF003F0F07;
const PM_CALLEE_CLOB: u64 = 0xFFFFFFFF0005;
const TAIL_MEM: u32 = xemit::TAIL_MEM;
const TAIL_REG: u32 = xemit::TAIL_REG;
const TAIL_YMM: u64 = 1u64 << 63;
const DWARF_REG: [u8; 16] = [0, 2, 1, 3, 7, 6, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15];

const fn line_fit(size: u32, loops: &Vector<u64>) (u8, u8) {
    let mut bad: [u32; 4] = [0, 0, 0, 0];
    for r in 0..4u32 {
        bad[r as usize] = (size <= LINE && 16 * r + size > LINE) as u32;
        for q in 0..loops.len() {
            let s = (loops[q] >> 32) as u32;
            bad[r as usize] += ((16 * r + s) % LINE + (loops[q] as u32 - s) > LINE) as u32;
        }
    }
    let m = bad[0].min(bad[1]).min(bad[2]).min(bad[3]);
    if bad[0] == m && bad[1] == m && bad[2] == m && bad[3] == m {
        return (4, 0);
    }
    if bad[0] == m && bad[2] == m {
        return (5, 0);
    }
    if bad[1] == m && bad[3] == m {
        return (5, 16);
    }
    for r in 0..4u8 {
        if bad[r as usize] == m {
            return (6, 16 * r);
        }
    }
    return (4, 0);
}

const fn is_pm_sym(p: &Package, s: u32) bool {
    let y = p.syms[s as usize];
    if y.def != NONE {
        let b = &p.bodies[y.def as usize];
        return !b.naked && b.sig != NONE && place::preserve_most(p, s, b.pool[b.sig as usize + 1]);
    }
    if y.sig != NONE {
        let b = &p.decls[y.sig as usize];
        return !b.naked && b.sig != NONE && place::preserve_most(p, s, b.pool[b.sig as usize + 1]);
    }
    return y.unit != NONE && place::preserve_most(p, s, 0);
}

const fn is_noret_name(nm: str) bool {
    return nm == "abort" || nm == "__stack_chk_fail" || nm == "__sc_panic" || nm == "__sc_panic_str" || nm == "__sc_panic_str2" || nm == "__sc_assert_fail";
}

const fn jmp_reg(r: u8, seh_epi: bool) [u8; 5] {
    if seh_epi {
        return [0x48 | r >> 3, 0xFF, 0xE0 | r & 7, 0xCC, 0xCC];
    }
    if r >= 8 {
        return [0x41, 0xFF, 0xE0 | r & 7, 0xCC, 0xCC];
    }
    return [0xFF, 0xE0 | r, 0xCC, 0xCC, 0xCC];
}

fn cfa_advance(out: &mut Vector<u8>, d: u32) {
    if d == 0 {
        return;
    }
    if d < 64 {
        out.push((0x40 | d) as u8);
    } else if d < 256 {
        out.push(0x02);
        out.push(d as u8);
    } else if d < 65536 {
        out.push(0x03);
        out.push(d as u8);
        out.push((d >> 8) as u8);
    } else {
        out.push(0x04);
        out.push(d as u8);
        out.push((d >> 8) as u8);
        out.push((d >> 16) as u8);
        out.push((d >> 24) as u8);
    }
}

fn win_unwind(
    out: &mut Vector<u8>,
    pl: u32,
    fpush: bool,
    push_at: &Vector<u32>,
    regs: &Vector<u8>,
    alloc_end: u32,
    local: u32,
    xsave_at: &Vector<u32>,
    xregs: &Vector<u8>,
    xsave: u32,
    fp: u8,
    fp_at: u32,
) {
    let mut codes = Vector::<u8>::new();
    if fp != NOREG {
        codes.push(fp_at as u8);
        codes.push(3);
    }
    let mut j = xregs.len();
    while j > 0 {
        j -= 1;
        let off = (xsave + 16 * j as u32) / 16;
        codes.push(xsave_at[j] as u8);
        if off <= 0xFFFF {
            codes.push(xregs[j] << 4 | 8);
            codes.push(off as u8);
            codes.push((off >> 8) as u8);
        } else {
            let b = off * 16;
            codes.push(xregs[j] << 4 | 9);
            for q in 0..4u32 {
                codes.push((b >> 8 * q) as u8);
            }
        }
    }
    if local != 0 {
        codes.push(alloc_end as u8);
        if local <= 128 {
            codes.push((local / 8 - 1 << 4 | 2) as u8);
        } else if local <= 524280 {
            codes.push(1);
            codes.push((local / 8) as u8);
            codes.push((local / 8 >> 8) as u8);
        } else {
            codes.push(1 << 4 | 1);
            for q in 0..4u32 {
                codes.push((local >> 8 * q) as u8);
            }
        }
    }
    let mut k = regs.len();
    while k > 0 {
        k -= 1;
        codes.push(push_at[k] as u8);
        codes.push(regs[k] << 4);
    }
    if fpush {
        codes.push(1);
        codes.push(5 << 4);
    }
    let n = codes.len() / 2;
    out.push(1);
    out.push(pl as u8);
    out.push(n as u8);
    out.push(ast::pick(fp != NOREG, fp, 0u8));
    out.extend_from_slice(&codes);
    if n % 2 != 0 {
        out.push(0);
        out.push(0);
    }
}

fn win_unwind_csr(
    out: &mut Vector<u8>,
    pl: u32,
    alloc_at: u32,
    total: u32,
    rbp_at: u32,
    rbp_off: u32,
    save_at: &Vector<u32>,
    regs: &Vector<u8>,
    gp_save: u32,
    xsave_at: &Vector<u32>,
    xregs: &Vector<u8>,
    xsave: u32,
) {
    let mut codes = Vector::<u8>::new();
    let mut j = xregs.len();
    while j > 0 {
        j -= 1;
        let off = (xsave + 16 * j as u32) / 16;
        codes.push(xsave_at[j] as u8);
        codes.push(xregs[j] << 4 | 8);
        codes.push(off as u8);
        codes.push((off >> 8) as u8);
    }
    let mut k = regs.len();
    while k > 0 {
        k -= 1;
        let off = (gp_save + 8 * k as u32) / 8;
        codes.push(save_at[k] as u8);
        codes.push(regs[k] << 4 | 4);
        codes.push(off as u8);
        codes.push((off >> 8) as u8);
    }
    if rbp_off != NONE {
        let off = rbp_off / 8;
        codes.push(rbp_at as u8);
        codes.push(5 << 4 | 4);
        codes.push(off as u8);
        codes.push((off >> 8) as u8);
    }
    if total != 0 {
        codes.push(alloc_at as u8);
        if total <= 128 {
            codes.push((total / 8 - 1 << 4 | 2) as u8);
        } else {
            codes.push(1);
            codes.push((total / 8) as u8);
            codes.push((total / 8 >> 8) as u8);
        }
    }
    let n = codes.len() / 2;
    out.push(1);
    out.push(pl as u8);
    out.push(n as u8);
    out.push(0);
    out.extend_from_slice(&codes);
    if n % 2 != 0 {
        out.push(0);
        out.push(0);
    }
}

fn tick_thunk(o: &mut ob::Obj, win: bool, cold: str, nm: str, callees: []str, gp_only: bool) {
    let k = o.sym(nm);
    let wregs: []u8 = [0u8, 1, 2, 8, 9];
    let sregs: []u8 = [0u8, 1, 2, 6, 7, 8, 9];
    let regs = ast::pick(win, wregs, sregs);
    let nv: u32 = ast::pick(gp_only, 0u32, ast::pick(win, 6u32, 16u32));
    let base: u32 = ast::pick(win, 32u32, 0u32);
    let both = callees.len() > 1;
    let res0 = base + 16 * nv;
    let room = res0 + ast::pick(both, 16u32, 0u32);
    let mut bs = Vector::<u8>::new();
    let mut rl = Vector::<CRel>::new();
    bs.extend_from_slice([0x55u8, 0x48, 0x89, 0xE5]);
    for q in 0..regs.len() {
        if regs[q] >= 8 {
            bs.push(0x41);
        }
        bs.push(0x50 + (regs[q] & 7));
    }
    if room != 0 {
        bs.extend_from_slice([0x48u8, 0x81, 0xEC]);
        for q in 0..4u32 {
            bs.push((room >> 8 * q) as u8);
        }
    }
    bs.extend_from_slice([0x48u8, 0x83, 0xE4, 0xF0]);
    for q in 0..nv {
        tick_movups(&mut bs, 0x11, q as u8, base + 16 * q);
    }
    for c in 0..callees.len() {
        bs.push(0xE8);
        rl.push(CRel { at: bs.len() as u32, kind: x::R_PLT32, sym: o.sym(callees[c]), addend: -4 });
        bs.extend_from_slice([0u8, 0, 0, 0]);
        if both && c == 0 {
            tick_mov32(&mut bs, 0x89, 0, res0);
        }
    }
    bs.extend_from_slice([0x41u8, 0x89, 0xC3]);
    if both {
        tick_mov32(&mut bs, 0x8B, S0, res0);
    }
    for q in 0..nv {
        tick_movups(&mut bs, 0x10, q as u8, base + 16 * q);
    }
    bs.extend_from_slice([0x48u8, 0x8D, 0x65, (256 - 8 * regs.len()) as u8]);
    let mut q = regs.len();
    while q > 0 {
        q -= 1;
        if regs[q] >= 8 {
            bs.push(0x41);
        }
        bs.push(0x58 + (regs[q] & 7));
    }
    bs.extend_from_slice([0x5Du8, 0xC3]);
    let named = o.named(cold, true);
    let sec = ast::pick(named == ob::NOSEC, ob::S_TEXT, named);
    let size = bs.len() as u32;
    let at = o.define(k, sec, 4, size, ob::SF_FUNC | ob::SF_GLOBAL | ob::SF_HIDDEN);
    o.put(sec, &bs);
    for q in 0..rl.len() {
        o.reloc(sec, rl[q].kind, at as u32 + rl[q].at, rl[q].sym, rl[q].addend);
    }
    let c0 = o.cfi.len() as u32;
    if win {
        let none = Vector::<u32>::new();
        let nregs = Vector::<u8>::new();
        win_unwind(&mut o.cfi, 4, true, &none, &nregs, 0, 0, &none, &nregs, 0, 5, 4);
    } else {
        o.cfi.extend_from_slice([0x41u8, 0x0E, 16, 0x86, 2, 0x43, 0x0D, 6]);
    }
    o.frames.push(ob::OFrame { sym: k, size: size, cfi_at: c0, cfi_len: o.cfi.len() as u32 - c0, compact: 0, off: 0 });
}

fn tick_mov_rsp(bs: &mut Vector<u8>, esc: bool, op: u8, r: u8, off: u32) {
    if r >= 8 {
        bs.push(0x44);
    }
    if esc {
        bs.push(0x0F);
    }
    bs.push(op);
    let rr = (r & 7) << 3;
    if off == 0 {
        bs.push(0x04 | rr);
        bs.push(0x24);
    } else if off < 128 {
        bs.push(0x44 | rr);
        bs.push(0x24);
        bs.push(off as u8);
    } else {
        bs.push(0x84 | rr);
        bs.push(0x24);
        for q in 0..4u32 {
            bs.push((off >> 8 * q) as u8);
        }
    }
}

fn tick_movups(bs: &mut Vector<u8>, op: u8, r: u8, off: u32) {
    tick_mov_rsp(bs, true, op, r, off);
}

fn tick_mov32(bs: &mut Vector<u8>, op: u8, r: u8, off: u32) {
    tick_mov_rsp(bs, false, op, r, off);
}

const fn remap_rotated(x: u32, hs: u32, ls: u32, le: u32, pre_len: u32, lbody: u32, tail_delta: i64) u32 {
    if x < hs {
        return x;
    }
    if x < ls {
        return x + pre_len + lbody;
    }
    if x < le {
        return x - ls + hs + pre_len;
    }
    return (x as i64 + tail_delta) as u32;
}

fn classify(win: bool, sc: bool, sc_wide: bool, b: &Body, sig: u32, ptr: u32, vregs: u32, out: &mut ab::CallLayout) {
    if win {
        w64::classify(b, sig, ptr, sc, sc_wide, out);
    } else {
        cc::classify(b, sig, ptr, vregs, sc_wide, out);
    }
}

// Reusable per-function scratch buffers owned by `Gen` for `finish_in`.
// Cleared between functions to avoid per-function heap allocations across
// prologue/epilogue assembly, tail-stub emission, loop alignment, and unwind records.
struct FinScratch {
    regs: Vector<u8>, // Callee-saved GP registers to push/save
    xregs: Vector<u8>, // Callee-saved XMM registers to save
    push_at: Vector<u32>, // Prologue byte offsets after each GP push (Win64 unwind)
    xsave_at: Vector<u32>, // Prologue byte offsets after each XMM save (Win64 unwind)
    tpl: Vector<u8>, // Epilogue byte template cloned into tail-call stubs and inlined exits
    thru: Map<u32, u32>, // `jmp rel32` offset -> target offset for jump-threading fixups
    stubs: Vector<u32>, // `[start, end)` pairs of cold shrink-wrap entry stubs
    lstubs: Vector<u32>, // `[start, end)` pairs of loop-aligned shrink-wrap stubs
    enter: Map<u32, u32>, // Cold block offset -> shrink-wrap prologue stub offset
    leave: Map<u32, u32>, // Cold exit offset -> shrink-wrap epilogue stub offset
    rets: Vector<u32>, // Return-site offsets tracked for unwind/epilogue fixups
    jto: Vector<u32>, // Jump-table target offsets remapped across relaxation/alignment
    cands: Vector<u32>, // Candidate loop-header offsets for alignment
    ats: Vector<u32>, // Packed offset array updated in-place by relaxation and loop alignment
    starts: Vector<u32>, // Sorted block start offsets for `fit_lines` loop-range queries
    lend: Vector<u32>, // Per-loop maximum end byte offset
    lcalls: Vector<bool>, // Per-loop flag: loop body contains a call
    heads: Vector<u32>, // Loop-header offsets selected for alignment padding
    loops: Vector<u64>, // Packed `(start << 32) | end` intervals for loop-alignment pass
    zs: Vector<u32>, // Zero-filled `push_at` array for out-of-line Win64 unwind records
    zx: Vector<u32>, // Zero-filled `xsave_at` array for out-of-line Win64 unwind records
}

extend FinScratch {
    const fn new() FinScratch {
        return FinScratch {};
    }

    fn clear(self: &mut Self) {
        self.regs.truncate(0);
        self.xregs.truncate(0);
        self.push_at.truncate(0);
        self.xsave_at.truncate(0);
        self.tpl.truncate(0);
        self.thru.clear();
        self.stubs.truncate(0);
        self.lstubs.truncate(0);
        self.enter.clear();
        self.leave.clear();
        self.rets.truncate(0);
        self.jto.truncate(0);
        self.cands.truncate(0);
        self.ats.truncate(0);
        self.starts.truncate(0);
        self.lend.truncate(0);
        self.lcalls.truncate(0);
        self.heads.truncate(0);
        self.loops.truncate(0);
        self.zs.truncate(0);
        self.zx.truncate(0);
    }
}

/// Reusable x86-64 code generator for one `ob::Obj` (`rebind` resets it for the next object without freeing scratch vectors).
pub(package) struct Gen {
    pub(package) cr: place::Core,
    win: bool,
    sc_self: bool,
    sc_wide_self: bool,
    cpu: Cpu,
    avx: bool,
    z512: bool,
    ymm: bool,
    xfix: u64,
    c: x::Code,
    called: bool,
    calls: Vector<ob::OCall>,
    disp: Vector<u64>,
    disp_lv: u32,
    disp_body: Body,
    base: bool,
    copies: Vector<u32>,
    disp_os: Vector<u64>,
    out_size: u32,
    a16: Vector<bool>,
    fb: u8,
    warm_sp: bool,
    warm_fall: bool,
    max_slot_align: u32,
    jt: Vector<(u32, u32, u32, u32)>,
    cjt: Vector<(u32, u32, u32, u32, u32, u32)>,
    stop: u32,
    pro: x::Code,
    pro_warm: x::Code,
    fin: FinScratch,
    mem_stubs: [u32; 5],
    cold_fn: bool,
    pm: bool,
    ipra_clob: *const u64,
    ipra_len: usize,
    ipra_owner: *const u32,
    ipra_scc: *const u32,
    ipra_nmods: usize,
    ipra_piece: u32,
    ipra_my_scc: u32,
    self_sym: u32,
    last_ipra: u64,
    has_ind_call: bool,
    noret_rels: Vector<u32>,
    mir: xmir::MirScratch,
    cg_verify: bool,
}

const fn gen_cr_ref(g: &Gen) &place::Core {
    return &g.cr;
}

const fn gen_cr_mut(g: &mut Gen) &mut place::Core {
    return &mut g.cr;
}

fn gen_lay_call(g: &mut Gen, t: Inst) bool {
    if t.op == O_CALL && g.cr.intrinsic(t.a).len() != 0 {
        return false;
    }
    g.call_layout(t);
    return true;
}

extend Gen {
    pub(package) fn new(pkg: &Package, o: &mut ob::Obj, win: bool) Gen {
        return Gen {
            cr: place::Core::new(pkg, o, 48),
            win: win,
            cpu: pkg.cpu,
            avx: pkg.cpu.vector >= 32,
            z512: pkg.cpu.vector == 64,
            xfix: ast::pick(win, XFIX_WIN, XFIX_SYSV),
            c: x::Code::new(),
            disp_body: Body::new(),
            fb: x::RBP,
            stop: NONE,
            pro: x::Code::new(),
            pro_warm: x::Code::new(),
            fin: FinScratch::new(),
            ipra_piece: NONE,
            self_sym: NONE,
            last_ipra: ~0u64,
            mir: xmir::MirScratch::new(),
            cg_verify: stdlib::getenv("SC_CG_VERIFY") != null,
        };
    }

    /// Rebind this generator to `pkg`, `o`, and target ABI (`win`) while retaining allocated scratch buffers.
    pub(package) fn rebind(self: &mut Self, pkg: &Package, o: &mut ob::Obj, win: bool) {
        self.cr.rebind(pkg, o);
        self.win = win;
        self.cpu = pkg.cpu;
        self.avx = pkg.cpu.vector >= 32;
        self.z512 = pkg.cpu.vector == 64;
        self.cg_verify = stdlib::getenv("SC_CG_VERIFY") != null;
        self.xfix = ast::pick(win, XFIX_WIN, XFIX_SYSV);
        self.c.clear();
        self.disp.truncate(0);
        self.disp_os.truncate(0);
        self.disp_lv = 0;
        self.base = false;
        self.copies.truncate(0);
        self.out_size = 0;
        self.fb = x::RBP;
        self.warm_sp = false;
        self.warm_fall = false;
        self.max_slot_align = 8;
        self.jt.truncate(0);
        self.cjt.truncate(0);
        self.stop = NONE;
        self.pro.clear();
        self.pro_warm.clear();
        self.mem_stubs = [0; 5];
        self.cold_fn = false;
        self.pm = false;
        self.ipra_clob = null;
        self.ipra_len = 0;
        self.ipra_owner = null;
        self.ipra_scc = null;
        self.ipra_nmods = 0;
        self.ipra_piece = NONE;
        self.ipra_my_scc = 0;
        self.self_sym = NONE;
        self.last_ipra = ~0u64;
        self.has_ind_call = false;
        self.noret_rels.truncate(0);
    }

    pub(package) fn unbind(self: &mut Self) {
        self.ipra_clob = null;
        self.ipra_len = 0;
        self.ipra_owner = null;
        self.ipra_scc = null;
        self.ipra_nmods = 0;
        self.cr.unbind();
    }

    /// Release bloated per-generator scratch buffers after an outlier large piece/function.
    pub(package) fn shrink_if_large(self: &mut Self) {
        if self.c.b.capacity() <= 131072 && self.mir.mf.insts.capacity() <= 8192 && self.mir.ra_fn.insts.capacity() <= 8192 && !self.cr.is_large() {
            return;
        }
        self.cr.shrink_if_large();
        let cr = replace(&mut self.cr, place::Core::empty());
        let ra_sc = replace(&mut self.mir.ra_sc, gra::RaScratch::new());
        *self = Gen {
            cr: cr,
            win: self.win,
            cpu: self.cpu,
            avx: self.avx,
            z512: self.z512,
            xfix: self.xfix,
            c: x::Code::new(),
            disp_body: Body::empty(),
            fb: x::RBP,
            stop: NONE,
            pro: x::Code::new(),
            pro_warm: x::Code::new(),
            fin: FinScratch::new(),
            ipra_piece: NONE,
            self_sym: NONE,
            last_ipra: ~0u64,
            mir: xmir::MirScratch {
                mf: xmir::MirFn::new(),
                ra_fn: gra::RaFunc::new(),
                ra_res: gra::RaResult::new(),
                ra_sc: ra_sc,
            },
            cg_verify: self.cg_verify,
        };
    }

    /// Attach bottom-up IPRA clobber/owner/SCC tables; caller must keep all pointers valid until `unbind`.
    pub(package) const fn set_ipra(
        self: &mut Self,
        clob: *const u64,
        len: usize,
        owner: *const u32,
        scc: *const u32,
        nmods: usize,
        piece: u32,
        my_scc: u32,
    ) {
        self.ipra_clob = clob;
        self.ipra_len = len;
        self.ipra_owner = owner;
        self.ipra_scc = scc;
        self.ipra_nmods = nmods;
        self.ipra_piece = piece;
        self.ipra_my_scc = my_scc;
    }

    pub(package) const fn last_clob(self: &Self) u64 {
        return self.last_ipra;
    }

    const fn ipra_get(self: &Self, s: u32) u64 {
        if self.ipra_clob == null || s as usize >= self.ipra_len || s == self.self_sym {
            return ~0u64;
        }
        if self.ipra_piece != NONE {
            if self.ipra_owner == null || self.ipra_scc == null || self.ipra_nmods == 0 {
                return ~0u64;
            }
            // Safety: `set_ipra` caller guarantees `ipra_owner` has `ipra_len` entries and `ipra_scc` has `ipra_nmods` entries.
            let ow = unsafe self.ipra_owner[s as usize];
            if ow != self.ipra_piece {
                let nmods = (unsafe self.ipra_scc[self.ipra_nmods - 1]) as usize;
                let rscc = if ow != NONE && nmods + ow as usize + 1 < self.ipra_nmods {
                    unsafe self.ipra_scc[nmods + ow as usize]
                } else {
                    let u = self.cr.p().syms[s as usize].unit;
                    if u == NONE || u as usize >= nmods {
                        return ~0u64;
                    }
                    unsafe self.ipra_scc[u as usize]
                };
                let rmod = rscc >> 16;
                let mmod = self.ipra_my_scc >> 16;
                let pk = self.cr.p();
                let sy = pk.syms[self.self_sym as usize];
                let ry = pk.syms[s as usize];
                let same_part = sy.unit != NONE && ry.unit == sy.unit && ry.own == sy.own;
                if !(rmod < mmod || rmod == mmod && ow != NONE && same_part && rscc < self.ipra_my_scc) {
                    return ~0u64;
                }
            }
        }
        // Safety: `s < self.ipra_len` and `self.ipra_clob != null` are checked at entry.
        return unsafe self.ipra_clob[s as usize];
    }

    fn populate_mir_ipra(self: &mut Self) {
        self.cr.lv.clob_at.truncate(0);
        if self.ipra_clob == null {
            return;
        }
        let b = self.cr.b();
        let ni = b.insts.len();
        let mut any_ipra = false;
        for i in 0..ni {
            let t = b.insts[i];
            if t.op == O_CALL && self.cr.intrinsic(t.a).len() == 0 && self.ipra_get(b.syms[t.a as usize]) != ~0u64 {
                any_ipra = true;
                break;
            }
        }
        if !any_ipra {
            return;
        }
        self.cr.lv.clob_inst.truncate(0);
        self.cr.lv.clob_mask.truncate(0);
        let nq = self.cr.lv.order.len();
        for p in 0..nq {
            let clen = self.cr.lv.clob_inst.len() as u32;
            self.cr.lv.clob_at.push(clen);
            let bk = b.blocks[self.cr.lv.order[p] as usize];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op != O_CALL || self.cr.intrinsic(t.a).len() != 0 {
                    continue;
                }
                let ig = self.ipra_get(b.syms[t.a as usize]);
                if ig == ~0u64 {
                    continue;
                }
                let cm = ig | ast::pick(self.ymm, 0xFFFFFFFF0000u64, 0u64);
                self.cr.lv.clob_inst.push(i);
                self.cr.lv.clob_mask.push(cm);
            }
        }
        let clen = self.cr.lv.clob_inst.len() as u32;
        self.cr.lv.clob_at.push(clen);
    }

    const fn compute_ipra(self: &Self, s: u32, csr: u64, has_fp: bool, pro_written: u64, ind_tail: bool) u64 {
        if self.ipra_clob == null {
            return ~0u64;
        }
        let b = self.cr.b();
        if self.base || self.cr.copy_k != 0 || b.naked || (self.cr.opf & (lv::OP_ASM | lv::OP_VASTART)) != 0 {
            return ~0u64;
        }
        let p = self.cr.p();
        let y = p.syms[s as usize];
        if !y.pkg_internal && !(self.ipra_piece == NONE && y.linkage == SL_LOCAL) {
            return ~0u64;
        }
        let abi_clob = ast::pick(self.win, ABI_CLOB_WIN, ABI_CLOB_SYSV);
        let mut cm: u64 = self.c.written | pro_written;
        if self.ymm {
            cm |= 0xFFFFFFFF0000u64;
        }
        if self.has_ind_call || ind_tail {
            if !self.pm {
                return ~0u64;
            }
            cm |= abi_clob;
        }
        let o = self.cr.obj();
        for k in 0..self.cr.rels.len() {
            let r = self.cr.rels[k];
            let nm = o.name_of(r.sym);
            let is_ct = r.kind == x::R_PC32 && nm.starts_with("__sc_ct.");
            if r.kind != x::R_PLT32 && !is_ct {
                continue;
            }
            let mut noret = false;
            for j in 0..self.noret_rels.len() {
                if self.noret_rels[j] == k as u32 {
                    noret = true;
                    break;
                }
            }
            if noret {
                continue;
            }
            if nm == place::TK_PRE_GP_SYM || nm == place::TK_BOTH_GP_SYM {
                cm |= bit(S0) | bit(S1) | 0xFFFFFFFFu64 << 16;
                continue;
            }
            if nm.starts_with("__sc_tk.") {
                cm |= bit(S0) | bit(S1);
                continue;
            }
            if nm.starts_with("__sc_pk.") {
                continue;
            }
            if nm == "___chkstk_ms" || nm == "__chkstk" {
                cm |= bit(x::RAX) | bit(S0) | bit(S1);
                continue;
            }
            if !self.win && (nm == "__sc_out.mset0" || nm == "__sc_out.mset0.avx2") {
                cm |= bit(x::RAX) | bit(x::RDI) | bit(x::RDX) | bit(x::R11) | 0xFFFFFFFFu64 << 16;
                continue;
            }
            let cs = p.find_symbol(nm);
            if cs == s {
                continue;
            }
            if is_noret_name(nm) || cs != NONE && is_noret_name(p.spell(p.syms[cs as usize].name)) {
                continue;
            }
            let ig = if cs != NONE {
                self.ipra_get(cs)
            } else {
                ~0u64
            };
            if ig != ~0u64 {
                cm |= ig;
            } else if cs != NONE && is_pm_sym(p, cs) {
                cm |= PM_CALLEE_CLOB;
            } else if self.pm {
                cm |= abi_clob;
            } else {
                return ~0u64;
            }
        }
        let saved = (csr | ast::pick(has_fp, bit(x::RBP), 0u64)) & ~ast::pick(self.ymm, 0xFFFFFFFF0000u64, 0u64);
        return cm & ~saved & ~bit(x::RSP);
    }

    /// Move out the cleared object-symbol table for reuse by another generator.
    pub(package) fn take_osyms(self: &mut Self) place::Osyms {
        let mut t = replace(&mut self.cr.osym, place::Osyms::new());
        t.clear();
        return t;
    }

    const fn sc_conv(self: &Self, s: u32) bool {
        return self.win && place::sc_conv(self.cr.p(), s);
    }

    const fn tls_call(self: &Self, t: Inst) bool {
        return t.op == O_SYMADDR && self.cr.tls_sym(t.a) && !self.win && !self.tls_local(t.a);
    }

    const fn tls_local(self: &Self, s: u32) bool {
        let p = self.cr.p();
        return !p.pic && !p.syms[self.cr.b().syms[s as usize] as usize].ext;
    }

    const fn float_fn(self: &Self, s: u32) (u8, u32) {
        let p = self.cr.p();
        let nm = p.spell(p.syms[self.cr.b().syms[s as usize] as usize].name);
        let n = if nm.starts_with("__sc_x_") {
            nm.slice(7, nm.len())
        } else {
            nm
        };
        return if n == "fabs" {
            (FF_ABS, 8)
        } else if n == "fabsf" {
            (FF_ABS, 4)
        } else if n == "round" {
            (FF_ROUND, 8)
        } else if n == "roundf" {
            (FF_ROUND, 4)
        } else {
            (FF_NONE, 0u32)
        };
    }

    const fn calls(self: &Self, t: Inst) bool {
        let op = t.op;
        if op == O_CALL && self.cr.intrinsic(t.a).len() != 0 {
            return false;
        }
        let b = self.cr.b();
        if op == O_CALL || op == O_CALLIND || op == O_ASM || (op == O_MEMCPY || op == O_MEMSET) && !place::inline_mem(
            b,
            t,
            X64_MEM_INLINE,
        ) {
            return true;
        }
        if op == O_VOP && !lv::reduces(t) && !xsimd::vop_in_reg(self.cpu, b, t) {
            return true;
        }
        if op >= O_SDIV && op <= O_UREM {
            return t.ty == T_I128;
        }
        if op >= O_FPTOSI && op <= O_UITOFP {
            return t.ty == T_I128 || b.type_of(t.a) == T_I128;
        }
        return self.tls_call(t);
    }

    fn call_layout(self: &mut Self, t: Inst) {
        let b = self.cr.b();
        if t.op == O_CALL && self.cr.intrinsic(t.a).len() != 0 {
            let gp: [u8; 8] = [x::RDI, x::RSI, x::RDX, x::RCX, x::R8, x::R9, x::R10, x::R11];
            let ret: [u8; 2] = [x::RAX, x::RDX];
            ab::intrinsic_layout(b, t.b, self.cr.ptr, gp[0..8], ret[0..2], &mut self.cr.lay);
            self.cr.lay.wide = self.cpu.vector.max(16);
            return;
        }
        let q = self.lay_index(t);
        self.cr.lay.copy_from(&self.cr.lays[q]);
    }

    fn lay_index(self: &mut Self, t: Inst) usize {
        let b = self.cr.b();
        let sc = self.win && t.op == O_CALL && self.sc_conv(b.syms[t.a as usize]);
        let sc_wide = t.op == O_CALL && place::sc_wide_ret(self.cr.p(), b.syms[t.a as usize], b.pool[t.b as usize + 1]);
        let key = if self.win {
            (4 * t.b + sc as u32 + 2 * sc_wide as u32) as usize
        } else {
            (2 * t.b + sc_wide as u32) as usize
        };
        if self.cr.lay_at[key] != NONE {
            return self.cr.lay_at[key] as usize;
        }
        let q = self.cr.nlay;
        self.cr.nlay += 1;
        self.cr.lay_at[key] = q as u32;
        if q == self.cr.lays.len() {
            self.cr.lays.push(ab::CallLayout::new());
        }
        classify(self.win, sc, sc_wide, b, t.b, self.cr.ptr, self.cr.vregs, self.cr.lays.index_mut(q));
        return q;
    }

    const fn cold_text(self: &Self) str<'static> {
        return ast::pick(self.win, ".text$u", ".text.unlikely");
    }

    const fn vsave(self: &Self) u64 {
        return ast::pick(self.win, VSAVE_WIN, 0u64);
    }

    fn refptr(self: &mut Self, os: u32) u32 {
        let o = self.cr.obj();
        let nm = format(".refptr.{}", o.name_of(os));
        let k = o.sym(&nm);
        if o.syms[k as usize].sec == ob::NOSEC {
            let at = o.define(k, ob::S_RELRO, 3, 8, 0);
            o.pad_to(ob::S_RELRO, at + 8);
            o.reloc(ob::S_RELRO, x::R_ABS64, at as u32, os, 0);
        }
        return k;
    }

    fn reloc_rip(self: &mut Self, kind: u8, sym: u32, addend: i64) {
        let at = self.c.rip_at;
        let end = self.c.len();
        self.cr.rels.push(CRel { at: at, kind: kind, sym: sym, addend: addend - (end - at) as i64 });
    }

    fn upper_clear(self: &mut Self) {
        if self.ymm {
            self.c.vzeroupper();
        }
    }

    fn guard(self: &mut Self, r: u8) {
        if !self.win {
            self.c.mark_written(bit(r));
            self.c.byte(0x64);
            self.c.byte(0x48 | (r as u32 >> 3 & 1) << 2);
            self.c.byte(0x8B);
            self.c.byte((r as u32 & 7) << 3 | 4);
            self.c.byte(0x25);
            self.c.d32(0x28);
            return;
        }
        let os = self.cr.obj().sym("__stack_chk_guard");
        let rp = self.refptr(os);
        self.c.rm(0, 0x8B, true, r, x::rip(), false);
        self.reloc_rip(x::R_PC32, rp, 0);
        self.c.load(8, false, r, x::at(r, 0));
    }

    fn asm_text(self: &mut Self, text: str) bool {
        let mut rels = Vector::<asmr::InlRel>::new();
        let mut e = String::new();
        if !asmr::Asm::inline_x64(text, false, &mut self.c.b, &mut rels, &mut e) {
            self.cr.err.format_into("inline assembly: {}", e.as_str());
            return false;
        }
        for k in 0..rels.len() {
            let s = self.cr.obj().sym(&rels[k].name);
            self.cr.rels.push(CRel { at: rels[k].at, kind: rels[k].kind, sym: s, addend: rels[k].addend });
        }
        return true;
    }

    fn naked(self: &mut Self, s: u32) bool {
        let b = self.cr.b();
        let p = self.cr.p();
        let mut all = String::new();
        for i in 0..b.insts.len() {
            if b.insts[i].op != O_ASM {
                continue;
            }
            if all.len() != 0 {
                all.push_byte(b'\n');
            }
            all.push_str(p.spell(p.msgs[b.msgs[asm_template(b, b.insts[i].c) as usize] as usize]));
        }
        if all.len() != 0 && !self.asm_text(&all) {
            return false;
        }
        let ps = p.syms[s as usize];
        let cold = self.cold_text();
        let o = self.cr.obj();
        let k2 = o.sym(p.spell(ps.name));
        let sec = place::text_section(o, p, ps, cold);
        if sec == ob::NOSEC {
            return self.cr.refuse("too many sections");
        }
        let fl = place::func_flags(ps, !self.cr.local, true);
        let at = o.define(k2, sec, 4, self.c.len(), fl);
        o.put(sec, self.c.b[0..self.c.b.len()]);
        for q in 0..self.cr.rels.len() {
            let rl = self.cr.rels[q];
            o.reloc(sec, rl.kind, at as u32 + rl.at, rl.sym, rl.addend);
        }
        return true;
    }

    fn cut(self: &mut Self, n: usize) {
        self.c.b.truncate(n);
        self.c.rec_cut(n as u32);
    }
}

const fn copy_differs(b: &Body, t: Inst, f: u32) u32 {
    if is_vec(t.ty) {
        return 0;
    }
    if (f & CPU_POPCNT) != 0 && t.op == O_POPCNT {
        return 13;
    }
    if (f & CPU_FMA) != 0 && t.op == O_FMA {
        return 20;
    }
    if (f & CPU_LZCNT) != 0 && t.op == O_CLZ {
        return 3;
    }
    if (f & CPU_BMI1) == 0 {
        return 0;
    }
    if t.op == O_CTZ {
        return 2;
    }
    if t.op != O_AND && t.op != O_XOR {
        return 0;
    }
    let (kind, _s, _x) = lv::bls_parts(b, t);
    if kind != 0 {
        return 1;
    }
    for q in 0..2u32 {
        let v = ast::pick(q == 0, t.a, t.b);
        if t.op == O_AND && v != VNONE && (v & (VPARAM | VFLAG)) == 0 && b.insts[v as usize].op == O_NOT {
            return 1;
        }
    }
    return 0;
}

extend Gen {
    /// Compile package function symbol `s` into `self.cr.o`; return false with `self.cr.err` on refusal. Emits multiversion CPU dispatchers and `.l<k>`/`.base` copies when applicable.
    pub(package) fn func(self: &mut Self, s: u32, local: bool) bool {
        self.last_ipra = ~0u64;
        let p = self.cr.p();
        let b = &p.bodies[p.syms[s as usize].def as usize];
        self.disp_lv = inl::dispatch_of(p, b, true, &mut self.disp);
        self.disp_os.truncate(0);
        if self.disp.len() != 0 {
            self.disp_body = b.compact();
            place::strip_dispatch(&mut self.disp_body, self.disp.len());
            self.base = true;
            let ok = self.func_body(s, local);
            self.base = false;
            for q in 0..self.disp.len() {
                let d = self.disp[q];
                let os = self.cr.osym_of(d as u32);
                self.disp_os.push(d & ~0xFFFFFFFFu64 | os as u64);
            }
            let ly = p.syms[self.cr.b().syms[self.disp_lv as usize] as usize];
            let lo = self.cr.osym_of(self.disp_lv);
            return ok && self.dispatcher(s, local, lo, !ly.ext && !(p.pic && ly.linkage == SL_GLOBAL));
        }
        let mut lv = replace(&mut self.copies, Vector::<u32>::new());
        if b.naked || b.sig == NONE || !place::preserve_most(p, s, b.pool[b.sig as usize + 1]) {
            place::copy_levels(p, b, copy_differs, &mut lv);
        }
        if lv.len() == 0 {
            self.copies = lv;
            return self.func_body(s, local);
        }
        let mut ok = true;
        for q in 0..lv.len() {
            self.cr.copy_k = lv[q];
            ok = ok && self.func_body(s, local);
        }
        self.cr.copy_k = 0;
        self.disp_body = b.compact();
        self.base = true;
        ok = ok && self.func_body(s, local);
        self.base = false;
        let nm = p.spell(p.syms[s as usize].name);
        let mut q = lv.len();
        while q > 0 {
            q -= 1;
            let os = self.cr.obj().sym(format("{}.l{}", nm, lv[q]).as_str());
            self.disp_os.push(lv[q] as u64 << 32 | os as u64);
        }
        self.copies = lv;
        let lo = self.cr.obj().sym("__sc_simd_lv");
        return ok && self.dispatcher(s, local, lo, false);
    }

    fn dispatcher(self: &mut Self, s: u32, local: bool, lo: u32, direct: bool) bool {
        self.c.clear();
        self.cr.rels.truncate(0);
        let p = self.cr.p();
        let r = ast::pick(is_pm_sym(p, s), x::RAX, S1);
        if !direct {
            if self.win {
                let rp = self.refptr(lo);
                self.c.rm(0, 0x8B, true, r, x::rip(), false);
                self.reloc_rip(x::R_PC32, rp, 0);
            } else {
                self.c.rm(0, 0x8B, true, r, x::rip(), false);
                self.reloc_rip(x::R_REX_GOTPCRELX, lo, 0);
            }
        }
        for q in 0..self.disp_os.len() {
            let d = self.disp_os[q];
            if direct {
                self.c.byte(0x80);
                self.c.byte(0x3D);
                let at = self.c.len();
                self.c.d32(0);
                self.cr.rels.push(CRel { at: at, kind: x::R_PC32, sym: lo, addend: -5 });
            } else {
                if r >= 8 {
                    self.c.byte(0x41);
                }
                self.c.byte(0x80);
                self.c.byte(0x38 | r & 7);
            }
            self.c.byte((d >> 32) as u8);
            self.c.byte(0x0F);
            self.c.byte(ast::pick((d >> 40 & 1) != 0, 0x84u8, 0x83u8));
            let at = self.c.len();
            self.c.d32(0);
            self.cr.rels.push(CRel { at: at, kind: x::R_PLT32, sym: d as u32, addend: -4 });
        }
        let ps = p.syms[s as usize];
        let base = format("{}.base", p.spell(ps.name));
        let bs = self.cr.obj().sym(&base);
        self.tail_jump(bs, false);
        let o = self.cr.obj();
        let k2 = o.sym(p.spell(ps.name));
        let sec = place::text_section(o, p, ps, self.cold_text());
        if sec == ob::NOSEC {
            return self.cr.refuse("too many sections");
        }
        let fl = place::func_flags(ps, !local, true);
        let size = self.c.len();
        let at = o.define(k2, sec, 4, size, fl);
        o.put(sec, self.c.b[0..self.c.b.len()]);
        for q in 0..self.cr.rels.len() {
            let r = self.cr.rels[q];
            o.reloc(sec, r.kind, at as u32 + r.at, r.sym, r.addend);
        }
        if !self.win {
            o.frames.push(ob::OFrame { sym: k2, size: size, cfi_at: o.cfi.len() as u32, cfi_len: 0 });
        }
        return true;
    }

    // Compile one LIR function body through CPU/ABI classification, liveness,
    // MIR instruction selection, greedy RA, post-RA peepholes, machine emission,
    // and final frame/unwind assembly (`finish`). Returns false if emission
    // refuses an unsupported frame shape.
    fn func_body(self: &mut Self, s: u32, local: bool) bool {
        self.self_sym = s;
        self.has_ind_call = false;
        self.noret_rels.truncate(0);
        self.cr.local = local;
        self.sc_self = self.sc_conv(s);
        let p = self.cr.p();
        let ps = p.syms[s as usize];
        self.cr.bp = if self.base {
            &self.disp_body
        } else {
            &p.bodies[ps.def as usize]
        };
        let b = self.cr.b();
        self.cpu = p.cpu_of(b);
        if self.cr.copy_k != 0 {
            self.cpu = self.cpu.with_flags(p.copy_flags[self.cr.copy_k as usize - 1]);
        }
        self.avx = self.cpu.vector >= 32;
        self.c.vex = self.avx;
        self.pro.vex = self.avx;
        self.z512 = self.cpu.vector == 64;
        self.cr.lv.fold_max = 0;
        self.pm = !b.naked && b.sig != NONE && place::preserve_most(p, s, b.pool[b.sig as usize + 1]);
        self.cold_fn = place::cold_abi(ps, p.spell(ps.name));
        self.sc_wide_self = !b.naked && b.sig != NONE && place::sc_wide_ret(p, s, b.pool[b.sig as usize + 1]);
        classify(self.win, self.sc_self, self.sc_wide_self, b, b.sig, self.cr.ptr, self.cr.vregs, &mut self.cr.self_lay);
        self.cr.lv.mem_params = 0;
        self.cr.lv.ret_regs = 32;
        if !self.cr.self_lay.unknown {
            for k in 0..self.cr.self_lay.locs.len().min(64) {
                let kd = self.cr.self_lay.locs[k].kind;
                if kd == ab::L_STACK || kd == ab::L_REF_REG || kd == ab::L_REF_STACK {
                    self.cr.lv.mem_params |= 1u64 << k as u64;
                }
            }
        }
        self.cr.lv.three = true;
        self.cr.lv.two = true;
        self.cr.lv.fold_ops = lv::FOLD_ADC | lv::FOLD_PAIR;
        self.cr.lv.pred_all = self.z512;
        self.cr.lv.evex_bcst = self.z512;
        self.cr.lv.pred_max = ast::pick(self.z512, 64u32, 16u32);
        intrin::of_symbols(self.cr.p(), b, "x86_64", &mut self.cr.itpl);
        if self.cpu.sse41 {
            intrin::x64_sse41(self.cr.p(), b, &mut self.cr.itpl);
        }
        fill(&mut self.cr.lay_at, ast::pick(self.win, 4usize, 2usize) * b.pool.len(), NONE);
        self.cr.nlay = 0;
        place::arg_relays_with(self, gen_cr_ref, gen_cr_mut, gen_lay_call);
        self.cr.prot = lver::protected(self.cr.p().protect, b);
        self.cr.opf = lv::op_flags(b);
        self.cr.lv.after.truncate(0);
        self.cr.lv.analyze(b);
        self.cr.lv.layout_only(b);
        place::held_params(b, &self.cr.self_lay, &mut self.cr.pheld);
        let allow_tail = p.tail || b.tail_call;
        let va = (self.cr.opf & lv::OP_VASTART) != 0;
        let tail_cand = !self.pm && allow_tail && !va && place::tail_candidate(b) && !lver::frame_escapes(
            p,
            b,
            &self.cr.pheld,
        );
        self.cr.tail_ok = tail_cand && !self.cr.prot && !self.cr.self_lay.unknown;
        self.cr.shrink = !self.pm && !self.cr.no_shrink && self.shrinkable();
        if self.cr.shrink {
            place::partition_after(&mut self.cr);
        }
        self.cr.shrink_bad = false;
        self.cr.eat.truncate(0);
        self.cr.efix.truncate(0);
        self.cr.erels.truncate(0);
        self.cr.fat = NONE;
        if self.cr.shrink {
            self.cr.lv.late.truncate(0);
        }
        self.cr.reset_body(48);
        self.c.clear();
        // Safety: `self.cr.pkg` remains valid between `new`/`rebind` and `unbind`.
        self.c.rec_ops = unsafe (*self.cr.pkg).tail;
        self.jt.truncate(0);
        self.cjt.truncate(0);
        self.stop = NONE;
        self.warm_sp = false;
        self.warm_fall = false;
        self.max_slot_align = 8;
        self.called = false;
        self.ymm = false;
        if b.naked {
            if b.sig != NONE && place::preserve_most(self.cr.p(), s, b.pool[b.sig as usize + 1]) {
                return self.cr.refuse("a naked function cannot be cold preserve-most");
            }
            return self.naked(s);
        }
        self.frame_layout();
        let asm_fp = (self.cr.opf & lv::OP_ASM) != 0 && place::asm_needs_fp(p, b, true);
        let omit = !self.pm && p.omit_fp && self.cr.max_align <= 16 && !asm_fp;
        self.fb = ast::pick(omit, x::IN, x::RBP);
        self.xfix = ast::pick(self.win, XFIX_WIN, XFIX_SYSV) | if omit {
            bit(x::RBP)
        } else {
            0
        };
        if self.win && (self.cr.max_align > 16 || (self.cr.opf & lv::OP_ASM) != 0) {
            self.xfix &= ~bit(15);
        }
        if self.cr.self_lay.unknown {
            return self.cr.refuse("the signature passes an aggregate whose C class is unknown");
        }
        self.cr.tail_ok = tail_cand && self.cr.canary < 0;
        let mcfg = xmir::MirCfg {
            sym: s,
            win: self.win,
            sc_self: self.sc_self,
            sc_wide_self: self.sc_wide_self,
            pm: self.pm,
            omit_fp: omit,
            avx: self.avx,
            cpu: self.cpu,
            fb: self.fb,
            max_align: self.cr.max_align,
            out_size: self.out_size,
            tail_ok: self.cr.tail_ok,
            opt_tail: p.tail,
            verify: self.cg_verify,
        };
        self.mir.mf.clear();
        self.populate_mir_ipra();
        if !xisel::lower(&mut self.cr, &mcfg, &mut self.mir.mf) {
            if self.cr.err.len() == 0 {
                return self.cr.refuse("x64mir lowering failed");
            }
            return false;
        }
        xisel::pre_ra_opt(&mut self.mir.mf, &mcfg);
        self.mir.ra_fn.clear();
        xisel::build_ra_func(&self.mir.mf, &mut self.mir.ra_fn);
        let ra_cfg = xmir::build_ra_config(&self.mir.mf, &mcfg);
        self.mir.ra_res.clear();
        if !gra::solve_with(&mut self.mir.ra_fn, &ra_cfg, &mut self.mir.ra_res, &mut self.mir.ra_sc) {
            return self.cr.refuse("x64mir greedy_ra failed");
        }
        if mcfg.verify {
            let vc = gra::verify_code(&self.mir.ra_fn, &self.mir.ra_res, &ra_cfg);
            if vc != 0 {
                self.cr.err.format_into("x64mir greedy_ra verification failed (code={})", vc);
                return false;
            }
        }
        if !xemit::apply_ra(&mut self.mir.mf, &self.mir.ra_res, &mcfg) {
            return self.cr.refuse("x64mir apply_ra failed");
        }
        xemit::post_ra_opt(&mut self.mir.mf, &mcfg);
        let mut mout = xmir::MirOut {
            called: false,
            has_ind_call: false,
            uses_ymm: false,
            warm_fall: false,
            stop: NONE,
            used_csr: 0,
            warm_csr: 0,
            spill_top: 0,
            frame_bytes: 0,
            max_slot_align: 8,
        };
        if !xemit::emit(
            &self.mir.mf,
            &mut self.cr,
            &mut self.c,
            &mut self.calls,
            &mut self.jt,
            &mut self.cjt,
            &mut self.mem_stubs,
            &mut self.noret_rels,
            &mcfg,
            &mut mout,
        ) {
            if self.cr.err.len() == 0 {
                return self.cr.refuse("x64mir emit failed");
            }
            return false;
        }
        self.cr.csr |= mout.used_csr & (self.xfix | self.vsave());
        let fb = mout.frame_bytes.max(self.out_size);
        if fb < self.cr.spill_base {
            self.cr.spill_base = fb;
        }
        self.cr.spill_top = if mout.frame_bytes > self.cr.spill_base {
            mout.frame_bytes - self.cr.spill_base
        } else {
            0
        };
        self.called = mout.called;
        self.has_ind_call = mout.has_ind_call;
        self.ymm = mout.uses_ymm;
        self.warm_fall = mout.warm_fall;
        self.max_slot_align = mout.max_slot_align;
        self.stop = mout.stop;
        if self.cr.shrink {
            let ra0 = self.cr.rare_at(self.c.len());
            let csr_m = self.xfix | self.vsave();
            let mut win_after_ok = true;
            if self.win {
                let mf = &self.mir.mf;
                let nb_m = mf.blocks.len();
                let mut fa_m = nb_m;
                for mb in 0..nb_m {
                    if (mf.blocks[mb].flags & xmir::MBF_AFTER) != 0 {
                        fa_m = mb;
                        break;
                    }
                }
                for mb in fa_m..nb_m {
                    let mbk = mf.blocks[mb];
                    if (mbk.flags & xmir::MBF_AFTER) == 0 {
                        win_after_ok = false;
                        break;
                    }
                    if mbk.succ0 != xmir::NONE_BLK && mbk.succ0 as usize < fa_m || mbk.succ1 != xmir::NONE_BLK && mbk.succ1 as usize < fa_m {
                        win_after_ok = false;
                        break;
                    }
                }
                if win_after_ok && fa_m < nb_m {
                    for mb in fa_m..nb_m {
                        let mbk = mf.blocks[mb];
                        let mut bi = mbk.hi as usize;
                        while bi > mbk.lo as usize {
                            bi -= 1;
                            let ins = mf.insts[bi];
                            if (ins.fl & xmir::MIF_DEAD) != 0 {
                                continue;
                            }
                            if ins.op == xmir::MI_JTBL && ins.imm_idx as usize < mf.jtbls.len() {
                                let jt = mf.jtbls[ins.imm_idx as usize];
                                if jt.def_blk != xmir::NONE_BLK && jt.def_blk as usize < fa_m {
                                    win_after_ok = false;
                                }
                                for k in jt.tgt_lo..jt.tgt_lo + jt.tgt_len {
                                    if mf.jt_targets[k as usize] as usize < fa_m {
                                        win_after_ok = false;
                                        break;
                                    }
                                }
                            }
                            break;
                        }
                        if !win_after_ok {
                            break;
                        }
                    }
                }
            }
            // If `shrink_split` forced a spill inside a warm loop, retry without shrink-wrapping so CSRs stay available.
            if self.mir.mf.shrink_split && self.mir.ra_res.spills > 0 {
                let mf = &self.mir.mf;
                let mut warm_loop_spill = false;
                for ei in 0..self.mir.ra_res.edits.len() {
                    let ed = self.mir.ra_res.edits[ei];
                    if ed.kind != gra::EDIT_RELOAD && ed.kind != gra::EDIT_STORE && ed.kind != gra::EDIT_STORE_BEFORE {
                        continue;
                    }
                    for mb in 0..mf.blocks.len() {
                        let mbk = mf.blocks[mb];
                        if (mbk.flags & xmir::MBF_AFTER) != 0 {
                            break;
                        }
                        if mbk.loop_depth > 0 && ed.inst >= mbk.lo && ed.inst < mbk.hi {
                            warm_loop_spill = true;
                            break;
                        }
                    }
                    if warm_loop_spill {
                        break;
                    }
                }
                if warm_loop_spill {
                    self.cr.no_shrink = true;
                    self.cr.again = true;
                    let ok = self.func_body(s, local);
                    self.cr.no_shrink = false;
                    return ok;
                }
            }
            if win_after_ok && self.cr.fat != NONE && (mout.warm_csr & csr_m) == 0 && self.c.call_at >= ra0 && (self.fb == x::IN || self.c.rbp_at >= ra0) {
                if self.c.stack_at < ra0 {
                    let csr_need = self.cr.csr != 0 || self.fb != x::IN;
                    let warm_local = self.cr.spill_base + self.cr.spill_top;
                    if csr_need && warm_local <= 3072 && self.cr.canary < 0 && self.cr.max_align <= 16 && !self.pm {
                        self.warm_sp = true;
                    } else {
                        self.cr.shrink = false;
                    }
                } else {
                    let nx = (self.cr.csr >> V0 & 0xFFFFu64).count_ones() as u32;
                    let max_local = (self.cr.spill_base + self.cr.spill_top + 15 & ~15u32) + 16 * nx + 8;
                    // Full shrink-wrap prologue runs on warm->framed edges where `r11` may be live; disable if `finish_in` would emit the `r11` stack-probe loop.
                    if max_local >= 4 * 4096 {
                        self.cr.shrink = false;
                    }
                }
            } else {
                self.cr.shrink = false;
            }
        }
        return self.finish(s);
    }

    fn shrinkable(self: &mut Self) bool {
        let b = self.cr.b();
        if self.cr.prot || self.cr.opf != 0 {
            return false;
        }
        for k in 0..b.slots.len() {
            if b.slots[k].align_log2 > 4 {
                return false;
            }
        }
        let mut framed = Vector::<bool>::new();
        framed.resize_default(b.blocks.len());
        let mut any = false;
        let mut warm = Vector::<u32>::new();
        let mut more = false;
        for i in 0..b.insts.len() {
            let t = b.insts[i];
            let d = self.cr.lv.def_blk[i];
            if d == NONE || self.cr.lv.pos[d as usize] == NONE {
                continue;
            }
            if !((self.calls(t) || t.op == O_PANIC) && !self.cr.mem_tail_shape(i as u32, t)) {
                continue;
            }
            if self.cr.tail_ok && (t.op == O_CALL || t.op == O_CALLIND) {
                let bk = b.blocks[d as usize];
                if i as u32 + 2 == bk.start + bk.len && b.insts[i + 1].op == O_RET && !(t.op == O_CALL && self.cr.intrinsic(
                    t.a,
                ).len() != 0) {
                    self.call_layout(t);
                    if !self.cr.lay.unknown && xisel::is_tail_shape(
                        b,
                        &self.cr,
                        self.win,
                        self.cr.tail_ok,
                        bk,
                        i as u32,
                        t,
                        &self.cr.lay,
                    ) {
                        continue;
                    }
                }
            }
            if !self.cr.lv.rare[d as usize] {
                if warm.len() as u32 < lv::WARM_CALLS {
                    warm.push(i as u32);
                } else {
                    more = true;
                }
            }
            framed[d as usize] = true;
            any = true;
        }
        if !any {
            return false;
        }
        let (ok, _) = place::shrink_eval(&mut self.cr, &framed, &warm, more, 1, false);
        if !ok {
            return false;
        }
        if self.win {
            let mut es = Vector::<u32>::new();
            for k in 0..b.blocks.len() {
                if !self.cr.lv.after[k] || self.cr.lv.pos[k] == NONE {
                    continue;
                }
                b.succ_edges(b.insts[(b.blocks[k].start + b.blocks[k].len - 1) as usize], &mut es);
                for e in 0..es.len() {
                    let tgt = b.edge_target(es[e]) as usize;
                    if !self.cr.lv.after[tgt] {
                        // Win64 SEH forbids framed->warm returns unless `pre_ra_shrink_split` can clone
                        // the warm exit block (`O_RET`/`O_UNREACHABLE`, including non-constant register
                        // returns) into `MBF_AFTER`.
                        let tbk = b.blocks[tgt];
                        let mut pure_ret = tbk.len >= 1 && tbk.len <= 8;
                        if pure_ret {
                            let ti = b.insts[(tbk.start + tbk.len - 1) as usize];
                            if ti.op != O_RET && ti.op != O_UNREACHABLE {
                                pure_ret = false;
                            } else {
                                for j in tbk.start..tbk.start + tbk.len - 1 {
                                    let opj = b.insts[j as usize].op;
                                    if opj == O_CALL || opj == O_CALLIND || opj == O_PANIC || opj == O_ASM || opj == O_SYS || opj == O_STORE || opj == O_ASTORE || opj == O_ARMW || opj == O_ACAS || opj == O_FENCE || opj == O_MEMCPY || opj == O_MEMSET || opj == O_VAARG || opj == O_VASTART {
                                        pure_ret = false;
                                        break;
                                    }
                                }
                            }
                        }
                        if !pure_ret {
                            self.cr.lv.after.truncate(0);
                            return false;
                        }
                    }
                }
            }
        }
        return true;
    }

    fn frame_layout(self: &mut Self) {
        let b = self.cr.b();
        let mut min_out: u32 = 0;
        if self.win {
            let mut win_calls = self.cr.prot || (self.cr.opf & (lv::OP_ASM | lv::OP_VASTART | lv::OP_SYS)) != 0;
            if !win_calls {
                for q in 0..self.cr.lv.order.len() {
                    let bk = b.blocks[self.cr.lv.order[q] as usize];
                    for i in bk.start..bk.start + bk.len {
                        let t = b.insts[i as usize];
                        let is_intrin = t.op == O_CALL && (self.cr.intrinsic(t.a).len() != 0 || self.float_fn(t.a).0 != FF_NONE);
                        if !is_intrin && self.cr.tail_ok && (t.op == O_CALL || t.op == O_CALLIND) && i + 2 == bk.start + bk.len && b.insts[i as usize + 1].op == O_RET {
                            self.call_layout(t);
                            if !self.cr.lay.unknown && xisel::is_tail_shape(
                                b,
                                &self.cr,
                                self.win,
                                self.cr.tail_ok,
                                bk,
                                i,
                                t,
                                &self.cr.lay,
                            ) {
                                continue;
                            }
                        }
                        if t.op == O_CALLIND || t.op == O_PANIC || t.op == O_VAARG || !is_intrin && (t.op == O_CALL || self.calls(
                            t,
                        )) {
                            win_calls = true;
                            break;
                        }
                    }
                    if win_calls {
                        break;
                    }
                }
            }
            if win_calls {
                min_out = 32;
            }
        }
        let mut a16 = replace(&mut self.a16, Vector::<bool>::new());
        fill(&mut a16, b.slots.len(), false);
        let mut out: u32 = 0;
        let mut req_align: u32 = 16;
        if b.sig != NONE && !self.cr.self_lay.unknown {
            let np0 = b.pool[b.sig as usize];
            for k in 0..np0 {
                let pt0 = b.pool[(b.sig + 3 + k) as usize];
                if (pt0 & AGG) != 0 && self.cr.self_lay.locs[k as usize].kind == ab::L_REG {
                    let (_, pal) = ab::size_align(b, pt0, 8);
                    if pal > req_align {
                        req_align = pal;
                    }
                }
            }
        }
        for q in 0..self.cr.lv.order.len() {
            let bk = b.blocks[self.cr.lv.order[q] as usize];
            for k in bk.start..bk.start + bk.len {
                let t = b.insts[k as usize];
                if t.op == O_CALL && self.cr.intrinsic(t.a).len() == 0 || t.op == O_CALLIND {
                    self.call_layout(t);
                    if self.cr.lay.unknown {
                        let _ = self.cr.refuse("a call passes an aggregate whose C class is unknown");
                    }
                    if self.cr.tail_ok && !self.cr.lay.unknown && xisel::is_tail_shape(
                        b,
                        &self.cr,
                        self.win,
                        self.cr.tail_ok,
                        bk,
                        k,
                        t,
                        &self.cr.lay,
                    ) {
                        continue;
                    }
                    if self.cr.lay.stack_bytes > out {
                        out = self.cr.lay.stack_bytes;
                    }
                    for j in 0..b.pool[t.b as usize] {
                        let v = b.pool[(t.c + j) as usize];
                        let kd = self.cr.lay.locs[j as usize].kind;
                        let pt = b.pool[(t.b + 3 + j) as usize];
                        if !self.win && kd == ab::L_STACK {
                            let (_, pal) = ab::size_align(b, pt, 8);
                            if pal > req_align {
                                req_align = pal;
                            }
                        }
                        if (kd == ab::L_REF_REG || kd == ab::L_REF_STACK) && (pt & AGG) != 0 && ab::int128(
                            b,
                            (pt & ~AGG) as usize,
                        ) && (v & (VPARAM | VFLAG)) == 0 && b.insts[v as usize].op == O_SLOTADDR {
                            a16[b.insts[v as usize].a as usize] = true;
                        }
                    }
                }
            }
        }
        if out < min_out {
            out = min_out;
        }
        self.cr.max_align = 16;
        self.cr.sret_off = -1;
        fill(&mut self.cr.rload, b.insts.len(), 0);
        if b.slots.len() != 0 {
            place::slot_uses(b, &self.cr.lv, &mut self.cr.suse);
            for i in 0..b.insts.len() as u32 {
                let t = b.insts[i as usize];
                if (t.op == O_CALL || t.op == O_CALLIND) && (b.pool[t.b as usize + 2] & AGG) != 0 {
                    self.call_layout(t);
                    self.cr.rload[i as usize] = place::result_loads(
                        b,
                        &self.cr.lv,
                        &self.cr.lay,
                        self.cr.ptr,
                        &self.cr.suse,
                        i,
                    );
                }
            }
        }
        place::plan_asm_outs(&mut self.cr, true);
        let at0 = place::slot_layout(&mut self.cr, out, a16[0..a16.len()]);
        if req_align > self.cr.max_align {
            self.cr.max_align = req_align;
        }
        self.a16 = a16;
        self.out_size = out;
        let at = place::frame_canary(&mut self.cr, at0);
        self.cr.spill_base = at + 15 & ~15u32;
        self.cr.spill_top = 0;
    }

    /// Emit cold-text preemption tick thunks (`__sc_tk.*`) preserving caller-saved GP (and optionally XMM) registers so callers lose only `r10`/`r11`.
    pub(package) fn tick_thunks(self: &mut Self) {
        let win = self.win;
        let cold = self.cold_text();
        gc::tick_thunks(self.cr.obj(), win, cold, tick_thunk);
    }
    fn tail_jump(self: &mut Self, os: u32, seh_epi: bool) {
        if os >= TAIL_MEM && os < TAIL_REG {
            let ok = xemit::emit_tail_mem(&self.mir.mf, &mut self.cr, &mut self.c, os - TAIL_MEM);
            assert(ok, "x64gen: valid TAIL_MEM");
            return;
        }
        if os == NONE || os >= TAIL_REG {
            let jr = jmp_reg(ast::pick(os == NONE, S1, os as u8), seh_epi);
            let n: u32 = ast::pick(jr[0] != 0xFF, 3, 2);
            for k in 0..n {
                self.c.byte(jr[k as usize]);
            }
            return;
        }
        self.c.byte(0xE9);
        let at = self.c.len();
        self.c.d32(0);
        self.cr.rels.push(CRel { at: at, kind: x::R_PLT32, sym: os, addend: -4 });
    }

    fn drop_jump(self: &mut Self, at: u32) {
        for k in 0..self.c.jumps.len() {
            if self.c.jumps[k] == at {
                let _ = self.c.jumps.remove(k);
                return;
            }
        }
        assert(false, "x64gen: a dropped jump is a jump");
    }

    fn epi_reached(self: &Self, sw: bool, ra: u32, body_n: u32, short: bool, thru: &mut Map<u32, u32>) bool {
        for q in 0..self.cr.epi.len() {
            if !(sw && self.cr.epi[q] < ra) && !short {
                return true;
            }
        }
        thru.clear();
        for q in 0..self.cr.fix.len() {
            let at = (self.cr.fix[q] >> 32) as u32;
            if self.c.b[at as usize - 1] == 0xE9 {
                thru.insert(at - 1, self.cr.blk_at[(self.cr.fix[q] as u32) as usize]);
            }
        }
        for q in 0..self.cr.fix.len() + self.jt.len() {
            let (at, k) = self.branch_of(q);
            if sw && at < ra || k == NONE {
                continue;
            }
            let mut to = self.cr.blk_at[k as usize];
            for _ in 0..8 {
                switch thru.get(&to) {
                    Some(x) => {
                        to = *x;
                    },
                    None => {
                        break;
                    },
                }
            }
            if to >= body_n {
                return true;
            }
        }
        return false;
    }

    const fn branch_of(self: &Self, q: usize) (u32, u32) {
        if q < self.cr.fix.len() {
            return ((self.cr.fix[q] >> 32) as u32, self.cr.fix[q] as u32);
        }
        let (_, _, from, to) = self.jt[q - self.cr.fix.len()];
        return (from, ast::pick((to & JT_CODE) != 0, NONE, to));
    }

    fn postcfg_merge_tails(self: &mut Self) {
        // Safety: `self.cr.pkg` remains valid between `new`/`rebind` and `unbind`.
        let p = unsafe &*self.cr.pkg;
        let body_n = self.c.len();
        if !p.tail || p.debug || self.cr.shrink || self.pm || self.cr.canary >= 0 || self.c.dead.len() != 0 || self.jt.len() != 0 || self.cjt.len() != 0 || (self.cr.opf & lv::OP_ASM) != 0 || body_n < 16 || body_n > 128000 {
            return;
        }
        self.c.rec_flush(body_n);
        let mut raw_nops = self.c.ops.len();
        while raw_nops > 0 && self.c.ops[raw_nops - 1].end > body_n {
            raw_nops -= 1;
        }
        if raw_nops < 2 {
            return;
        }
        if self.cr.fix.len() == 0 && self.cr.epi.len() == 0 {
            let mut nret: u32 = 0;
            for i in 0..raw_nops {
                if (self.c.ops[i].fl & x::XOP_RET) != 0 {
                    nret += 1;
                    if nret >= 2 {
                        break;
                    }
                }
            }
            if nret < 2 {
                return;
            }
        }
        self.postcfg_merge_tails_body(body_n, raw_nops);
    }

    // Deduplicate identical trailing instruction sequences across blocks that
    // converge on the same successor (`jmp` or epilogue) by rewriting one tail
    // into a `jmp rel32` to the shared suffix. Respects relocations, inline-asm
    // anchors, and 2-byte backward-branch spans, then compacts the byte buffer
    // and remaps all block, fixup, relocation, and debug-line offsets.
    @noinline
    fn postcfg_merge_tails_body(self: &mut Self, body_n: u32, raw_nops: usize) {
        // Phase 1: mark pinned byte ranges (relocs, inline-asm, jumps, short back-edges)
        // and collect every valid branch target offset.
        let mut pinned = Vector::<bool>::new();
        fill(&mut pinned, body_n as usize + 1, false);
        for q in 0..self.cr.rels.len() {
            let at = self.cr.rels[q].at as usize;
            if at < body_n as usize {
                pinned[at] = true;
            }
        }
        for q in 0..self.c.in_at.len() {
            let at = self.c.in_at[q] as usize;
            if at < body_n as usize {
                pinned[at] = true;
            }
        }
        for q in 0..self.c.jumps.len() {
            let at = self.c.jumps[q] as usize;
            if at < body_n as usize {
                pinned[at] = true;
            }
        }
        let mut is_target = Vector::<bool>::new();
        fill(&mut is_target, body_n as usize + 1, false);
        is_target[0] = true;
        for k in 0..self.cr.blk_at.len() {
            let at = self.cr.blk_at[k];
            if at != NONE && at <= body_n {
                is_target[at as usize] = true;
            }
        }
        let mut known_j = Vector::<u32>::with_capacity(self.cr.fix.len() + self.cr.epi.len() + self.cr.tails.len());
        self.collect_known_jumps(&mut known_j);
        let mut intern_j = Vector::<u32>::new();
        for ji in 0..self.c.jumps.len() {
            let j = self.c.jumps[ji];
            if j + 4 <= body_n && known_j.binary_search(&j).is_err() {
                intern_j.push(j);
                let disp = x::read32(&self.c.b, j) as i32;
                let tgt = (j as i64 + 4 + disp as i64) as u32;
                if tgt <= body_n {
                    is_target[tgt as usize] = true;
                }
            }
        }
        if self.stop != NONE && self.stop <= body_n {
            is_target[self.stop as usize] = true;
        }
        for i in 0..raw_nops {
            let op = self.c.ops[i];
            if (op.fl & x::XOP_JBACK) != 0 && op.end - op.at == 2 {
                let to = op.disp as u32;
                if to <= body_n {
                    is_target[to as usize] = true;
                    let hi = op.end.min(body_n);
                    for b in to as usize..hi as usize {
                        pinned[b] = true;
                    }
                }
            }
        }
        let mut ops = Vector::<x::XOp>::with_capacity(raw_nops + 8);
        for i in 0..raw_nops {
            let mut cur = self.c.ops[i];
            if (cur.fl & x::XOP_UNK) != 0 && cur.end > cur.at + 1 {
                let mut pos = cur.at + 1;
                while pos < cur.end {
                    if is_target[pos as usize] {
                        let mut head = cur;
                        head.end = pos;
                        ops.push(head);
                        cur.at = pos;
                    }
                    pos += 1;
                }
            }
            ops.push(cur);
        }
        let nops = ops.len();
        if nops < 4 {
            return;
        }
        let mut op_ok = Vector::<bool>::with_capacity(nops);
        let mut op_hash = Vector::<u64>::with_capacity(nops);
        for i in 0..nops {
            let op = ops[i];
            let mut ok = op.at < op.end && op.end <= body_n && (op.fl & (x::XOP_CALL | x::XOP_JMP | x::XOP_JCC | x::XOP_RET | x::XOP_NORET)) == 0;
            if ok {
                for b in op.at as usize..op.end as usize {
                    if pinned[b] || b > op.at as usize && is_target[b] {
                        ok = false;
                        break;
                    }
                }
            }
            op_ok.push(ok);
            let mut h: u64 = op.end - op.at;
            if ok {
                for b in op.at as usize..op.end as usize {
                    h = h.wrapping_mul(0x9E3779B97F4A7C15u64) ^ self.c.b[b] as u64;
                }
            }
            op_hash.push(h);
        }
        let mut fix_by_disp = Map::<u32, u32>::new();
        for q in 0..self.cr.fix.len() {
            let at = (self.cr.fix[q] >> 32) as u32;
            if at >= 1 && at + 4 <= body_n && self.c.b[(at - 1) as usize] == 0xE9 {
                fix_by_disp.insert(at, q as u32);
            }
        }
        let mut epi_by_disp = Map::<u32, u32>::new();
        for q in 0..self.cr.epi.len() {
            let at = self.cr.epi[q];
            if at >= 1 && at + 4 <= body_n && self.c.b[(at - 1) as usize] == 0xE9 {
                epi_by_disp.insert(at, q as u32);
            }
        }
        let mut c_info = Vector::<u64>::new();
        let mut c_tkey = Vector::<u64>::new();
        let mut buckets = Map::<u64, u32>::new();
        let mut locked = Vector::<bool>::new();
        fill(&mut locked, nops, false);
        for k in 0..self.cr.blk_at.len() {
            let at = self.cr.blk_at[k];
            if at != NONE && at > 0 && at < body_n {
                let bi = x64_find_op(&ops, at);
                if bi != NONE && bi > 0 && op_ok[bi as usize - 1] && ops[bi as usize - 1].end == at {
                    let tkey = 1u64 << 60 | k as u64;
                    let bkey = pcfg::tail_bkey(tkey, op_hash[bi as usize - 1], 0);
                    pcfg::tail_push(&mut c_info, &mut c_tkey, &mut buckets, bkey, tkey, bi, true);
                }
            }
        }
        if nops > 0 && op_ok[nops - 1] && ops[nops - 1].end == body_n {
            let tkey = 2u64 << 60;
            let bkey = pcfg::tail_bkey(tkey, op_hash[nops - 1], 0);
            pcfg::tail_push(&mut c_info, &mut c_tkey, &mut buckets, bkey, tkey, nops as u32, true);
        }
        let mut merges = Vector::<(u32, u32, u32, u64)>::new();
        for i in 1..nops {
            let op = ops[i];
            if locked[i] {
                continue;
            }
            let mut tkey: u64 = 0;
            let mut rec_tag: u64 = 0;
            if (op.fl & x::XOP_JMP) != 0 && op.end - op.at == 5 && self.c.b[op.at as usize] == 0xE9 {
                let disp = op.at + 1;
                if let Some(fq) = fix_by_disp.get(&disp) {
                    let tgt_blk = (self.cr.fix[(*fq) as usize] & 0xFFFFFFFF) as u32;
                    tkey = 1u64 << 60 | tgt_blk as u64;
                    rec_tag = *fq;
                } else if let Some(eq) = epi_by_disp.get(&disp) {
                    tkey = 2u64 << 60;
                    rec_tag = 1u64 << 63 | (*eq) as u64;
                } else {
                    continue;
                }
            } else if (op.fl & x::XOP_RET) != 0 && op.end - op.at == 1 && self.c.b[op.at as usize] == 0xC3 {
                tkey = 3u64 << 60;
                rec_tag = 3u64 << 62;
            } else {
                continue;
            }
            if !op_ok[i - 1] || is_target[op.at as usize] {
                continue;
            }
            let bkey = pcfg::tail_bkey(tkey, op_hash[i - 1], 0);
            let mut best_b: u32 = NONE;
            let mut best_fall = false;
            let mut best_cnt: usize = 0;
            let mut best_bytes: u32 = 0;
            if let Some(h0) = buckets.get(&bkey) {
                let mut cur = *h0;
                for _ in 0..16u32 {
                    if cur == pcfg::TAIL_END {
                        break;
                    }
                    let info = c_info[cur as usize];
                    if c_tkey[cur as usize] == tkey {
                        let bi = (info >> 32) as usize;
                        let is_fall = (info >> 31 & 1) != 0;
                        let b_ok = if is_fall {
                            bi > 0 && !locked[bi - 1]
                        } else {
                            bi < i && !locked[bi]
                        };
                        if bi != i && b_ok {
                            let mut ia = i;
                            let mut ib = bi;
                            let mut cnt: usize = 0;
                            let mut nbytes: u32 = 0;
                            while ia > 0 && ib > 0 && cnt < 32 {
                                ia -= 1;
                                ib -= 1;
                                if ia == ib || locked[ia] || locked[ib] || !op_ok[ia] || !op_ok[ib] || op_hash[ia] != op_hash[ib] {
                                    break;
                                }
                                let oa = ops[ia];
                                let ob = ops[ib];
                                let b_next_at = if ib + 1 < nops {
                                    ops[ib + 1].at
                                } else {
                                    body_n
                                };
                                if oa.end - oa.at != ob.end - ob.at || oa.end != ops[ia + 1].at || ob.end != b_next_at {
                                    break;
                                }
                                if cnt != 0 && (is_target[ops[ia + 1].at as usize] || is_target[b_next_at as usize]) {
                                    break;
                                }
                                let mut eq_b = true;
                                for k in 0..(oa.end - oa.at) as usize {
                                    if self.c.b[oa.at as usize + k] != self.c.b[ob.at as usize + k] {
                                        eq_b = false;
                                        break;
                                    }
                                }
                                if !eq_b {
                                    break;
                                }
                                cnt += 1;
                                nbytes += oa.end - oa.at;
                            }
                            if cnt >= 1 && nbytes >= 6 && nbytes > best_bytes {
                                let a_start = i - cnt;
                                let b_start = bi - cnt;
                                let b_end = if is_fall {
                                    bi - 1
                                } else {
                                    bi
                                };
                                if i < b_start || a_start > b_end {
                                    best_b = bi as u32;
                                    best_fall = is_fall;
                                    best_cnt = cnt;
                                    best_bytes = nbytes;
                                }
                            }
                        }
                    }
                    cur = (info & pcfg::TAIL_END as u64) as u32;
                }
            }
            if best_b != NONE {
                let a_start = i - best_cnt;
                let b_start = best_b as usize - best_cnt;
                let b_lock_hi = if best_fall {
                    best_b as usize
                } else {
                    best_b as usize + 1
                };
                for k in b_start..b_lock_hi {
                    locked[k] = true;
                }
                for k in a_start..i + 1 {
                    locked[k] = true;
                }
                merges.push((a_start as u32, i as u32, ops[b_start].at, rec_tag));
                continue;
            }
            pcfg::tail_push(&mut c_info, &mut c_tkey, &mut buckets, bkey, tkey, i as u32, false);
        }
        if merges.len() == 0 {
            return;
        }
        // Phase 2: compact the code buffer by replacing merged suffixes with `jmp rel32`
        // stubs and remapping every offset table (`blk_at`, `fix`, `epi`, `rels`, `rows`).
        let mut cut_at = Vector::<u32>::new();
        fill(&mut cut_at, body_n as usize, NONE);
        let mut dead_fix = Vector::<bool>::new();
        fill(&mut dead_fix, self.cr.fix.len(), false);
        let mut dead_epi = Vector::<bool>::new();
        fill(&mut dead_epi, self.cr.epi.len(), false);
        let mut dead_jmp = Vector::<u32>::new();
        for m in 0..merges.len() {
            let (a_start, a_jmp, _, rtag) = merges[m];
            let lo = ops[a_start as usize].at;
            cut_at[lo as usize] = m as u32;
            if rtag != 3u64 << 62 {
                dead_jmp.push(ops[a_jmp as usize].at + 1);
                if (rtag & 1u64 << 63) != 0 {
                    dead_epi[(rtag & 0x7FFFFFFFFFFFFFFFu64) as usize] = true;
                } else {
                    dead_fix[rtag as usize] = true;
                }
            }
        }
        dead_jmp.sort();
        let mut nb = Vector::<u8>::with_capacity(body_n as usize);
        let mut bmap = Vector::<u32>::new();
        fill(&mut bmap, body_n as usize + 1, 0u32);
        let mut new_fix_pairs = Vector::<(u32, u32)>::with_capacity(merges.len());
        let mut pos: u32 = 0;
        while pos < body_n {
            let mid = cut_at[pos as usize];
            if mid != NONE {
                let (_, a_jmp, b_byte, _) = merges[mid as usize];
                let hi = ops[a_jmp as usize].end;
                let npos = nb.len() as u32;
                for x in pos..hi {
                    bmap[x as usize] = npos;
                }
                nb.push(0xE9);
                let ndisp = nb.len() as u32;
                nb.push(0);
                nb.push(0);
                nb.push(0);
                nb.push(0);
                new_fix_pairs.push((ndisp, b_byte));
                pos = hi;
            } else {
                bmap[pos as usize] = nb.len() as u32;
                nb.push(self.c.b[pos as usize]);
                pos += 1;
            }
        }
        bmap[body_n as usize] = nb.len() as u32;
        for ji in 0..intern_j.len() {
            let j = intern_j[ji];
            let disp = x::read32(&self.c.b, j) as i32;
            let tgt = (j as i64 + 4 + disp as i64) as u32;
            let nj = bmap[j as usize];
            let nt = bmap[tgt as usize];
            let nd = (nt as i64 - (nj as i64 + 4)) as i32;
            nb[nj as usize] = nd as u8;
            nb[nj as usize + 1] = (nd >> 8) as u8;
            nb[nj as usize + 2] = (nd >> 16) as u8;
            nb[nj as usize + 3] = (nd >> 24) as u8;
        }
        for k in 0..self.cr.blk_at.len() {
            let at = self.cr.blk_at[k];
            if at != NONE && at <= body_n {
                self.cr.blk_at[k] = bmap[at as usize];
            }
        }
        let mut wf: usize = 0;
        for q in 0..self.cr.fix.len() {
            if dead_fix[q] {
                continue;
            }
            let f = self.cr.fix[q];
            let at = (f >> 32) as u32;
            self.cr.fix[wf] = bmap[at as usize] as u64 << 32 | f & 0xFFFFFFFF;
            wf += 1;
        }
        self.cr.fix.truncate(wf);
        let mut we: usize = 0;
        for q in 0..self.cr.epi.len() {
            if dead_epi[q] {
                continue;
            }
            self.cr.epi[we] = bmap[self.cr.epi[q] as usize];
            we += 1;
        }
        self.cr.epi.truncate(we);
        let mut wj: usize = 0;
        for ji in 0..self.c.jumps.len() {
            let j = self.c.jumps[ji];
            if dead_jmp.binary_search(&j).is_ok() {
                continue;
            }
            self.c.jumps[wj] = bmap[j as usize];
            wj += 1;
        }
        self.c.jumps.truncate(wj);
        for m in 0..new_fix_pairs.len() {
            let (ndisp, b_byte) = new_fix_pairs[m];
            let new_blk = self.cr.blk_at.len() as u32;
            self.cr.blk_at.push(bmap[b_byte as usize]);
            self.cr.fix.push(ndisp as u64 << 32 | new_blk as u64);
            self.c.jumps.push(ndisp);
        }
        self.c.jumps.sort();
        if self.cr.epi.len() > 1 {
            self.cr.epi.sort();
        }
        for q in 0..self.cr.tails.len() {
            let t = self.cr.tails[q];
            let at = (t >> 32) as u32 & 0x7FFFFFFFu32;
            self.cr.tails[q] = t & TAIL_YMM | bmap[at as usize] as u64 << 32 | t & 0xFFFFFFFF;
        }
        for q in 0..self.cr.rels.len() {
            let at = self.cr.rels[q].at;
            if at <= body_n {
                self.cr.rels.index_mut(q).at = bmap[at as usize];
            }
        }
        for q in 0..self.cr.rows.len() {
            let r = self.cr.rows[q];
            let at = (r >> 32) as u32;
            if at <= body_n {
                self.cr.rows[q] = bmap[at as usize] as u64 << 32 | r & 0xFFFFFFFF;
            }
        }
        for q in 0..self.c.in_at.len() {
            let at = self.c.in_at[q];
            if at <= body_n {
                self.c.in_at[q] = bmap[at as usize];
            }
        }
        if self.stop != NONE && self.stop <= body_n {
            self.stop = bmap[self.stop as usize];
        }
        self.c.b = nb;
    }

    // Reorder emitted x86-64 machine-code chains via `postcfg::plan_order` to
    // increase fall-throughs and group cold blocks after hot paths. Only splits
    // at unconditional `jmp rel32` / indirect jump-table endings and remaps all
    // block, jump, relocation, debug-line, and jump-table offsets in one pass.
    fn postcfg_reorder(self: &mut Self) bool {
        // Safety: `self.cr.pkg` remains valid between `new`/`rebind` and `unbind`.
        let p = unsafe &*self.cr.pkg;
        let body_n = self.c.len();
        if !p.tail || p.debug || self.cr.shrink || self.pm || self.cr.canary >= 0 || self.c.dead.len() != 0 || (self.cr.opf & lv::OP_ASM) != 0 || body_n < 16 || body_n > 128000 {
            return false;
        }
        for q in 0..self.jt.len() {
            if (self.jt[q].3 & JT_CODE) != 0 {
                return false;
            }
        }
        let mut known_j = Vector::<u32>::with_capacity(self.cr.fix.len() + self.cr.epi.len() + self.cr.tails.len());
        let mut split_end = Vector::<u32>::with_capacity(
            self.cjt.len() + self.jt.len() + self.cr.fix.len() + self.cr.epi.len() + self.cr.tails.len() + 1,
        );
        for ci in 0..self.cjt.len() {
            let lea_disp_at = self.cjt[ci].4;
            if lea_disp_at + 10 > body_n || self.c.b[(lea_disp_at + 7) as usize] != 0x41 || self.c.b[(lea_disp_at + 8) as usize] != 0xFF || self.c.b[(lea_disp_at + 9) as usize] != 0xE2 {
                return false;
            }
            split_end.push(lea_disp_at + 10);
        }
        for q in 0..self.jt.len() {
            let (e, _, from, _) = self.jt[q];
            if e != NONE {
                if from + 10 > body_n || self.c.b[(from + 7) as usize] != 0x41 || self.c.b[(from + 8) as usize] != 0xFF || self.c.b[(from + 9) as usize] != 0xE2 {
                    return false;
                }
                split_end.push(from + 10);
            }
        }
        for q in 0..self.cr.fix.len() {
            let f = self.cr.fix[q];
            let at = (f >> 32) as u32;
            known_j.push(at);
            if at >= 1 && at + 4 <= body_n && self.c.b[(at - 1) as usize] == 0xE9 {
                split_end.push(at + 4);
            }
        }
        for q in 0..self.cr.epi.len() {
            let at = self.cr.epi[q];
            known_j.push(at);
            if at >= 1 && at + 4 <= body_n && self.c.b[(at - 1) as usize] == 0xE9 {
                split_end.push(at + 4);
            }
        }
        for q in 0..self.cr.tails.len() {
            let at = (self.cr.tails[q] >> 32) as u32 & 0x7FFFFFFFu32;
            known_j.push(at);
            if at >= 1 && at + 4 <= body_n && self.c.b[(at - 1) as usize] == 0xE9 {
                split_end.push(at + 4);
            }
        }
        if self.stop != NONE && self.stop > 0 && self.stop < body_n {
            split_end.push(self.stop);
        }
        if split_end.len() < 2 {
            return false;
        }
        known_j.sort();
        split_end.sort();
        let mut blk_starts = Vector::<u32>::with_capacity(self.cr.blk_at.len());
        for k in 0..self.cr.blk_at.len() {
            let at = self.cr.blk_at[k];
            if at != NONE && at <= body_n {
                blk_starts.push(at);
            }
        }
        blk_starts.sort();
        let mut c_lo = Vector::<u32>::new();
        let mut c_hi = Vector::<u32>::new();
        let mut cur_lo: u32 = 0;
        for i in 0..split_end.len() {
            let e = split_end[i];
            if e <= cur_lo || e > body_n {
                continue;
            }
            if e < body_n && blk_starts.binary_search(&e).is_err() {
                continue;
            }
            c_lo.push(cur_lo);
            c_hi.push(e);
            cur_lo = e;
        }
        if cur_lo < body_n {
            c_lo.push(cur_lo);
            c_hi.push(body_n);
        }
        let nc = c_lo.len();
        if nc < 3 {
            return false;
        }
        for ji in 0..self.c.jumps.len() {
            let j = self.c.jumps[ji];
            if j + 4 <= body_n && known_j.binary_search(&j).is_err() {
                let disp = x::read32(&self.c.b, j) as i32;
                let tgt = (j as i64 + 4 + disp as i64) as u32;
                let c1 = x64_chain_of(&c_lo, j);
                let c2 = x64_chain_of(&c_lo, tgt);
                if c1 == NONE || c2 == NONE || c1 != c2 {
                    return false;
                }
            }
        }
        for ci in 0..self.cjt.len() {
            let c1 = x64_chain_of(&c_lo, self.cjt[ci].3);
            let c2 = x64_chain_of(&c_lo, self.cjt[ci].4);
            if c1 == NONE || c2 == NONE || c1 != c2 {
                return false;
            }
        }
        let mut c_e9_tgt = Vector::<u32>::new();
        let mut c_jcc_tgt = Vector::<u32>::new();
        let mut c_is_epi = Vector::<bool>::new();
        let mut c_is_jt = Vector::<bool>::new();
        fill(&mut c_e9_tgt, nc, NONE);
        fill(&mut c_jcc_tgt, nc, NONE);
        fill(&mut c_is_epi, nc, false);
        fill(&mut c_is_jt, nc, false);
        for ci in 0..self.cjt.len() {
            let end_b = self.cjt[ci].4 + 10;
            let c = x64_chain_of(&c_lo, end_b - 1);
            if c != NONE && c_hi[c as usize] == end_b {
                c_is_jt[c as usize] = true;
            }
        }
        for q in 0..self.jt.len() {
            let (e, _, from, _) = self.jt[q];
            if e != NONE {
                let end_b = from + 10;
                let c = x64_chain_of(&c_lo, end_b - 1);
                if c != NONE && c_hi[c as usize] == end_b {
                    c_is_jt[c as usize] = true;
                }
            }
        }
        for q in 0..self.cr.epi.len() {
            let at = self.cr.epi[q];
            if at >= 1 && at + 4 <= body_n && self.c.b[(at - 1) as usize] == 0xE9 {
                let end_b = at + 4;
                let c = x64_chain_of(&c_lo, end_b - 1);
                if c != NONE && c_hi[c as usize] == end_b {
                    c_is_epi[c as usize] = true;
                }
            }
        }
        for q in 0..self.cr.fix.len() {
            let f = self.cr.fix[q];
            let at = (f >> 32) as u32;
            let tgt = (f & 0xFFFFFFFF) as u32;
            if at >= 1 && at + 4 <= body_n && self.c.b[(at - 1) as usize] == 0xE9 {
                let end_b = at + 4;
                let c = x64_chain_of(&c_lo, end_b - 1);
                if c != NONE && c_hi[c as usize] == end_b {
                    c_e9_tgt[c as usize] = tgt;
                }
            } else if at >= 2 && at + 4 <= body_n && self.c.b[(at - 2) as usize] == 0x0F && (self.c.b[(at - 1) as usize] & 0xF0) == 0x80 {
                let end_b = at + 4;
                let c = x64_chain_of(&c_lo, at);
                if c != NONE && c_hi[c as usize] == end_b + 5 {
                    c_jcc_tgt[c as usize] = tgt;
                }
            }
        }
        let mut c_zone = Vector::<u8>::with_capacity(nc);
        for _ in 0..nc {
            c_zone.push(0);
        }
        let mut c_has_warm = Vector::<bool>::with_capacity(nc);
        let mut c_has_cold = Vector::<bool>::with_capacity(nc);
        for _ in 0..nc {
            c_has_warm.push(false);
            c_has_cold.push(false);
        }
        {
            let mf = &self.mir.mf;
            let nmb = mf.blocks.len().min(self.cr.blk_at.len());
            for mb in 0..nmb {
                let at = self.cr.blk_at[mb];
                if at == NONE || at >= body_n {
                    continue;
                }
                let ci = x64_chain_of(&c_lo, at);
                if ci == NONE || ci as usize >= nc {
                    continue;
                }
                if (mf.blocks[mb].flags & BLOCK_RARE) != 0 {
                    c_has_cold[ci as usize] = true;
                } else {
                    c_has_warm[ci as usize] = true;
                }
            }
        }
        let mut any_cold = false;
        for c in 1..nc {
            if c_has_cold[c] && !c_has_warm[c] {
                c_zone[c] = 2;
                any_cold = true;
            }
        }
        let mut pin_last: usize = nc;
        let last_hi = c_hi[nc - 1];
        if c_e9_tgt[nc - 1] == NONE && !c_is_epi[nc - 1] && !c_is_jt[nc - 1] && (self.stop == NONE || self.stop != last_hi) {
            pin_last = nc - 1;
        } else {
            for c in 1..nc {
                if c_is_epi[c] && (!any_cold || c_zone[c] == 2) {
                    pin_last = c;
                    break;
                }
            }
        }
        let mut succ1 = Vector::<u32>::new();
        let mut succ2 = Vector::<u32>::new();
        let mut in_deg0 = Vector::<u32>::new();
        let mut has_pred2 = Vector::<bool>::new();
        fill(&mut succ1, nc, pcfg::NONE);
        fill(&mut succ2, nc, pcfg::NONE);
        fill(&mut in_deg0, nc, 0u32);
        fill(&mut has_pred2, nc, false);
        for c in 0..nc {
            let lo = c_lo[c];
            let hi = c_hi[c];
            let t2 = c_e9_tgt[c];
            if t2 != NONE {
                let tb = self.cr.blk_at[t2 as usize];
                if tb != NONE && tb < body_n {
                    let tc = x64_chain_start(&c_lo, tb);
                    if tc != NONE && tc != c as u32 && tc != 0 && tc as usize != pin_last && c_zone[tc as usize] == c_zone[c] {
                        succ1[c] = tc;
                        in_deg0[tc as usize] += 1;
                    }
                }
            }
            if (t2 != NONE || c_is_epi[c]) && c_jcc_tgt[c] != NONE && hi >= lo + 11 && blk_starts.binary_search(
                &(hi - 5),
            ).is_err() {
                let tb1 = self.cr.blk_at[c_jcc_tgt[c] as usize];
                if tb1 != NONE && tb1 < body_n {
                    let tc1 = x64_chain_start(&c_lo, tb1);
                    if tc1 != NONE && tc1 != c as u32 && tc1 != 0 && tc1 as usize != pin_last && c_zone[tc1 as usize] == c_zone[c] {
                        succ2[c] = tc1;
                        has_pred2[tc1 as usize] = true;
                    }
                }
            }
        }
        let mut placed = Vector::<bool>::new();
        let mut in_deg = Vector::<u32>::new();
        let mut order = Vector::<u32>::new();
        // Plan the chain order and copy slices into a compacted code buffer,
        // recording per-chain byte deltas to remap all offset tables.
        if !pcfg::plan_order(
            nc,
            &c_lo,
            &c_zone,
            &succ1,
            &succ2,
            &in_deg0,
            &has_pred2,
            pcfg::NONE,
            pin_last,
            1i64 << 30,
            &mut placed,
            &mut in_deg,
            &mut order,
        ) {
            return false;
        }
        let mut delta = Vector::<i64>::new();
        fill(&mut delta, nc, 0i64);
        let mut nb = Vector::<u8>::with_capacity(body_n as usize);
        for oi in 0..nc {
            let c = order[oi] as usize;
            delta[c] = nb.len() as i64 - c_lo[c] as i64;
            nb.extend_from_slice(self.c.b[c_lo[c] as usize..c_hi[c] as usize]);
        }
        for k in 0..self.cr.blk_at.len() {
            let at = self.cr.blk_at[k];
            if at != NONE && at < body_n {
                self.cr.blk_at[k] = x64_map_chain(&c_lo, &delta, body_n, at);
            }
        }
        for q in 0..self.cr.fix.len() {
            let f = self.cr.fix[q];
            let at = (f >> 32) as u32;
            self.cr.fix[q] = x64_map_chain(&c_lo, &delta, body_n, at) as u64 << 32 | f & 0xFFFFFFFF;
        }
        for q in 0..self.cr.epi.len() {
            self.cr.epi[q] = x64_map_chain(&c_lo, &delta, body_n, self.cr.epi[q]);
        }
        if self.cr.epi.len() > 1 {
            self.cr.epi.sort();
        }
        for q in 0..self.cr.tails.len() {
            let t = self.cr.tails[q];
            let at = (t >> 32) as u32 & 0x7FFFFFFFu32;
            self.cr.tails[q] = t & TAIL_YMM | x64_map_chain(&c_lo, &delta, body_n, at) as u64 << 32 | t & 0xFFFFFFFF;
        }
        for q in 0..self.cr.rels.len() {
            let at = self.cr.rels[q].at;
            if at < body_n {
                self.cr.rels.index_mut(q).at = x64_map_chain(&c_lo, &delta, body_n, at);
            }
        }
        for q in 0..self.cr.rows.len() {
            let r = self.cr.rows[q];
            let at = (r >> 32) as u32;
            if at < body_n {
                self.cr.rows[q] = x64_map_chain(&c_lo, &delta, body_n, at) as u64 << 32 | r & 0xFFFFFFFF;
            }
        }
        for ji in 0..self.c.jumps.len() {
            let j = self.c.jumps[ji];
            if j < body_n {
                self.c.jumps[ji] = x64_map_chain(&c_lo, &delta, body_n, j);
            }
        }
        self.c.jumps.sort();
        for q in 0..self.c.in_at.len() {
            let at = self.c.in_at[q];
            if at < body_n {
                self.c.in_at[q] = x64_map_chain(&c_lo, &delta, body_n, at);
            }
        }
        for q in 0..self.jt.len() {
            let (e, tat, from, tgt) = self.jt[q];
            if from < body_n {
                self.jt[q] = (e, tat, x64_map_chain(&c_lo, &delta, body_n, from), tgt);
            }
        }
        for ci in 0..self.cjt.len() {
            let (jt_start, span, ro_off, from, lea_disp_at, rel_idx) = self.cjt[ci];
            let nf = if from < body_n {
                x64_map_chain(&c_lo, &delta, body_n, from)
            } else {
                from
            };
            let nl = if lea_disp_at < body_n {
                x64_map_chain(&c_lo, &delta, body_n, lea_disp_at)
            } else {
                lea_disp_at
            };
            self.cjt[ci] = (jt_start, span, ro_off, nf, nl, rel_idx);
        }
        if self.stop != NONE && self.stop > 0 && self.stop <= body_n {
            let c = x64_chain_of(&c_lo, self.stop - 1);
            self.stop = (self.stop as i64 + delta[c as usize]) as u32;
        }
        self.c.b = nb;
        return true;
    }

    fn postcfg_cleanup_branches(self: &mut Self) {
        // Safety: `self.cr.pkg` remains valid between `new`/`rebind` and `unbind`.
        let p = unsafe &*self.cr.pkg;
        let body_n = self.c.len();
        if !p.tail || p.debug || self.cr.shrink || self.pm || self.cr.canary >= 0 || (self.cr.opf & lv::OP_ASM) != 0 || body_n < 11 {
            return;
        }
        let nb_blks = self.cr.blk_at.len();
        if nb_blks == 0 || self.cr.fix.len() == 0 {
            return;
        }
        let mut e9_at = Map::<u32, u32>::new();
        for q in 0..self.cr.fix.len() {
            let at = (self.cr.fix[q] >> 32) as u32;
            if at >= 1 && at + 4 <= body_n && self.c.b[(at - 1) as usize] == 0xE9 {
                e9_at.insert(at - 1, q as u32);
            }
        }
        let mut fwd = Vector::<u32>::new();
        fill(&mut fwd, nb_blks, pcfg::NONE);
        for k in 0..nb_blks {
            let at = self.cr.blk_at[k];
            if at == NONE || at + 5 > body_n {
                continue;
            }
            if let Some(fq) = e9_at.get(&at) {
                let tgt = (self.cr.fix[(*fq) as usize] & 0xFFFFFFFF) as u32;
                if tgt != k as u32 {
                    fwd[k] = tgt;
                }
            }
        }
        for q in 0..self.cr.fix.len() {
            let f = self.cr.fix[q];
            let tgt = (f & 0xFFFFFFFF) as u32;
            let nt = pcfg::resolve_fwd(&fwd, tgt);
            if nt != tgt {
                self.cr.fix[q] = f & ~0xFFFFFFFFu64 | nt as u64;
            }
        }
        for q in 0..self.jt.len() {
            let (e, tat, from, tgt) = self.jt[q];
            if (tgt & JT_CODE) == 0 && tgt < nb_blks as u32 {
                let nt = pcfg::resolve_fwd(&fwd, tgt);
                if nt != tgt {
                    self.jt[q] = (e, tat, from, nt);
                }
            }
        }
        let mut targets = Vector::<u32>::new();
        targets.push(0);
        for q in 0..self.cr.fix.len() {
            let tgt = (self.cr.fix[q] & 0xFFFFFFFF) as u32;
            if tgt < nb_blks as u32 {
                let at = self.cr.blk_at[tgt as usize];
                if at != NONE {
                    targets.push(at);
                }
            }
        }
        for q in 0..self.jt.len() {
            let tgt = self.jt[q].3;
            if (tgt & JT_CODE) == 0 && tgt < nb_blks as u32 {
                let at = self.cr.blk_at[tgt as usize];
                if at != NONE {
                    targets.push(at);
                }
            }
        }
        let mut known_j = Vector::<u32>::with_capacity(self.cr.fix.len() + self.cr.epi.len() + self.cr.tails.len());
        self.collect_known_jumps(&mut known_j);
        for ji in 0..self.c.jumps.len() {
            let j = self.c.jumps[ji];
            if j + 4 <= body_n && known_j.binary_search(&j).is_err() {
                let disp = x::read32(&self.c.b, j) as i32;
                let tgt = (j as i64 + 4 + disp as i64) as u32;
                targets.push(tgt);
            }
        }
        targets.sort();
        let mut dead_fix = Vector::<bool>::new();
        fill(&mut dead_fix, self.cr.fix.len(), false);
        let mut any_dead = false;
        for q in 0..self.cr.fix.len() {
            if dead_fix[q] {
                continue;
            }
            let f = self.cr.fix[q];
            let d1 = (f >> 32) as u32;
            let t1 = (f & 0xFFFFFFFF) as u32;
            if d1 < 2 || d1 + 9 > body_n || self.c.b[(d1 - 2) as usize] != 0x0F || (self.c.b[(d1 - 1) as usize] & 0xF0) != 0x80 {
                continue;
            }
            let j2_op = d1 + 4;
            if targets.binary_search(&j2_op).is_ok() {
                continue;
            }
            let t1_at = if t1 < nb_blks as u32 {
                self.cr.blk_at[t1 as usize]
            } else {
                NONE
            };
            if t1_at != j2_op + 5 {
                continue;
            }
            if let Some(q2_ref) = e9_at.get(&j2_op) {
                let q2 = (*q2_ref) as usize;
                if q2 == q || dead_fix[q2] {
                    continue;
                }
                let d2 = j2_op + 1;
                if self.c.dead.binary_search(&d1).is_ok() || self.c.dead.binary_search(&d2).is_ok() {
                    continue;
                }
                let t2 = (self.cr.fix[q2] & 0xFFFFFFFF) as u32;
                self.c.b[(d1 - 1) as usize] ^= 1;
                self.cr.fix[q] = d1 as u64 << 32 | t2 as u64;
                dead_fix[q2] = true;
                self.c.dead.push(d2);
                any_dead = true;
            }
        }
        if any_dead {
            self.c.dead.sort();
            let mut wf: usize = 0;
            for q in 0..self.cr.fix.len() {
                if !dead_fix[q] {
                    self.cr.fix[wf] = self.cr.fix[q];
                    wf += 1;
                }
            }
            self.cr.fix.truncate(wf);
        }
    }

    // Rotate hot single-latch loops whose latch ends in an unconditional `jmp`
    // back to the header so the latch falls straight into the header without an
    // unconditional jump. Iterates up to 8 passes over emitted machine bytes,
    // updating `rotated_to` and remapping all offsets after each rotation.
    fn rotate_latches(self: &mut Self, rotated_to: &mut Vector<u32>) {
        // Safety: `self.cr.pkg` remains valid between `new`/`rebind` and `unbind`.
        let p = unsafe &*self.cr.pkg;
        if !p.tail || p.debug || self.cr.shrink || self.pm || self.c.dead.len() != 0 || self.c.len() < 16 || self.c.len() > 200000 {
            return;
        }
        for q in 0..self.jt.len() {
            if (self.jt[q].3 & JT_CODE) != 0 {
                return;
            }
        }
        let np = self.cr.lv.order.len();
        let nb_real = self.cr.lv.inner.len();
        let nb_blks = self.cr.blk_at.len();
        if np < 3 || nb_real < 3 || self.cr.fix.len() < 2 {
            return;
        }
        let mut any_hdr = false;
        for ph in 1..np {
            let h = self.cr.lv.order[ph] as usize;
            if self.cr.lv.inner[h] == h as u32 && !self.cr.lv.rare[h] {
                any_hdr = true;
                break;
            }
        }
        if !any_hdr {
            return;
        }
        fill(rotated_to, nb_blks, NONE);
        let mut sblks = Vector::<u64>::with_capacity(nb_blks);
        let mut known_j = Vector::<u32>::with_capacity(self.cr.fix.len() + self.cr.epi.len() + self.cr.tails.len());
        let mut intern_j = Vector::<u32>::new();
        for _pass in 0..8u32 {
            let body_n = self.c.len();
            sblks.truncate(0);
            for x in 0..nb_blks {
                let ax = self.cr.blk_at[x];
                if ax != NONE {
                    sblks.push(ax as u64 << 32 | x as u64);
                }
            }
            sblks.sort();
            let ns = sblks.len();
            self.collect_known_jumps(&mut known_j);
            intern_j.truncate(0);
            for ji in 0..self.c.jumps.len() {
                let j = self.c.jumps[ji];
                if known_j.binary_search(&j).is_err() {
                    intern_j.push(j);
                }
            }
            let mut found = false;
            let mut best_h: u32 = NONE;
            let mut best_l: u32 = NONE;
            let mut best_hs: u32 = 0;
            let mut best_ls: u32 = 0;
            let mut best_le: u32 = 0;
            let mut best_qend: usize = 0;
            let mut best_pre = false;
            let mut best_ft = false;
            for q_end in 0..self.cr.fix.len() {
                let f = self.cr.fix[q_end];
                let at = (f >> 32) as u32;
                let h = f as u32;
                if h as usize >= nb_real || rotated_to[h as usize] != NONE || self.cr.lv.inner[h as usize] != h || self.cr.lv.rare[h as usize] {
                    continue;
                }
                if at < 1 || at + 4 > body_n || self.c.b[(at - 1) as usize] != 0xE9 {
                    continue;
                }
                let hs = self.cr.blk_at[h as usize];
                if hs == NONE || hs == 0 || hs >= body_n || at < hs + 4 {
                    continue;
                }
                let le = at + 4;
                let mut lo: usize = 0;
                let mut hi = ns;
                while lo < hi {
                    let mid = (lo + hi) / 2;
                    if (sblks[mid] >> 32) as u32 < le {
                        lo = mid + 1;
                    } else {
                        hi = mid;
                    }
                }
                if lo == 0 {
                    continue;
                }
                let real_le = if lo < ns {
                    (sblks[lo] >> 32) as u32
                } else {
                    body_n
                };
                if real_le != le {
                    continue;
                }
                let ls = (sblks[lo - 1] >> 32) as u32;
                let l = sblks[lo - 1] as u32;
                if lo >= 2 && (sblks[lo - 2] >> 32) as u32 == ls {
                    continue;
                }
                if l as usize >= nb_real || l == h || self.cr.lv.rare[l as usize] || self.cr.lv.inner[l as usize] != h || ls <= hs || le <= ls + 5 || le - ls > 64 {
                    continue;
                }
                let ph = self.cr.lv.pos[h as usize];
                let pl = self.cr.lv.pos[l as usize];
                if ph == NONE || pl == NONE || pl <= ph {
                    continue;
                }
                let mut hlo: usize = 0;
                let mut hhi = ns;
                while hlo < hhi {
                    let mid = (hlo + hhi) / 2;
                    if (sblks[mid] >> 32) as u32 < hs {
                        hlo = mid + 1;
                    } else {
                        hhi = mid;
                    }
                }
                if hlo + 1 < ns && (sblks[hlo + 1] >> 32) as u32 == hs {
                    continue;
                }
                let mut in_jumps = false;
                for q in 0..self.cr.fix.len() {
                    let fq = self.cr.fix[q];
                    let qa = (fq >> 32) as u32;
                    if qa >= hs && qa < ls && fq as u32 == l {
                        in_jumps = true;
                        break;
                    }
                }
                if !in_jumps || self.c.jumps.binary_search(&(le - 4)).is_err() {
                    continue;
                }
                let mut bad = self.stop != NONE && self.stop >= ls && self.stop < le;
                for q in 0..self.cr.rels.len() {
                    let ra = self.cr.rels[q].at;
                    if ra >= ls && ra < le {
                        bad = true;
                        break;
                    }
                }
                if !bad {
                    for q in 0..self.cr.epi.len() {
                        let ea = self.cr.epi[q];
                        if ea >= ls && ea < le {
                            bad = true;
                            break;
                        }
                    }
                }
                if !bad {
                    for q in 0..self.cr.tails.len() {
                        let ta = (self.cr.tails[q] >> 32) as u32 & 0x7FFFFFFFu32;
                        if ta >= ls && ta < le {
                            bad = true;
                            break;
                        }
                    }
                }
                if !bad {
                    for q in 0..self.jt.len() {
                        let (_, _, from, tgt) = self.jt[q];
                        if from >= ls && from < le || tgt == l {
                            bad = true;
                            break;
                        }
                    }
                }
                if !bad {
                    for ci in 0..self.cjt.len() {
                        let (_, _, _, from, lea_disp_at, _) = self.cjt[ci];
                        if from >= ls && from < le || lea_disp_at >= ls && lea_disp_at < le {
                            bad = true;
                            break;
                        }
                    }
                }
                if !bad {
                    for ji in 0..intern_j.len() {
                        let j = intern_j[ji];
                        let u0 = self.c.b[j as usize] as u32;
                        let u1 = self.c.b[j as usize + 1] as u32;
                        let u2 = self.c.b[j as usize + 2] as u32;
                        let u3 = self.c.b[j as usize + 3] as u32;
                        let disp = (u0 | u1 << 8 | u2 << 16 | u3 << 24) as i32;
                        let tgt = (j as i64 + 4 + disp as i64) as u32;
                        let rj: u32 = if j < hs {
                            0
                        } else if j < ls {
                            1
                        } else if j < le - 5 {
                            2
                        } else if j >= le {
                            3
                        } else {
                            4
                        };
                        let rt: u32 = if tgt < hs {
                            0
                        } else if tgt < ls {
                            1
                        } else if tgt < le - 5 {
                            2
                        } else if tgt >= le {
                            3
                        } else {
                            4
                        };
                        if rj == 4 || rt == 4 || rj != rt {
                            bad = true;
                            break;
                        }
                    }
                }
                if bad {
                    continue;
                }
                let pre_ends_jmp = hs >= 5 && self.c.b[(hs - 5) as usize] == 0xE9 && known_j.binary_search(&(hs - 4)).is_ok();
                let ft_ends_jmp = ls >= 5 && self.c.b[(ls - 5) as usize] == 0xE9 && known_j.binary_search(&(ls - 4)).is_ok();
                found = true;
                best_h = h;
                best_l = l;
                best_hs = hs;
                best_ls = ls;
                best_le = le;
                best_qend = q_end;
                best_pre = !pre_ends_jmp;
                best_ft = !ft_ends_jmp;
                break;
            }
            if !found {
                break;
            }
            rotated_to[best_h as usize] = best_l;
            let pre_len: u32 = ast::pick(best_pre, 5u32, 0u32);
            let lbody: u32 = best_le - 5 - best_ls;
            let ft_len: u32 = ast::pick(best_ft, 5u32, 0u32);
            let mut nb = Vector::<u8>::with_capacity((body_n + pre_len + ft_len) as usize);
            nb.extend_from_slice(self.c.b[0..best_hs as usize]);
            if best_pre {
                nb.push(0xE9);
                nb.push(0);
                nb.push(0);
                nb.push(0);
                nb.push(0);
            }
            nb.extend_from_slice(self.c.b[best_ls as usize..(best_le - 5) as usize]);
            nb.extend_from_slice(self.c.b[best_hs as usize..best_ls as usize]);
            if best_ft {
                nb.push(0xE9);
                nb.push(0);
                nb.push(0);
                nb.push(0);
                nb.push(0);
            }
            nb.extend_from_slice(self.c.b[best_le as usize..body_n as usize]);
            let hs = best_hs;
            let ls = best_ls;
            let le = best_le;
            let tail_delta = pre_len as i64 + ft_len as i64 - 5;
            for k in 0..nb_blks {
                let x = self.cr.blk_at[k];
                if x == NONE {
                    continue;
                }
                self.cr.blk_at[k] = if x < hs {
                    x
                } else if x < ls {
                    x + pre_len + lbody
                } else if x < le {
                    x - ls + hs + pre_len
                } else {
                    (x as i64 + tail_delta) as u32
                };
            }
            let mut wf: usize = 0;
            for q in 0..self.cr.fix.len() {
                if q == best_qend {
                    continue;
                }
                let f = self.cr.fix[q];
                let nx = remap_rotated((f >> 32) as u32, hs, ls, le, pre_len, lbody, tail_delta);
                self.cr.fix[wf] = nx as u64 << 32 | f & 0xFFFFFFFF;
                wf += 1;
            }
            self.cr.fix.truncate(wf);
            let mut wj: usize = 0;
            for ji in 0..self.c.jumps.len() {
                let x = self.c.jumps[ji];
                if x == le - 4 {
                    continue;
                }
                self.c.jumps[wj] = remap_rotated(x, hs, ls, le, pre_len, lbody, tail_delta);
                wj += 1;
            }
            self.c.jumps.truncate(wj);
            if best_pre {
                let pa = hs + 1;
                self.cr.fix.push(pa as u64 << 32 | best_h as u64);
                self.c.jumps.push(pa);
            }
            if best_ft {
                let fa = ls + pre_len + lbody + 1;
                self.cr.fix.push(fa as u64 << 32 | best_l as u64);
                self.c.jumps.push(fa);
            }
            self.c.jumps.sort();
            for q in 0..self.cr.epi.len() {
                self.cr.epi[q] = remap_rotated(self.cr.epi[q], hs, ls, le, pre_len, lbody, tail_delta);
            }
            if self.cr.epi.len() > 1 {
                self.cr.epi.sort();
            }
            for q in 0..self.cr.tails.len() {
                let t = self.cr.tails[q];
                let nx = remap_rotated((t >> 32) as u32 & 0x7FFFFFFFu32, hs, ls, le, pre_len, lbody, tail_delta);
                self.cr.tails[q] = t & TAIL_YMM | nx as u64 << 32 | t & 0xFFFFFFFF;
            }
            for q in 0..self.cr.rels.len() {
                self.cr.rels.index_mut(q).at = remap_rotated(self.cr.rels[q].at, hs, ls, le, pre_len, lbody, tail_delta);
            }
            for q in 0..self.c.in_at.len() {
                self.c.in_at[q] = remap_rotated(self.c.in_at[q], hs, ls, le, pre_len, lbody, tail_delta);
            }
            for q in 0..self.jt.len() {
                let (e, tat, x, tgt) = self.jt[q];
                self.jt[q] = (e, tat, remap_rotated(x, hs, ls, le, pre_len, lbody, tail_delta), tgt);
            }
            for ci in 0..self.cjt.len() {
                let (jt_start, span, ro_off, x, l, rel_idx) = self.cjt[ci];
                let nx = remap_rotated(x, hs, ls, le, pre_len, lbody, tail_delta);
                let nl = remap_rotated(l, hs, ls, le, pre_len, lbody, tail_delta);
                self.cjt[ci] = (jt_start, span, ro_off, nx, nl, rel_idx);
            }
            if self.stop != NONE && self.stop <= body_n {
                self.stop = remap_rotated(self.stop, hs, ls, le, pre_len, lbody, tail_delta);
            }
            self.c.b = nb;
        }
    }

    fn collect_known_jumps(self: &Self, known_j: &mut Vector<u32>) {
        known_j.truncate(0);
        for q in 0..self.cr.fix.len() {
            known_j.push((self.cr.fix[q] >> 32) as u32);
        }
        for q in 0..self.cr.epi.len() {
            known_j.push(self.cr.epi[q]);
        }
        for q in 0..self.cr.tails.len() {
            known_j.push((self.cr.tails[q] >> 32) as u32 & 0x7FFFFFFFu32);
        }
        known_j.sort();
    }

    fn strip_trailing_epi_jumps(self: &mut Self, clamp_blks: bool) {
        let old_c_n = self.c.len();
        while self.cr.epi.len() != 0 && self.cr.epi[self.cr.epi.len() - 1] + 4 == self.c.len() {
            let _ = self.cr.epi.pop();
            let _ = self.c.jumps.pop();
            let nc = self.c.len();
            self.cut(nc as usize - 5);
            if clamp_blks {
                let new_n = nc - 5;
                for k in 0..self.cr.blk_at.len() {
                    if self.cr.blk_at[k] != NONE && self.cr.blk_at[k] > new_n {
                        self.cr.blk_at[k] = new_n;
                    }
                }
            }
        }
        if self.c.len() < old_c_n {
            let new_n = self.c.len();
            for ji in 0..self.c.jumps.len() {
                let j = self.c.jumps[ji];
                if j + 4 <= new_n {
                    let disp = x::read32(&self.c.b, j) as i32;
                    let tgt = j as i64 + 4 + disp as i64;
                    if tgt > new_n as i64 && tgt <= old_c_n as i64 {
                        self.c.land(j, new_n);
                    }
                }
            }
        }
    }

    fn finish(self: &mut Self, s: u32) bool {
        let mut pro = replace(&mut self.pro, x::Code::new());
        let mut pro_warm = replace(&mut self.pro_warm, x::Code::new());
        let mut f = replace(&mut self.fin, FinScratch::new());
        pro.clear();
        pro_warm.clear();
        f.clear();
        let ok = self.finish_in(s, &mut pro, &mut pro_warm, &mut f);
        self.pro = pro;
        self.pro_warm = pro_warm;
        self.fin = f;
        return ok;
    }

    // Finalize an emitted x86-64 function body into its object section: run
    // post-emission CFG cleanups (tail merging, chain reordering, latch rotation,
    // branch cleanup), synthesize the prologue/epilogue (including shrink-wrap
    // stubs, stack-clash probes, canary checks, and `vzeroupper`), relax jumps
    // and align hot loop headers, emit relocations and DWARF line rows, compute
    // IPRA clobber summaries, and record Win64/SysV unwind frames.
    fn finish_in(self: &mut Self, s: u32, pro: &mut x::Code, pro_warm: &mut x::Code, f: &mut FinScratch) bool {
        // Phase 1: post-emission CFG transforms and trailing tail-call folding.
        let sw = self.cr.shrink;
        let csr_sw = sw && self.warm_sp;
        let ra = if sw {
            self.cr.rare_at(self.c.len())
        } else {
            0
        };
        self.strip_trailing_epi_jumps(false);
        if self.cr.err.len() != 0 {
            return false;
        }
        let mut last = NONE;
        let mut last_ymm = false;
        let mut ends = false;
        let nt = self.cr.tails.len();
        let mut reached = false;
        for q in 0..self.cr.fix.len() + self.jt.len() {
            let k = self.branch_of(q).1;
            reached = reached || k != NONE && self.cr.blk_at[k as usize] >= self.c.len();
        }
        if !sw && nt != 0 && !reached && self.cr.epi.len() == 0 && self.cr.canary < 0 && ((self.cr.tails[nt - 1] >> 32) as u32 & 0x7FFFFFFFu32) + 4 == self.c.len() {
            ends = true;
            last = self.cr.tails[nt - 1] as u32;
            last_ymm = (self.cr.tails[nt - 1] & TAIL_YMM) != 0;
            let _ = self.cr.tails.pop();
            let _ = self.c.jumps.pop();
            let nc = self.c.len();
            self.cut(nc as usize - 5);
        }
        let mut rotated_to = Vector::<u32>::new();
        if !ends {
            self.postcfg_merge_tails();
            if self.postcfg_reorder() {
                self.strip_trailing_epi_jumps(true);
            }
            self.rotate_latches(&mut rotated_to);
            self.postcfg_cleanup_branches();
        } else {
            self.rotate_latches(&mut rotated_to);
        }
        // Phase 2: determine callee-saved register sets, frame pointer, leaf
        // eligibility, stack layout, and synthesize prologue(s).
        let mut fp: u8 = NOREG;
        if self.win && (self.cr.max_align > 16 || (self.cr.opf & lv::OP_ASM) != 0) {
            let free: [u8; 7] = [15, 3, 6, 7, 12, 13, 14];
            for r in free {
                if fp == NOREG && (self.cr.csr & bit(r)) == 0 {
                    fp = r;
                }
            }
            if fp == NOREG {
                return self.cr.refuse("a frame on Windows that uses every callee-saved register");
            }
            self.cr.csr |= bit(fp);
        }
        let mut pm_csr = if self.pm {
            ast::pick(self.win, PM_X_WIN, PM_X_SYSV)
        } else {
            0u64
        };
        if pm_csr != 0 && !self.called && self.cr.canary < 0 && (self.cr.opf & (lv::OP_ASM | lv::OP_VASTART | lv::OP_SYS)) == 0 && self.cr.tails.len() == 0 && !ends {
            let mut extra: u64 = 0;
            if self.cr.spill_base + self.cr.spill_top + 256 >= 4 * 4096 {
                extra |= bit(S0) | bit(S1);
            } else if self.cr.max_align > 4096 {
                extra |= bit(S0);
            }
            pm_csr &= self.c.written | self.cr.csr | extra;
        }
        let csr = self.cr.csr | pm_csr;
        for r in 0..16u32 {
            if (csr & bit(r as u8)) != 0 {
                f.regs.push(r as u8);
            }
        }
        for r in V0 as u32..32u32 {
            if (csr & bit(r as u8)) != 0 {
                f.xregs.push(r as u8 - V0);
            }
        }
        let npush = f.regs.len() as u32;
        let omit = self.fb == x::IN;
        let bare = !self.pm && self.win && !self.called && self.cr.canary < 0 && (self.cr.opf & lv::OP_ASM) == 0 && omit && fp == NOREG && f.xregs.len() == 0 && self.cr.spill_base == self.out_size && self.cr.spill_top == 0 && self.cr.max_align <= 16 && self.max_slot_align <= 8;
        let b = self.cr.b();
        let mut leaf = !self.pm && (!self.win && !self.called && self.cr.canary < 0 && (self.cr.opf & lv::OP_ASM) == 0 && self.cr.max_align <= 16 && self.max_slot_align <= 8 || bare);
        for k in 0..b.slots.len() {
            leaf = leaf && b.slots[k].align_log2 <= 3;
        }
        let mut local = if bare {
            0
        } else if leaf {
            self.cr.spill_base + self.cr.spill_top + 7 & ~7u32
        } else {
            self.cr.spill_base + self.cr.spill_top + 15 & ~15u32
        };
        let xsave = local;
        let mut gp_save: u32 = 0;
        let mut total: u32 = 0;
        let mut rbp_off: u32 = NONE;
        let mut rbp_save_at: u32 = 0;
        let mut push_end: u32 = 0;
        let mut alloc_end: u32 = 0;
        let mut fp_at: u32 = 0;
        if csr_sw {
            gp_save = xsave + 16 * f.xregs.len() as u32;
            total = gp_save + 8 * (npush + (!omit) as u32);
            if (total & 15) == 0 {
                total += 8;
            }
            if !omit {
                rbp_off = total - 8;
            }
            if omit {
                self.c.rebase(total as i32 - 8);
            }
            pro_warm.alu_ri(x::SUB, 8, x::RSP, total as i32);
            if !omit {
                pro.store(8, x::RBP, x::at(x::RSP, rbp_off as i32));
                rbp_save_at = pro.len();
                pro.lea(x::RBP, x::at(x::RSP, rbp_off as i32));
            }
            for k in 0..f.regs.len() {
                pro.store(8, f.regs[k], x::at(x::RSP, (gp_save + 8 * k as u32) as i32));
                f.push_at.push(pro.len());
            }
            for j in 0..f.xregs.len() {
                pro.vstore(16, f.xregs[j], x::at(x::RSP, (xsave + 16 * j as u32) as i32));
                f.xsave_at.push(pro.len());
            }
        } else {
            local += 16 * f.xregs.len() as u32;
            if npush % 2 != 0 != omit && !leaf {
                local += 8;
            }
            if omit {
                self.c.rebase((8 * npush + local) as i32 - 8);
            }
            if !omit {
                pro.push(x::RBP);
                pro.mov_rr(8, x::RBP, x::RSP);
            }
            for k in 0..f.regs.len() {
                pro.push(f.regs[k]);
                f.push_at.push(pro.len());
            }
            push_end = pro.len();
            // Probe guard pages without mutating `rsp` so Win64 SEH `ALLOC_LARGE` and SysV `.eh_frame` CFA stay exact at every prologue PC.
            if local >= 4 * 4096 {
                assert(!sw, "x64gen: shrink-wrap prologue cannot clobber r10/r11 in stack-probe loop");
                pro.mov_rr(8, S1, x::RSP);
                pro.mov_ri(S0, local / 4096);
                let top = pro.len();
                pro.alu_ri(x::SUB, 8, S1, 4096);
                pro.alu_mi(x::OR, 8, x::at(S1, 0), 0);
                pro.alu_ri(x::SUB, 4, S0, 1);
                pro.jcc_back(x::CC_NE, top);
                if local % 4096 != 0 {
                    pro.alu_ri(x::SUB, 8, S1, (local % 4096) as i32);
                    pro.alu_mi(x::OR, 8, x::at(S1, 0), 0);
                }
            } else if local >= 4096 {
                let mut p_off: u32 = 4096;
                while p_off <= local {
                    pro.alu_mi(x::OR, 8, x::at(x::RSP, -(p_off as i32)), 0);
                    p_off += 4096;
                }
                if local % 4096 != 0 {
                    pro.alu_mi(x::OR, 8, x::at(x::RSP, -(local as i32)), 0);
                }
            }
            if local != 0 {
                pro.alu_ri(x::SUB, 8, x::RSP, local as i32);
            }
            alloc_end = pro.len();
            for j in 0..f.xregs.len() {
                pro.vstore(16, f.xregs[j], x::at(x::RSP, (xsave + 16 * j as u32) as i32));
                f.xsave_at.push(pro.len());
            }
            if fp != NOREG {
                pro.mov_rr(8, fp, x::RSP);
                fp_at = pro.len();
            }
            if self.cr.max_align > 16 {
                if self.cr.max_align > 4096 {
                    pro.mov_rr(8, S0, x::RSP);
                    pro.alu_ri(x::AND, 8, S0, -(self.cr.max_align as i32));
                    let ptop = pro.len();
                    pro.alu_ri(x::SUB, 8, x::RSP, 4096);
                    pro.alu_rr(x::CMP, 8, x::RSP, S0);
                    pro.cmov(x::CC_B, 8, x::RSP, S0);
                    pro.alu_mi(x::OR, 8, x::at(x::RSP, 0), 0);
                    pro.alu_rr(x::CMP, 8, x::RSP, S0);
                    pro.jcc_back(x::CC_A, ptop);
                } else {
                    pro.alu_ri(x::AND, 8, x::RSP, -(self.cr.max_align as i32));
                    if self.cr.max_align >= 4096 {
                        pro.alu_mi(x::OR, 8, x::at(x::RSP, 0), 0);
                    }
                }
            }
        }
        let pl = pro.len();
        let pl_warm = pro_warm.len();
        if self.win && (pl > 255 || pl_warm > 255) {
            return self.cr.refuse("a prologue past 255 bytes on Windows");
        }
        let lead = if csr_sw {
            pl_warm
        } else if sw {
            0
        } else {
            pl
        };
        let mut body_n = self.c.len();
        let old_body_n = body_n;
        // Extract contiguous tail warm-only pure `noreturn` trap blocks out of the framed region so
        // pre-prologue cold panic edges use minimal frame setup (0 CSR saves, 0 trampoline jumps).
        let mut noret_at: u32 = body_n;
        let mut nr_lo = Vector::<u32>::new();
        let mut nr_hi = Vector::<u32>::new();
        let mut nr_bytes = Vector::<u8>::new();
        let mut nr_rels = Vector::<u64>::new();
        let mut nr_rows = Vector::<u64>::new();
        let mut nr_entry = Vector::<u32>::new();
        let mut nr_spans = Vector::<u32>::new();
        let mut nr_pro_len: u32 = 0;
        let mut nr_rbp_at: u32 = 0;
        if sw && self.cr.canary < 0 && self.c.dead.len() == 0 && !ends && self.jt.len() == 0 && self.cjt.len() == 0 {
            let mf = &self.mir.mf;
            let nb_m = mf.blocks.len();
            let mut fa_m = nb_m;
            for mb in 0..nb_m {
                if (mf.blocks[mb].flags & xmir::MBF_AFTER) != 0 {
                    fa_m = mb;
                    break;
                }
            }
            if fa_m > 0 && fa_m < nb_m {
                let gp_cal: u64 = if self.win {
                    0x0F07u64
                } else {
                    0x0FC7u64
                };
                let mut fnr = nb_m;
                let mut mb = nb_m;
                while mb > fa_m {
                    mb -= 1;
                    let bk = mf.blocks[mb];
                    if (bk.flags & xmir::MBF_AFTER) == 0 || bk.succ0 != xmir::NONE_BLK || bk.succ1 != xmir::NONE_BLK || mb >= self.cr.blk_at.len() || self.cr.blk_at[mb] == NONE || self.cr.blk_at[mb] < ra || self.cr.blk_at[mb] >= body_n {
                        break;
                    }
                    let mut ok_nr = true;
                    let mut n_calls: u32 = 0;
                    let mut saw_call = false;
                    for ii in bk.lo as usize..bk.hi as usize {
                        let ins = mf.insts[ii];
                        if (ins.fl & xmir::MIF_DEAD) != 0 {
                            continue;
                        }
                        if saw_call {
                            if ins.op != xmir::MI_TRAP {
                                ok_nr = false;
                                break;
                            }
                            continue;
                        }
                        if ins.op == xmir::MI_CALL {
                            if ins.imm_idx as usize >= mf.calls.len() {
                                ok_nr = false;
                                break;
                            }
                            let mc = mf.calls[ins.imm_idx as usize];
                            if !mc.is_noret || mc.is_indirect {
                                ok_nr = false;
                                break;
                            }
                            n_calls += 1;
                            saw_call = true;
                            continue;
                        }
                        if (ins.fl & xmir::MIF_FP) != 0 || ins.base == xmir::MEM_RSP || ins.base == xmir::MEM_FB || ins.base == xmir::MEM_SPILL || ins.base == xmir::MEM_OUT {
                            ok_nr = false;
                            break;
                        }
                        let pure_setup = ins.op == xmir::MI_MOVI || ins.op == xmir::MI_SYMADDR && (ins.sub == 0 || ins.sub == 3);
                        if !pure_setup || ins.dst >= 16 || (gp_cal >> ins.dst & 1u64) == 0 {
                            ok_nr = false;
                            break;
                        }
                    }
                    if !ok_nr || n_calls != 1 {
                        break;
                    }
                    fnr = mb;
                }
                if fnr < nb_m {
                    let cand_at = self.cr.blk_at[fnr];
                    let mut valid_nr = !(cand_at == ra && self.warm_fall);
                    if valid_nr && cand_at > ra {
                        let prev_e9 = self.c.jumps.len() != 0 && self.c.jumps[self.c.jumps.len() - 1] + 4 <= cand_at && cand_at >= 5 && self.c.b[cand_at as usize - 5] == 0xE9 && self.c.jumps.binary_search(
                            &(cand_at - 4),
                        ).is_ok();
                        let mut prev_mir_term = false;
                        let mut pb = fnr;
                        while pb > 0 {
                            pb -= 1;
                            let mut last_op = xmir::MI_NOP;
                            let mut last_noret = false;
                            for ii in mf.blocks[pb].lo as usize..mf.blocks[pb].hi as usize {
                                let ins = mf.insts[ii];
                                if (ins.fl & xmir::MIF_DEAD) != 0 {
                                    continue;
                                }
                                last_op = ins.op;
                                last_noret = ins.op == xmir::MI_CALL && ins.imm_idx as usize < mf.calls.len() && mf.calls[ins.imm_idx as usize].is_noret;
                            }
                            if last_op != xmir::MI_NOP {
                                prev_mir_term = last_op == xmir::MI_RET || last_op == xmir::MI_JMP || last_op == xmir::MI_TAILCALL || last_op == xmir::MI_TRAP || last_op == xmir::MI_JTBL || last_noret;
                                break;
                            }
                        }
                        let prev_term = prev_mir_term && (self.stop == cand_at || self.c.b[cand_at as usize - 1] == 0xC3 || prev_e9);
                        if !prev_term {
                            valid_nr = false;
                        }
                    }
                    let mut prev_a = cand_at;
                    for mb2 in fnr..nb_m {
                        let ba = self.cr.blk_at[mb2];
                        if ba == NONE || ba < prev_a || ba >= body_n || mb2 > fnr && ba == prev_a {
                            valid_nr = false;
                            break;
                        }
                        prev_a = ba;
                    }
                    if valid_nr {
                        for q in 0..self.cr.epi.len() {
                            if self.cr.epi[q] >= cand_at {
                                valid_nr = false;
                                break;
                            }
                        }
                    }
                    if valid_nr {
                        for q in 0..self.cr.tails.len() {
                            let tat = (self.cr.tails[q] >> 32) as u32 & 0x7FFFFFFFu32;
                            if tat >= cand_at {
                                valid_nr = false;
                                break;
                            }
                        }
                    }
                    if valid_nr {
                        for q in 0..self.c.jumps.len() {
                            if self.c.jumps[q] >= cand_at {
                                valid_nr = false;
                                break;
                            }
                        }
                    }
                    let mut seen_ref = Vector::<bool>::new();
                    fill(&mut seen_ref, nb_m - fnr, false);
                    if valid_nr {
                        for q in 0..self.cr.fix.len() {
                            let at = (self.cr.fix[q] >> 32) as u32;
                            let k = self.cr.fix[q] as u32;
                            let ba = self.cr.blk_at[k as usize];
                            if ba >= cand_at && ba < body_n {
                                if at >= ra || k as usize < fnr || k as usize >= nb_m {
                                    valid_nr = false;
                                    break;
                                }
                                seen_ref[k as usize - fnr] = true;
                            }
                        }
                    }
                    if valid_nr {
                        for sr in 0..seen_ref.len() {
                            if !seen_ref[sr] {
                                valid_nr = false;
                                break;
                            }
                        }
                    }
                    if valid_nr {
                        noret_at = cand_at;
                        for mb2 in fnr..nb_m {
                            let lo = self.cr.blk_at[mb2];
                            let hi = if mb2 + 1 < nb_m {
                                self.cr.blk_at[mb2 + 1]
                            } else {
                                body_n
                            };
                            nr_lo.push(lo);
                            nr_hi.push(hi);
                            nr_entry.push(NONE);
                        }
                        nr_bytes.extend_from_slice(self.c.b[noret_at as usize..body_n as usize]);
                        for q in 0..self.cr.rels.len() {
                            if self.cr.rels[q].at >= noret_at && self.cr.rels[q].at < body_n {
                                nr_rels.push(q as u64 << 32 | (self.cr.rels[q].at - noret_at) as u64);
                            }
                        }
                        for q in 0..self.cr.rows.len() {
                            let rat = (self.cr.rows[q] >> 32) as u32;
                            if rat >= noret_at && rat < body_n {
                                nr_rows.push(q as u64 << 32 | (rat - noret_at) as u64);
                            }
                        }
                        self.cut(noret_at as usize);
                        body_n = noret_at;
                        if self.stop > body_n {
                            self.stop = body_n;
                        }
                    }
                }
            }
        }
        let nr_n = nr_lo.len();
        let nj = self.c.jumps.len();
        let last_e9 = nj != 0 && self.c.jumps[nj - 1] + 4 == body_n && self.c.b[body_n as usize - 5] == 0xE9 && self.c.dead.binary_search(
            &self.c.jumps[nj - 1],
        ).is_err();
        let falls = nr_n == 0 && (body_n == 0 || self.stop != body_n && !last_e9);
        if !ymm_ret_parts(&self.cr.self_lay) && !(ends && last_ymm) {
            self.upper_clear();
        }
        // Phase 3: emit epilogue template (canary check, CSR restores, stack tear-down)
        // and materialize tail-call / shrink-wrap exit stubs.
        let core_at = self.c.len();
        if self.cr.canary >= 0 {
            self.guard(S0);
            self.c.rm(0, 0x33, true, S0, x::at(x::RSP, self.cr.canary as i32), false);
            let fail_j = self.c.len();
            self.c.byte(0x74);
            self.c.byte(0);
            if core_at == body_n {
                self.upper_clear();
            }
            let cat = self.c.call32();
            self.called = true;
            let cs = self.cr.obj().sym("__stack_chk_fail");
            self.cr.rels.push(CRel { at: cat, kind: x::R_PLT32, sym: cs, addend: -4 });
            self.c.b[fail_j as usize + 1] = (self.c.len() - (fail_j + 2)) as u8;
        }
        let mut csr_end = core_at;
        if csr_sw {
            for j in 0..f.xregs.len() {
                self.c.vload(16, f.xregs[j], x::at(x::RSP, (xsave + 16 * j as u32) as i32));
            }
            for k in 0..f.regs.len() {
                self.c.load(8, false, f.regs[k], x::at(x::RSP, (gp_save + 8 * k as u32) as i32));
            }
            if !omit {
                self.c.load(8, false, x::RBP, x::at(x::RSP, rbp_off as i32));
            }
            csr_end = self.c.len();
            self.c.alu_ri(x::ADD, 8, x::RSP, total as i32);
        } else if self.win {
            let base = ast::pick(fp != NOREG, fp, x::RSP);
            for j in 0..f.xregs.len() {
                self.c.vload(16, f.xregs[j], x::at(base, (xsave + 16 * j as u32) as i32));
            }
            if fp != NOREG {
                self.c.lea(x::RSP, x::at(fp, local as i32));
            } else if local != 0 {
                self.c.alu_ri(x::ADD, 8, x::RSP, local as i32);
            }
            let mut k = f.regs.len();
            while k > 0 {
                k -= 1;
                self.c.pop(f.regs[k]);
            }
            if !omit {
                self.c.pop(x::RBP);
            }
        } else if omit {
            if local != 0 {
                self.c.alu_ri(x::ADD, 8, x::RSP, local as i32);
            }
            let mut k = f.regs.len();
            while k > 0 {
                k -= 1;
                self.c.pop(f.regs[k]);
            }
        } else if npush != 0 {
            if f.xregs.len() != 0 {
                if self.cr.max_align > 16 || (self.cr.opf & lv::OP_ASM) != 0 {
                    self.c.lea(x::RSP, x::at(x::RBP, -((8 * npush + local) as i32)));
                }
                for j in 0..f.xregs.len() {
                    self.c.vload(16, f.xregs[j], x::at(x::RSP, (xsave + 16 * j as u32) as i32));
                }
            }
            self.c.lea(x::RSP, x::at(x::RBP, -8 * npush as i32));
            let mut k = f.regs.len();
            while k > 0 {
                k -= 1;
                self.c.pop(f.regs[k]);
            }
            self.c.pop(x::RBP);
        } else {
            self.c.byte(0xC9);
        }
        let core_end = self.c.len();
        if ends {
            self.tail_jump(last, self.win && core_end > core_at);
        } else {
            self.c.ret();
        }
        let epi_end = self.c.len();
        f.tpl.extend_from_slice(self.c.b[body_n as usize..epi_end as usize]);
        let en = epi_end - body_n;
        if !(falls || ends || self.cr.canary >= 0 || self.epi_reached(sw, ra, old_body_n, en <= 5, &mut f.thru)) {
            self.cut(body_n as usize);
            if self.win && self.stop == body_n {
                self.c.byte(0xCC);
            }
        }
        let mut wepi = Vector::<u32>::new();
        if sw {
            let vzu_n = core_at - body_n;
            let sp_n = if csr_sw {
                core_end - csr_end
            } else {
                0u32
            };
            let wn = vzu_n + sp_n + 1;
            let mut w: usize = 0;
            for q in 0..self.cr.epi.len() {
                let at = self.cr.epi[q];
                if at >= ra {
                    self.cr.epi[w] = at;
                    w += 1;
                    continue;
                }
                if wn <= 5 {
                    for k in 0..wn {
                        self.c.b[(at - 1 + k) as usize] = if k < vzu_n {
                            f.tpl[k as usize]
                        } else if k < vzu_n + sp_n {
                            f.tpl[(csr_end - body_n + k - vzu_n) as usize]
                        } else {
                            0xC3
                        };
                    }
                    self.c.cut(at - 1 + wn, 5 - wn);
                    self.drop_jump(at);
                } else {
                    wepi.push(at);
                }
            }
            self.cr.epi.truncate(w);
        }
        let mut ind_tail = ends && (last == NONE || last >= TAIL_MEM);
        let mut wtails = Vector::<u64>::new();
        for q in 0..self.cr.tails.len() {
            let ty = (self.cr.tails[q] & TAIL_YMM) != 0;
            let at = (self.cr.tails[q] >> 32) as u32 & 0x7FFFFFFFu32;
            let os = self.cr.tails[q] as u32;
            if os == NONE || os >= TAIL_MEM {
                ind_tail = true;
            }
            if csr_sw && at < ra {
                wtails.push(self.cr.tails[q]);
                continue;
            }
            let tail_from = ast::pick(ty, core_at, body_n);
            let need_vzu = self.ymm && !ty;
            let inline_tail = !need_vzu && (sw && at < ra || core_end == tail_from);
            if inline_tail {
                if os >= TAIL_MEM && os < TAIL_REG {
                    let mut tb: [u8; 5] = [0; 5];
                    let tn = xemit::tail_mem_inline(&self.mir.mf, &mut self.cr, os - TAIL_MEM, &mut tb);
                    if tn != 0 {
                        self.drop_jump(at);
                        for k in 0..tn {
                            self.c.b[(at - 1 + k) as usize] = tb[k as usize];
                        }
                        self.c.cut(at - 1 + tn, 5 - tn);
                        continue;
                    }
                } else {
                    self.drop_jump(at);
                    if os == NONE || os >= TAIL_REG {
                        let jr = jmp_reg(ast::pick(os == NONE, S1, os as u8), false);
                        let jn: u32 = ast::pick(jr[0] != 0xFF, 3, 2);
                        for k in 0..jn {
                            self.c.b[(at - 1 + k) as usize] = jr[k as usize];
                        }
                        self.c.cut(at - 1 + jn, 5 - jn);
                    } else {
                        self.cr.rels.push(CRel { at: at, kind: x::R_PLT32, sym: os, addend: -4 });
                    }
                    continue;
                }
            }
            if sw && at < ra {
                wtails.push(self.cr.tails[q]);
                continue;
            }
            let to = self.c.len();
            self.c.land(at, to);
            if need_vzu && core_at == body_n {
                self.c.vzeroupper();
            }
            for k in tail_from..core_end {
                self.c.byte(f.tpl[(k - body_n) as usize]);
            }
            self.tail_jump(os, self.win && core_end > tail_from);
        }
        // Inline tiny epilogues (<= 5 bytes) directly over their 5-byte `jmp rel32` sites.
        if en <= 5 && self.cr.canary < 0 && self.cr.epi.len() != 0 {
            let mut w: usize = 0;
            let mut q: usize = 0;
            for j in 0..self.c.jumps.len() {
                let at = self.c.jumps[j];
                if q < self.cr.epi.len() && self.cr.epi[q] == at {
                    for k in 0..en {
                        self.c.b[(at - 1 + k) as usize] = f.tpl[k as usize];
                    }
                    self.c.cut(at - 1 + en, 5 - en);
                    q += 1;
                } else {
                    self.c.jumps[w] = at;
                    w += 1;
                }
            }
            assert(q == self.cr.epi.len(), "x64gen: every jump to the epilogue is a jump");
            self.c.jumps.truncate(w);
            self.cr.epi.truncate(0);
        }
        f.thru.clear();
        for q in 0..self.cr.fix.len() {
            let at = (self.cr.fix[q] >> 32) as u32;
            if self.c.b[at as usize - 1] == 0xE9 {
                f.thru.insert(at - 1, self.cr.blk_at[(self.cr.fix[q] as u32) as usize]);
            }
        }
        for q in 0..self.cr.epi.len() {
            f.thru.insert(self.cr.epi[q] - 1, old_body_n);
        }
        for q in 0..wepi.len() {
            f.thru.insert(wepi[q] - 1, old_body_n);
        }
        let tails_end = self.c.len();
        let wstub_start = tails_end;
        let mut wret = NONE;
        if wtails.len() != 0 {
            for q in 0..wtails.len() {
                let ty = (wtails[q] & TAIL_YMM) != 0;
                let at = (wtails[q] >> 32) as u32 & 0x7FFFFFFFu32;
                let os = wtails[q] as u32;
                let to = self.c.len();
                self.c.land(at, to);
                if !ty {
                    if core_at > body_n {
                        for k in body_n..core_at {
                            self.c.byte(f.tpl[(k - body_n) as usize]);
                        }
                    } else if self.ymm {
                        self.c.vzeroupper();
                    }
                }
                if csr_sw {
                    for k in csr_end..core_end {
                        self.c.byte(f.tpl[(k - body_n) as usize]);
                    }
                }
                self.tail_jump(os, self.win && csr_sw && core_end > csr_end);
            }
        }
        if csr_sw {
            let mut need_wret = wepi.len() != 0;
            if !need_wret {
                for q in 0..self.cr.fix.len() + self.jt.len() {
                    let (at, k) = self.branch_of(q);
                    if k == NONE || at >= ra {
                        continue;
                    }
                    let mut to = self.cr.blk_at[k as usize];
                    for _ in 0..8 {
                        switch f.thru.get(&to) {
                            Some(x) => {
                                to = *x;
                            },
                            None => {
                                break;
                            },
                        }
                    }
                    if to >= old_body_n {
                        need_wret = true;
                        break;
                    }
                }
            }
            if need_wret {
                wret = self.c.len();
                for k in body_n..core_at {
                    self.c.byte(f.tpl[(k - body_n) as usize]);
                }
                for k in csr_end..core_end {
                    self.c.byte(f.tpl[(k - body_n) as usize]);
                }
                self.c.ret();
                for q in 0..wepi.len() {
                    self.c.land(wepi[q], wret);
                }
            }
        }
        let wstub_end = self.c.len();
        let mut inl = sw && self.warm_fall;
        for q in 0..self.cr.fix.len() + self.jt.len() {
            let (at, k) = self.branch_of(q);
            if k == NONE {
                f.jto.push(self.jt[q - self.cr.fix.len()].3 & ~JT_CODE);
                continue;
            }
            let mut to = self.cr.blk_at[k as usize];
            for _ in 0..8 {
                switch f.thru.get(&to) {
                    Some(x) => {
                        to = *x;
                    },
                    None => {
                        break;
                    },
                }
            }
            if to == old_body_n {
                to = body_n;
            } else if nr_n > 0 && to >= noret_at && to < old_body_n {
                let mut nidx: usize = nr_n;
                for ni in 0..nr_n {
                    if nr_lo[ni] == to {
                        nidx = ni;
                        break;
                    }
                }
                if nidx < nr_n {
                    if nr_entry[nidx] == NONE {
                        let e = self.c.len();
                        if csr_sw {
                            if !omit {
                                self.c.store(8, x::RBP, x::at(x::RSP, rbp_off as i32));
                                nr_rbp_at = self.c.len() - e;
                                self.c.lea(x::RBP, x::at(x::RSP, rbp_off as i32));
                            }
                        } else if self.win {
                            self.c.alu_ri(x::SUB, 8, x::RSP, 40);
                        } else if omit {
                            self.c.alu_ri(x::SUB, 8, x::RSP, 8);
                        } else {
                            self.c.push(x::RBP);
                            self.c.mov_rr(8, x::RBP, x::RSP);
                        }
                        nr_pro_len = self.c.len() - e;
                        let bl = (nr_lo[nidx] - noret_at) as usize;
                        let bh = (nr_hi[nidx] - noret_at) as usize;
                        for bi in bl..bh {
                            self.c.byte(nr_bytes[bi]);
                        }
                        if self.win && !csr_sw && (bh == bl || nr_bytes[bh - 1] != 0xCC && nr_bytes[bh - 1] != 0x0B) {
                            self.c.byte(0xCC);
                        }
                        for rq in 0..nr_rels.len() {
                            let ridx = (nr_rels[rq] >> 32) as usize;
                            let roff = nr_rels[rq] as u32;
                            if roff >= bl as u32 && roff < bh as u32 {
                                self.cr.rels.index_mut(ridx).at = e + nr_pro_len + (roff - bl as u32);
                            }
                        }
                        for rq in 0..nr_rows.len() {
                            let ridx = (nr_rows[rq] >> 32) as usize;
                            let roff = nr_rows[rq] as u32;
                            if roff >= bl as u32 && roff < bh as u32 {
                                self.cr.rows[ridx] = (e + nr_pro_len + (roff - bl as u32)) as u64 << 32 | self.cr.rows[ridx] & 0xFFFFFFFF;
                            }
                        }
                        nr_entry[nidx] = e;
                        nr_spans.push(e);
                        nr_spans.push(self.c.len());
                    }
                    to = nr_entry[nidx];
                    self.c.land(at, to);
                    continue;
                }
            }
            if to > body_n {
                to = body_n;
            }
            if sw && at < ra && to == body_n {
                if wret == NONE {
                    wret = self.c.len();
                    for k in body_n..core_at {
                        self.c.byte(f.tpl[(k - body_n) as usize]);
                    }
                    self.c.ret();
                }
                to = wret;
            } else if sw && at < ra && to == ra && q < self.cr.fix.len() {
                inl = true;
            } else if sw && at < ra && to >= ra {
                to = (switch f.enter.get(&to) {
                    Some(e) => *e,
                    None => {
                        let e = self.c.len();
                        for k in 0..pl {
                            self.c.byte(pro.b[k as usize]);
                        }
                        let j = self.c.jmp32();
                        self.c.land(j, to);
                        f.enter.insert(to, e);
                        f.stubs.push(e);
                        f.stubs.push(self.c.len());
                        e
                    },
                });
            } else if sw && at >= ra && to < ra {
                to = (switch f.leave.get(&to) {
                    Some(e) => *e,
                    None => {
                        let e = self.c.len();
                        let leave_end = ast::pick(csr_sw, csr_end, core_end);
                        for k in core_at..leave_end {
                            self.c.byte(f.tpl[(k - body_n) as usize]);
                        }
                        let j = self.c.jmp32();
                        self.c.land(j, to);
                        f.leave.insert(to, e);
                        f.lstubs.push(e);
                        f.lstubs.push(self.c.len());
                        e
                    },
                });
            }
            if q >= self.cr.fix.len() {
                f.jto.push(to);
                continue;
            }
            if !sw && self.c.b[at as usize - 1] == 0xE9 && to < self.c.len() && self.c.b[to as usize] == 0xC3 {
                self.c.b[at as usize - 1] = 0xC3;
                self.c.cut(at, 4);
                f.rets.push(at);
                continue;
            }
            self.c.land(at, to);
        }
        if f.rets.len() != 0 {
            f.rets.sort();
            let mut w: usize = 0;
            let mut q: usize = 0;
            for j in 0..self.c.jumps.len() {
                let at = self.c.jumps[j];
                while q < f.rets.len() && f.rets[q] < at {
                    q += 1;
                }
                if q < f.rets.len() && f.rets[q] == at {
                    continue;
                }
                self.c.jumps[w] = at;
                w += 1;
            }
            self.c.jumps.truncate(w);
        }
        for q in 0..self.cr.epi.len() {
            self.c.land(self.cr.epi[q], body_n);
        }
        for q in 0..self.cr.fix.len() {
            f.cands.push((self.cr.fix[q] >> 32) as u32);
        }
        self.c.unreached(&f.cands, &f.jto);
        self.calls.truncate(0);
        if (self.cr.p().split & ob::SPLIT_FUNCS) != 0 {
            {
                let lv = &self.cr.lv;
                let mf = &self.mir.mf;
                let tmp = &mut self.cr.ctmp;
                tmp.truncate(0);
                for b in 0..mf.blocks.len() {
                    if b < self.cr.blk_at.len() && self.cr.blk_at[b] != NONE && self.cr.blk_at[b] < body_n {
                        tmp.push(self.cr.blk_at[b] as u64 << 32 | b as u64);
                    }
                }
                tmp.sort();
                let nb = tmp.len();
                for q in 0..self.cr.rels.len() {
                    let r = self.cr.rels[q];
                    if r.kind != x::R_PLT32 {
                        continue;
                    }
                    let w = if r.at >= body_n {
                        ob::CALL_UNIT
                    } else {
                        let mut lo: usize = 0;
                        let mut hi = nb;
                        while lo < hi {
                            let mid = (lo + hi) / 2;
                            if (tmp[mid] >> 32) as u32 <= r.at {
                                lo = mid + 1;
                            } else {
                                hi = mid;
                            }
                        }
                        if lo == 0 {
                            continue;
                        }
                        let mb = (tmp[lo - 1] as u32) as usize;
                        let lk = mf.blocks[mb].lir_blk;
                        if lk != NONE && lk as usize < lv.inner.len() {
                            lv.runs(lk, ob::CALL_UNIT)
                        } else if (mf.blocks[mb].flags & BLOCK_RARE) != 0 {
                            0u32
                        } else {
                            ob::CALL_UNIT
                        }
                    };
                    if w != 0 {
                        tmp.push(r.sym as u64 << 32 | w as u64);
                    }
                }
                let n = tmp.len();
                tmp[nb..n].sort();
                let mut q = nb;
                while q < n {
                    let to = (tmp[q] >> 32) as u32;
                    let mut w: u64 = 0;
                    while q < n && (tmp[q] >> 32) as u32 == to {
                        w += tmp[q] & 0xFFFFFFFF;
                        q += 1;
                    }
                    self.calls.push(ob::OCall { from: 0, to: to, w: w.min(0xFFFFFFFF) as u32 });
                }
            }
        }
        // Phase 4: pack all offset tables into `f.ats`, run jump relaxation and
        // hot-loop NOP alignment, then unpack remapped offsets and emit object bytes.
        for q in 0..self.cr.rels.len() {
            f.ats.push(self.cr.rels[q].at);
        }
        let row_lim = if nr_n > 0 {
            self.c.len()
        } else {
            body_n
        };
        for q in 0..self.cr.rows.len() {
            f.ats.push(((self.cr.rows[q] >> 32) as u32).min(row_lim));
        }
        f.ats.extend_from_slice(&f.jto);
        let cjt0 = f.ats.len();
        for q in 0..self.cjt.len() {
            f.ats.push(self.cjt[q].3);
            f.ats.push(self.cjt[q].4);
        }
        let lp0 = f.ats.len();
        if self.cr.p().fit_lines {
            let lv = &self.cr.lv;
            for q in 0..self.cr.blk_at.len() {
                if self.cr.blk_at[q] != NONE && self.cr.blk_at[q] < body_n {
                    f.starts.push(self.cr.blk_at[q]);
                }
            }
            f.starts.sort();
            f.lend.resize_default(lv.inner.len());
            f.lcalls.resize_default(lv.inner.len());
            {
                let mf = &self.mir.mf;
                let mut lstart = Vector::<u32>::new();
                fill(&mut lstart, lv.inner.len(), NONE);
                for mb in 0..mf.blocks.len() {
                    if mb >= self.cr.blk_at.len() || self.cr.blk_at[mb] == NONE || self.cr.blk_at[mb] >= body_n {
                        continue;
                    }
                    let j = mf.blocks[mb].lir_blk;
                    if j == NONE || j as usize >= lv.rare.len() || lv.rare[j as usize] {
                        continue;
                    }
                    let at = self.cr.blk_at[mb];
                    let mut n: usize = 0;
                    let mut hi = f.starts.len();
                    while n < hi {
                        let mid = (n + hi) / 2;
                        if f.starts[mid] <= at {
                            n = mid + 1;
                        } else {
                            hi = mid;
                        }
                    }
                    let e = if n < f.starts.len() {
                        f.starts[n]
                    } else {
                        body_n
                    };
                    let mblk = mf.blocks[mb];
                    let mut call = false;
                    for ii in mblk.lo..mblk.hi {
                        if mf.insts[ii as usize].op == xmir::MI_CALL {
                            call = true;
                            break;
                        }
                    }
                    let mut h = lv.inner[j as usize];
                    while h != NONE {
                        if lstart[h as usize] == NONE || at < lstart[h as usize] {
                            lstart[h as usize] = at;
                        }
                        if f.lend[h as usize] < e {
                            *f.lend.index_mut(h as usize) = e;
                        }
                        if call {
                            *f.lcalls.index_mut(h as usize) = true;
                        }
                        h = lv.parent[h as usize];
                    }
                }
                for q in 1..lv.order.len() {
                    let k = lv.order[q] as usize;
                    if lv.inner[k] == k as u32 && f.lcalls[k] && lstart[k] != NONE && lstart[k] < f.lend[k] {
                        f.ats.push(lstart[k]);
                        f.ats.push(f.lend[k]);
                    }
                }
            }
        }
        let nlp = (f.ats.len() - lp0) / 2;
        f.ats.extend_from_slice(&nr_spans);
        f.ats.extend_from_slice(&f.stubs);
        f.ats.extend_from_slice(&f.lstubs);
        f.ats.push(wstub_start);
        f.ats.push(wstub_end);
        f.ats.push(tails_end);
        f.ats.push(ra);
        f.ats.push(body_n);
        if self.cr.p().align_loops {
            {
                let lv = &self.cr.lv;
                let mf = &self.mir.mf;
                let nmb = mf.blocks.len();
                let mut best_at = Vector::<u32>::new();
                fill(&mut best_at, lv.inner.len(), NONE);
                for p in 0..nmb {
                    let pb = mf.blocks[p];
                    if (pb.flags & BLOCK_RARE) != 0 || p >= self.cr.blk_at.len() || self.cr.blk_at[p] == NONE {
                        continue;
                    }
                    let p_at = self.cr.blk_at[p];
                    let plk = pb.lir_blk;
                    let plh = if plk != NONE && plk as usize < lv.inner.len() && !lv.rare[plk as usize] {
                        lv.inner[plk as usize]
                    } else {
                        NONE
                    };
                    let succs: [u32; 2] = [pb.succ0, pb.succ1];
                    for si in 0..2usize {
                        let mb = succs[si] as usize;
                        if mb == 0 || mb >= nmb || mb >= self.cr.blk_at.len() {
                            continue;
                        }
                        let mb_at = self.cr.blk_at[mb];
                        if mb_at == NONE || mb_at >= body_n || p_at < mb_at {
                            continue;
                        }
                        let blk = mf.blocks[mb];
                        if (blk.flags & BLOCK_RARE) != 0 || blk.loop_depth == 0 {
                            continue;
                        }
                        let lk = blk.lir_blk;
                        if lk == NONE || lk as usize >= lv.inner.len() || lv.rare[lk as usize] {
                            continue;
                        }
                        let lh = lv.inner[lk as usize];
                        if lh == NONE || plk != NONE && plh != lh {
                            continue;
                        }
                        if best_at[lh as usize] == NONE || mb_at < best_at[lh as usize] {
                            best_at[lh as usize] = mb_at;
                        }
                    }
                }
                for lh in 0..best_at.len() {
                    if best_at[lh] != NONE && best_at[lh] != 0 {
                        f.heads.push(best_at[lh]);
                    }
                }
                f.heads.sort();
                let mut wr: usize = 0;
                for i in 0..f.heads.len() {
                    if wr == 0 || f.heads[i] != f.heads[wr - 1] {
                        f.heads[wr] = f.heads[i];
                        wr += 1;
                    }
                }
                f.heads.truncate(wr);
            }
        }
        let ins_at = ast::pick(inl, ra, x::NO_INS);
        let ins_n = ast::pick(inl, pl, 0);
        self.c.relax(&mut f.ats, &f.heads, lead, ins_at, pro.b[0..ins_n as usize]);
        for q in 0..self.cr.rels.len() {
            self.cr.rels.index_mut(q).at = f.ats[q];
        }
        let nr = self.cr.rels.len();
        for q in 0..self.cr.rows.len() {
            self.cr.rows[q] = f.ats[nr + q] as u64 << 32 | self.cr.rows[q] & 0xFFFFFFFF;
        }
        for q in 0..f.jto.len() {
            f.jto[q] = f.ats[nr + self.cr.rows.len() + q];
        }
        for ci in 0..self.cjt.len() {
            let (jt_start, span, ro_off, _, _, rel_idx) = self.cjt[ci];
            let movzx_at = f.ats[cjt0 + 2 * ci] as usize;
            let lea_disp_at = f.ats[cjt0 + 2 * ci + 1] as usize;
            let mut min_off = NONE;
            let mut max_off = 0u32;
            for x in 0..span as usize {
                let to = f.jto[jt_start as usize + x];
                if to < min_off {
                    min_off = to;
                }
                if to > max_off {
                    max_off = to;
                }
            }
            let disp = ((min_off as i64 - (lea_disp_at as i64 + 4)) as i32) as u32;
            self.c.b[lea_disp_at] = (disp & 0xFF) as u8;
            self.c.b[lea_disp_at + 1] = (disp >> 8 & 0xFF) as u8;
            self.c.b[lea_disp_at + 2] = (disp >> 16 & 0xFF) as u8;
            self.c.b[lea_disp_at + 3] = (disp >> 24 & 0xFF) as u8;
            let range = max_off - min_off;
            if range <= 255 {
                let ro = self.cr.obj().secs.index_mut(ob::S_RODATA as usize);
                for x in 0..span as usize {
                    ro.bytes[ro_off as usize + x] = (f.jto[jt_start as usize + x] - min_off) as u8;
                }
            } else if range <= 65535 {
                self.c.b[movzx_at + 2] = 0xB7;
                self.c.b[movzx_at + 4] |= 0x40;
                let mut bs = Vector::<u8>::new();
                for x in 0..span as usize {
                    let v = f.jto[jt_start as usize + x] - min_off;
                    bs.push((v & 0xFF) as u8);
                    bs.push((v >> 8 & 0xFF) as u8);
                }
                let new_tk = self.cr.rodata_sym("__sc_tab.", &bs, 1);
                self.cr.rels.index_mut(rel_idx as usize).sym = new_tk;
            } else {
                self.c.b[movzx_at + 1] = 0x8B;
                self.c.b[movzx_at + 2] = 0x14;
                self.c.b[movzx_at + 3] = 0x80 | self.c.b[movzx_at + 4];
                self.c.b[movzx_at + 4] = 0x90;
                let mut bs = Vector::<u8>::new();
                for x in 0..span as usize {
                    let v = f.jto[jt_start as usize + x] - min_off;
                    bs.push((v & 0xFF) as u8);
                    bs.push((v >> 8 & 0xFF) as u8);
                    bs.push((v >> 16 & 0xFF) as u8);
                    bs.push((v >> 24 & 0xFF) as u8);
                }
                let new_tk = self.cr.rodata_sym("__sc_tab.", &bs, 2);
                self.cr.rels.index_mut(rel_idx as usize).sym = new_tk;
            }
        }
        let body_end = f.ats[f.ats.len() - 1];
        let framed_at = f.ats[f.ats.len() - 2];
        let framed_end = f.ats[f.ats.len() - 3];
        let wstub_e = f.ats[f.ats.len() - 4];
        let wstub_s = f.ats[f.ats.len() - 5];
        let nls = f.lstubs.len();
        for q in 0..nls {
            f.lstubs[q] = f.ats[f.ats.len() - 5 - nls + q];
        }
        let ns = f.stubs.len();
        for q in 0..ns {
            f.stubs[q] = f.ats[f.ats.len() - 5 - nls - ns + q];
        }
        let nnr = nr_spans.len();
        for q in 0..nnr {
            nr_spans[q] = f.ats[f.ats.len() - 5 - nls - ns - nnr + q];
        }
        let p = self.cr.p();
        let ps = p.syms[s as usize];
        let o = self.cr.obj();
        let bn = if self.base {
            format("{}.base", p.spell(ps.name))
        } else if self.cr.copy_k != 0 {
            format("{}.l{}", p.spell(ps.name), self.cr.copy_k)
        } else {
            String::new()
        };
        let k2 = o.sym(
            if self.base || self.cr.copy_k != 0 {
                bn.as_str()
            } else {
                p.spell(ps.name)
            },
        );
        let size = lead + self.c.len();
        let sec = place::text_section(o, p, ps, self.cold_text());
        if sec == ob::NOSEC {
            return self.cr.refuse("too many sections");
        }
        let inner = self.base || self.cr.copy_k != 0;
        let fl = place::func_flags(ps, !self.cr.local && !inner, !inner);
        for q in 0..nlp {
            let ls = lead + f.ats[lp0 + 2 * q];
            let le = lead + f.ats[lp0 + 2 * q + 1];
            if le > ls && le - ls <= LINE {
                f.loops.push(ls as u64 << 32 | le as u64);
            }
        }
        let (fal, fill) = if self.cr.p().fit_lines {
            line_fit(size, &f.loops)
        } else {
            (4u8, 0u8)
        };
        let at = o.define_led(k2, sec, fal, fill, size, fl);
        if csr_sw {
            o.put(sec, pro_warm.b[0..lead as usize]);
        } else {
            o.put(sec, pro.b[0..lead as usize]);
        }
        o.put(sec, self.c.b[0..self.c.b.len()]);
        for q in 0..self.cr.rels.len() {
            let r = self.cr.rels[q];
            o.reloc(sec, r.kind, at as u32 + lead + r.at, r.sym, r.addend);
        }
        for q in 0..self.calls.len() {
            o.calls.push(ob::OCall { from: k2, to: self.calls[q].to, w: self.calls[q].w });
        }
        for q in 0..f.jto.len() {
            let (e, t, _, _) = self.jt[q];
            if e != NONE {
                o.reloc_part(ob::S_RODATA, x::R_PC32, e, k2, lead + f.jto[q] + e - t);
            }
        }
        if p.debug {
            let b = self.cr.b();
            let nocall = self.pm || b.sig != NONE && if self.win {
                self.sc_self && w64::pairs_in(b, b.sig) || self.sc_wide_self && (w64::wide_ret(b, b.sig) || w64::wide_arg(
                    b,
                    b.sig,
                ))
            } else {
                self.sc_wide_self && cc::sc_differs(b, b.sig, self.cr.ptr, self.cr.vregs)
            };
            dw::rows(o, b, k2, size, lead, &self.cr.rows, body_end, 1, nocall);
        }
        // Phase 5: compute IPRA register-clobber summary and emit Win64 `.pdata`/`.xdata`
        // or SysV DWARF CFI unwind records (handling shrink-wrap sub-ranges).
        self.last_ipra = self.compute_ipra(s, csr, !omit, pro.written | pro_warm.written, ind_tail);
        let c0 = o.cfi.len() as u32;
        if self.win && csr_sw {
            let empty_u32 = Vector::<u32>::new();
            let empty_u8 = Vector::<u8>::new();
            let fa = lead + if inl {
                self.c.ins_placed
            } else {
                framed_at
            };
            win_unwind_csr(
                &mut o.cfi,
                pl_warm,
                pl_warm,
                total,
                0,
                NONE,
                &empty_u32,
                &empty_u8,
                0,
                &empty_u32,
                &empty_u8,
                0,
            );
            o.frames.push(ob::OFrame { sym: k2, size: fa, cfi_at: c0, cfi_len: o.cfi.len() as u32 - c0, off: 0 });
            if lead + framed_end > fa {
                let c1 = o.cfi.len() as u32;
                if inl {
                    win_unwind_csr(
                        &mut o.cfi,
                        pl,
                        0,
                        total,
                        rbp_save_at,
                        rbp_off,
                        &f.push_at,
                        &f.regs,
                        gp_save,
                        &f.xsave_at,
                        &f.xregs,
                        xsave,
                    );
                } else {
                    f.zs.resize_default(f.regs.len());
                    f.zx.resize_default(f.xregs.len());
                    win_unwind_csr(&mut o.cfi, 0, 0, total, 0, rbp_off, &f.zs, &f.regs, gp_save, &f.zx, &f.xregs, xsave);
                }
                o.frames.push(
                    ob::OFrame {
                        sym: k2,
                        size: lead + framed_end - fa,
                        cfi_at: c1,
                        cfi_len: o.cfi.len() as u32 - c1,
                        off: fa,
                    },
                );
            }
            if wstub_e > wstub_s {
                let c2 = o.cfi.len() as u32;
                win_unwind_csr(&mut o.cfi, 0, 0, total, 0, NONE, &empty_u32, &empty_u8, 0, &empty_u32, &empty_u8, 0);
                o.frames.push(
                    ob::OFrame {
                        sym: k2,
                        size: wstub_e - wstub_s,
                        cfi_at: c2,
                        cfi_len: o.cfi.len() as u32 - c2,
                        off: lead + wstub_s,
                    },
                );
            }
            for q in 0..ns / 2 {
                let c3 = o.cfi.len() as u32;
                win_unwind_csr(
                    &mut o.cfi,
                    pl,
                    0,
                    total,
                    rbp_save_at,
                    rbp_off,
                    &f.push_at,
                    &f.regs,
                    gp_save,
                    &f.xsave_at,
                    &f.xregs,
                    xsave,
                );
                let s0 = lead + f.stubs[2 * q];
                o.frames.push(
                    ob::OFrame {
                        sym: k2,
                        size: f.stubs[2 * q + 1] - f.stubs[2 * q],
                        cfi_at: c3,
                        cfi_len: o.cfi.len() as u32 - c3,
                        off: s0,
                    },
                );
            }
            for q in 0..nls / 2 {
                let c4 = o.cfi.len() as u32;
                f.zs.resize_default(f.regs.len());
                f.zx.resize_default(f.xregs.len());
                win_unwind_csr(&mut o.cfi, 0, 0, total, 0, rbp_off, &f.zs, &f.regs, gp_save, &f.zx, &f.xregs, xsave);
                let l0 = lead + f.lstubs[2 * q];
                o.frames.push(
                    ob::OFrame {
                        sym: k2,
                        size: f.lstubs[2 * q + 1] - f.lstubs[2 * q],
                        cfi_at: c4,
                        cfi_len: o.cfi.len() as u32 - c4,
                        off: l0,
                    },
                );
            }
            for q in 0..nnr / 2 {
                let c5 = o.cfi.len() as u32;
                let n0 = lead + nr_spans[2 * q];
                let n1 = lead + nr_spans[2 * q + 1];
                if omit {
                    win_unwind_csr(&mut o.cfi, 0, 0, total, 0, NONE, &empty_u32, &empty_u8, 0, &empty_u32, &empty_u8, 0);
                } else {
                    win_unwind_csr(
                        &mut o.cfi,
                        nr_pro_len,
                        0,
                        total,
                        nr_rbp_at,
                        rbp_off,
                        &empty_u32,
                        &empty_u8,
                        0,
                        &empty_u32,
                        &empty_u8,
                        0,
                    );
                }
                o.frames.push(
                    ob::OFrame { sym: k2, size: n1 - n0, cfi_at: c5, cfi_len: o.cfi.len() as u32 - c5, off: n0 },
                );
            }
            return true;
        }
        if self.win && sw {
            let empty_u32 = Vector::<u32>::new();
            let empty_u8 = Vector::<u8>::new();
            let fa = if inl {
                self.c.ins_placed
            } else {
                framed_at
            };
            if framed_end > fa {
                if inl {
                    win_unwind(
                        &mut o.cfi,
                        pl,
                        !omit,
                        &f.push_at,
                        &f.regs,
                        alloc_end,
                        local,
                        &f.xsave_at,
                        &f.xregs,
                        xsave,
                        fp,
                        fp_at,
                    );
                } else {
                    f.zs.resize_default(f.regs.len());
                    f.zx.resize_default(f.xregs.len());
                    win_unwind(&mut o.cfi, 0, !omit, &f.zs, &f.regs, 0, local, &f.zx, &f.xregs, xsave, fp, 0);
                }
                o.frames.push(
                    ob::OFrame { sym: k2, size: framed_end - fa, cfi_at: c0, cfi_len: o.cfi.len() as u32 - c0, off: fa },
                );
            }
            for q in 0..ns / 2 {
                let c1 = o.cfi.len() as u32;
                win_unwind(
                    &mut o.cfi,
                    pl,
                    !omit,
                    &f.push_at,
                    &f.regs,
                    alloc_end,
                    local,
                    &f.xsave_at,
                    &f.xregs,
                    xsave,
                    fp,
                    fp_at,
                );
                let s0 = f.stubs[2 * q];
                o.frames.push(
                    ob::OFrame {
                        sym: k2,
                        size: f.stubs[2 * q + 1] - s0,
                        cfi_at: c1,
                        cfi_len: o.cfi.len() as u32 - c1,
                        off: s0,
                    },
                );
            }
            for q in 0..nls / 2 {
                let c2 = o.cfi.len() as u32;
                f.zs.resize_default(f.regs.len());
                f.zx.resize_default(f.xregs.len());
                win_unwind(&mut o.cfi, 0, !omit, &f.zs, &f.regs, 0, local, &f.zx, &f.xregs, xsave, fp, 0);
                let l0 = f.lstubs[2 * q];
                o.frames.push(
                    ob::OFrame {
                        sym: k2,
                        size: f.lstubs[2 * q + 1] - l0,
                        cfi_at: c2,
                        cfi_len: o.cfi.len() as u32 - c2,
                        off: l0,
                    },
                );
            }
            for q in 0..nnr / 2 {
                let c3 = o.cfi.len() as u32;
                let n0 = nr_spans[2 * q];
                let n1 = nr_spans[2 * q + 1];
                win_unwind(&mut o.cfi, 4, false, &empty_u32, &empty_u8, 4, 40, &empty_u32, &empty_u8, 0, NOREG, 0);
                o.frames.push(
                    ob::OFrame { sym: k2, size: n1 - n0, cfi_at: c3, cfi_len: o.cfi.len() as u32 - c3, off: n0 },
                );
            }
            return true;
        }
        if self.win {
            win_unwind(
                &mut o.cfi,
                pl,
                !omit,
                &f.push_at,
                &f.regs,
                alloc_end,
                local,
                &f.xsave_at,
                &f.xregs,
                xsave,
                fp,
                fp_at,
            );
            o.frames.push(ob::OFrame { sym: k2, size: size, cfi_at: c0, cfi_len: o.cfi.len() as u32 - c0 });
            return true;
        }
        if csr_sw {
            cfa_advance(&mut o.cfi, lead);
            o.cfi.push(0x0E);
            ob::uleb(&mut o.cfi, 8 + total);
            let mut cur_pc = lead;
            let dr: []u8 = DWARF_REG;
            if framed_end > framed_at {
                cfa_advance(&mut o.cfi, framed_at);
                o.cfi.push(0x0A);
                if !omit {
                    o.cfi.push(0x80 | 6);
                    ob::uleb(&mut o.cfi, (8 + total - rbp_off) / 8);
                }
                for k in 0..f.regs.len() {
                    o.cfi.push(0x80 | dr[f.regs[k] as usize]);
                    ob::uleb(&mut o.cfi, (8 + total - (gp_save + 8 * k as u32)) / 8);
                }
                cur_pc = lead + framed_at;
                if lead + framed_end > cur_pc && lead + framed_end < size {
                    cfa_advance(&mut o.cfi, lead + framed_end - cur_pc);
                    o.cfi.push(0x0B);
                    cur_pc = lead + framed_end;
                }
            }
            let mut spans = Vector::<u64>::new();
            for q in 0..ns / 2 {
                spans.push((lead + f.stubs[2 * q]) as u64 << 34 | (lead + f.stubs[2 * q + 1]) as u64 << 2 | 1u64);
            }
            for q in 0..nls / 2 {
                spans.push((lead + f.lstubs[2 * q]) as u64 << 34 | (lead + f.lstubs[2 * q + 1]) as u64 << 2);
            }
            if !omit {
                for q in 0..nnr / 2 {
                    spans.push((lead + nr_spans[2 * q]) as u64 << 34 | (lead + nr_spans[2 * q + 1]) as u64 << 2 | 2u64);
                }
            }
            spans.sort();
            for si in 0..spans.len() {
                let sp = spans[si];
                let s0 = (sp >> 34) as u32;
                let s1 = (sp >> 2 & 0xFFFFFFFFu64) as u32;
                let kind = sp & 3;
                let st = if kind == 1 && s0 + pl < s1 {
                    s0 + pl
                } else if kind == 2 && s0 + nr_pro_len < s1 {
                    s0 + nr_pro_len
                } else {
                    s0
                };
                if st >= cur_pc && s1 > st {
                    cfa_advance(&mut o.cfi, st - cur_pc);
                    o.cfi.push(0x0A);
                    if !omit {
                        o.cfi.push(0x80 | 6);
                        ob::uleb(&mut o.cfi, (8 + total - rbp_off) / 8);
                    }
                    if kind != 2 {
                        for k in 0..f.regs.len() {
                            o.cfi.push(0x80 | dr[f.regs[k] as usize]);
                            ob::uleb(&mut o.cfi, (8 + total - (gp_save + 8 * k as u32)) / 8);
                        }
                    }
                    cfa_advance(&mut o.cfi, s1 - st);
                    o.cfi.push(0x0B);
                    cur_pc = s1;
                }
            }
            o.frames.push(ob::OFrame { sym: k2, size: size, cfi_at: c0, cfi_len: o.cfi.len() as u32 - c0 });
            return true;
        }
        if sw {
            let mut cur_pc: u32 = 0;
            let dr: []u8 = DWARF_REG;
            if framed_end > framed_at {
                cfa_advance(&mut o.cfi, framed_at);
                o.cfi.push(0x0A);
                if !omit {
                    o.cfi.push(0x0E);
                    o.cfi.push(16);
                    o.cfi.push(0x80 | 6);
                    o.cfi.push(2);
                    o.cfi.push(0x0D);
                    o.cfi.push(6);
                } else if local != 0 || npush != 0 {
                    o.cfi.push(0x0E);
                    ob::uleb(&mut o.cfi, 8 + 8 * npush + local);
                }
                for k in 0..f.regs.len() {
                    o.cfi.push(0x80 | dr[f.regs[k] as usize]);
                    o.cfi.push((ast::pick(omit, 2u32, 3u32) + k as u32) as u8);
                }
                cur_pc = framed_at;
                if framed_end > cur_pc && framed_end < size {
                    cfa_advance(&mut o.cfi, framed_end - cur_pc);
                    o.cfi.push(0x0B);
                    cur_pc = framed_end;
                }
            }
            let mut spans = Vector::<u64>::new();
            for q in 0..ns / 2 {
                spans.push(f.stubs[2 * q] as u64 << 34 | f.stubs[2 * q + 1] as u64 << 2 | 1u64);
            }
            for q in 0..nls / 2 {
                spans.push(f.lstubs[2 * q] as u64 << 34 | f.lstubs[2 * q + 1] as u64 << 2);
            }
            for q in 0..nnr / 2 {
                spans.push(nr_spans[2 * q] as u64 << 34 | nr_spans[2 * q + 1] as u64 << 2 | 2u64);
            }
            spans.sort();
            for si in 0..spans.len() {
                let sp = spans[si];
                let s0 = (sp >> 34) as u32;
                let s1 = (sp >> 2 & 0xFFFFFFFFu64) as u32;
                let kind = sp & 3;
                let st = if kind == 1 && s0 + pl < s1 {
                    s0 + pl
                } else if kind == 2 && s0 + nr_pro_len < s1 {
                    s0 + nr_pro_len
                } else {
                    s0
                };
                if st >= cur_pc && s1 > st {
                    cfa_advance(&mut o.cfi, st - cur_pc);
                    o.cfi.push(0x0A);
                    if kind == 2 {
                        if !omit {
                            o.cfi.push(0x0E);
                            o.cfi.push(16);
                            o.cfi.push(0x80 | 6);
                            o.cfi.push(2);
                            o.cfi.push(0x0D);
                            o.cfi.push(6);
                        } else {
                            o.cfi.push(0x0E);
                            o.cfi.push(16);
                        }
                    } else {
                        if !omit {
                            o.cfi.push(0x0E);
                            o.cfi.push(16);
                            o.cfi.push(0x80 | 6);
                            o.cfi.push(2);
                            o.cfi.push(0x0D);
                            o.cfi.push(6);
                        } else if local != 0 || npush != 0 {
                            o.cfi.push(0x0E);
                            ob::uleb(&mut o.cfi, 8 + 8 * npush + local);
                        }
                        for k in 0..f.regs.len() {
                            o.cfi.push(0x80 | dr[f.regs[k] as usize]);
                            o.cfi.push((ast::pick(omit, 2u32, 3u32) + k as u32) as u8);
                        }
                    }
                    cfa_advance(&mut o.cfi, s1 - st);
                    o.cfi.push(0x0B);
                    cur_pc = s1;
                }
            }
            o.frames.push(ob::OFrame { sym: k2, size: size, cfi_at: c0, cfi_len: o.cfi.len() as u32 - c0 });
            return true;
        }
        if omit {
            let dr: []u8 = DWARF_REG;
            let mut was: u32 = 0;
            for k in 0..f.regs.len() {
                cfa_advance(&mut o.cfi, f.push_at[k] - was);
                was = f.push_at[k];
                o.cfi.push(0x0E);
                o.cfi.push((16 + 8 * k) as u8);
                o.cfi.push(0x80 | dr[f.regs[k] as usize]);
                o.cfi.push((2 + k) as u8);
            }
            if local != 0 {
                cfa_advance(&mut o.cfi, alloc_end - was);
                o.cfi.push(0x0E);
                ob::uleb(&mut o.cfi, 8 + 8 * npush + local);
            }
            o.frames.push(ob::OFrame { sym: k2, size: size, cfi_at: c0, cfi_len: o.cfi.len() as u32 - c0 });
            return true;
        }
        o.cfi.push(0x40 | 1);
        o.cfi.push(0x0E);
        o.cfi.push(16);
        o.cfi.push(0x80 | 6);
        o.cfi.push(2);
        o.cfi.push(0x40 | 3);
        o.cfi.push(0x0D);
        o.cfi.push(6);
        if npush != 0 {
            let dr: []u8 = DWARF_REG;
            cfa_advance(&mut o.cfi, push_end - 4);
            for k in 0..f.regs.len() {
                o.cfi.push(0x80 | dr[f.regs[k] as usize]);
                o.cfi.push((3 + k) as u8);
            }
        }
        o.frames.push(ob::OFrame { sym: k2, size: size, cfi_at: c0, cfi_len: o.cfi.len() as u32 - c0 });
        return true;
    }

    /// Emit package data symbol `s` into `self.cr.o`; return false with `self.cr.err` on failure.
    pub(package) fn data(self: &mut Self, s: u32, local: bool) bool {
        return self.cr.data(self.cr.p(), s, local, self.win, x::R_ABS64);
    }
}

const fn ymm_ret_parts(lay: &ab::CallLayout) bool {
    if lay.ret.kind != ab::L_REG {
        return false;
    }
    for k in lay.ret.p0..lay.ret.p0 + lay.ret.n as u32 {
        if lay.parts[k as usize].v && lay.parts[k as usize].size >= 32 {
            return true;
        }
    }
    return false;
}

/// Return true when x86-64 keeps `O_VOP` or vector conversion `t` for native SSE/AVX/AVX-512 lowering.
pub(package) const fn keeps_vop(cpu: Cpu, b: &Body, i: u32, t: Inst) bool {
    return xsimd::keeps_vop(cpu, b, i, t);
}

const fn x64_find_op(ops: &Vector<x::XOp>, byte_at: u32) u32 {
    let mut lo: usize = 0;
    let mut hi = ops.len();
    while lo < hi {
        let mid = lo + (hi - lo >> 1);
        let at = ops[mid].at;
        if at < byte_at {
            lo = mid + 1;
        } else if at > byte_at {
            hi = mid;
        } else {
            return mid as u32;
        }
    }
    return NONE;
}

const fn x64_find_u32(v: &Vector<u32>, key: u32) u32 {
    let mut lo: usize = 0;
    let mut hi = v.len();
    while lo < hi {
        let mid = lo + (hi - lo >> 1);
        let x = v[mid];
        if x < key {
            lo = mid + 1;
        } else if x > key {
            hi = mid;
        } else {
            return mid as u32;
        }
    }
    return NONE;
}

const fn x64_chain_start(c_lo: &Vector<u32>, pos: u32) u32 {
    return x64_find_u32(c_lo, pos);
}

const fn x64_chain_of(c_lo: &Vector<u32>, pos: u32) u32 {
    let mut lo: usize = 0;
    let mut hi = c_lo.len();
    while lo < hi {
        let mid = lo + (hi - lo >> 1);
        if c_lo[mid] <= pos {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return if lo == 0 {
        NONE
    } else {
        (lo - 1) as u32
    };
}

const fn x64_map_chain(c_lo: &Vector<u32>, delta: &Vector<i64>, body_n: u32, x: u32) u32 {
    if x >= body_n {
        return x;
    }
    let c = x64_chain_of(c_lo, x);
    return (x as i64 + delta[c as usize]) as u32;
}

lemma imm32_holds(k: u64, bits: u32)
    requires bits == 8 || bits == 16 || bits == 32 || bits == 64
    requires sign_extend(k, bits) >= -2147483648 && sign_extend(k, bits) <= 2147483647
    ensures (((sign_extend(k, bits) as i32) as i64) as u64 & mask_of(bits)) == (k & mask_of(bits))
{}
