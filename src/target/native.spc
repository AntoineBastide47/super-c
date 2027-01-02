// Native backend dispatcher: prepares LIR packages and compiles function/data slices into Mach-O
// (macOS arm64/x86-64), ELF (Linux x86-64/arm64), COFF (Windows x86-64), or relocatable wasm32
// objects. Callers must run `prepare` once per package before `object*` when `needs_prepare` is
// true, and pass disjoint `ipra_ptr` slots across concurrent pieces.
import lir::ir as *;
import lir::opt as lopt;
import codegen::obj as ob;
import codegen::dwarf as dw;
import target::x64 as x;
import target::a64 as a;
import target::a64gen as gen;
import target::x64gen as xgen;
import target::macho as mo;
import target::elf as elf;
import target::coff as coff;
import target::table as tgt;
import target::wasmgen as wgen;
import target::wasmobj as wobj;
import target::assembler as asmr;
import target::ctxswitch as ctxs;
import target::win64 as w64;
import codegen::place as pl;
import codegen::vscalar as vsc;
import ast::ast as ast;

pub(package) const fn supported(os: i32, isa: i32) bool {
    return apple_arm64(os, isa) || linux_x64(os, isa) || linux_arm64(os, isa) || windows_x64(os, isa) || wasm32(os, isa);
}

pub(package) const fn supports_ipra(os: i32, isa: i32) bool {
    return apple_arm64(os, isa) || linux_arm64(os, isa) || linux_x64(os, isa) || windows_x64(os, isa);
}

/// Return `(gp_pool, fp_pool, min_free_gp)` caller-saved scratch registers eligible for top-down call-register avoidance (`codegen::reggraph`) on `(os, isa)`.
pub(package) const fn ipra_avoid_pool(os: i32, isa: i32) (u64, u64, u32) {
    if apple_arm64(os, isa) || linux_arm64(os, isa) {
        return (0xFE00u64, 0x3FFF0000_00000000u64, 1);
    }
    if linux_x64(os, isa) {
        return (0x300u64, 0x3F00_0000u64, 0);
    }
    if windows_x64(os, isa) {
        return (0x300u64, 0u64, 0);
    }
    return (0u64, 0u64, 0);
}

const fn apple_arm64(os: i32, isa: i32) bool {
    return tgt::callconv_of(os, isa).name == "apple-aapcs64" && tgt::obj_of(os).name == "macho";
}

const fn linux_x64(os: i32, isa: i32) bool {
    return tgt::os(os).name == "linux" && tgt::isa(isa).name == "x86_64";
}

const fn windows_x64(os: i32, isa: i32) bool {
    return tgt::os(os).name == "windows" && tgt::isa(isa).name == "x86_64";
}

const fn linux_arm64(os: i32, isa: i32) bool {
    return tgt::os(os).name == "linux" && tgt::callconv_of(os, isa).name == "aapcs64" && tgt::obj_of(os).name == "elf";
}

pub(package) const fn wasm32(os: i32, isa: i32) bool {
    return tgt::obj_of(os).name == "wasm" && tgt::isa(isa).name == "wasm32";
}

/// Whether `isa` is the x86-64 architecture.
pub(package) const fn is_x64(isa: i32) bool {
    return tgt::isa(isa).name == "x86_64";
}

pub(package) const LINK_NONE: u8 = 0;
pub(package) const LINK_MACHO: u8 = 1;
pub(package) const LINK_ELF_X64: u8 = 2;
pub(package) const LINK_ELF_A64: u8 = 3;
pub(package) const LINK_PE: u8 = 4;
pub(package) const LINK_WASM: u8 = 5;

pub(package) const OBJ_MACHO: u8 = 0;
pub(package) const OBJ_ELF: u8 = 1;
pub(package) const OBJ_COFF: u8 = 2;
pub(package) const OBJ_WASM: u8 = 3;

pub(package) const fn obj_kind(os: i32) u8 {
    let f = tgt::obj_of(os).name;
    if f == "macho" {
        return OBJ_MACHO;
    }
    if f == "coff" {
        return OBJ_COFF;
    }
    return ast::pick(f == "wasm", OBJ_WASM, OBJ_ELF);
}

pub(package) const fn own_linker(os: i32, isa: i32) u8 {
    if apple_arm64(os, isa) && tgt::os(os).sdk == tgt::SDK_NONE {
        return LINK_MACHO;
    }
    if linux_x64(os, isa) {
        return LINK_ELF_X64;
    }
    if linux_arm64(os, isa) {
        return LINK_ELF_A64;
    }
    if windows_x64(os, isa) {
        return LINK_PE;
    }
    return ast::pick(wasm32(os, isa), LINK_WASM, LINK_NONE);
}

const NONE16: u16 = 0xFFFF;

const fn ctx_op(p: &Package, s: u32) u16 {
    let b = &p.bodies[p.syms[s as usize].def as usize];
    if !b.naked {
        return NONE16;
    }
    for i in 0..b.insts.len() {
        let t = b.insts[i];
        if t.op == O_SYS && (t.aux == SYS_CTXSWAP || t.aux == SYS_CTXENTRY) {
            return t.aux;
        }
    }
    return NONE16;
}

const fn has_assumes(p: &Package) bool {
    for k in 0..p.bodies.len() {
        let b = &p.bodies[k];
        for i in 0..b.insts.len() {
            if b.insts[i].op == O_ASSUME {
                return true;
            }
        }
    }
    return false;
}

pub(package) fn needs_prepare(p: &Package, os: i32, isa: i32) bool {
    if has_assumes(p) {
        return true;
    }
    if wasm32(os, isa) {
        return true;
    }
    if apple_arm64(os, isa) || linux_arm64(os, isa) {
        let tk = ast::pick(apple_arm64(os, isa), w64::THUNK_APPLE_AAPCS64, w64::THUNK_AAPCS64);
        return vsc::needs_lower(p, gen::keeps_vop) || w64::needs_tail_prepare(p, tk) || w64::needs_thunks(p, tk);
    }
    if linux_x64(os, isa) {
        return vsc::needs_lower(p, xgen::keeps_vop) || w64::needs_tail_prepare(p, w64::THUNK_SYSV) || w64::needs_thunks(
            p,
            w64::THUNK_SYSV,
        );
    }
    if windows_x64(os, isa) {
        return vsc::needs_lower(p, xgen::keeps_vop) || w64::needs_tail_prepare(p, w64::THUNK_WIN64) || w64::needs_thunks(
            p,
            w64::THUNK_WIN64,
        );
    }
    return false;
}

/// Prepare `p` for native emission on `(os, isa)`: strip `O_ASSUME`, scalar-lower unkept vector ops, and synthesize C-ABI thunks (`win64::thunks`). Return false with `err` on failure.
pub(package) fn prepare(p: &mut Package, os: i32, isa: i32, err: &mut String) bool {
    for k in 0..p.bodies.len() {
        let _ = lopt::strip_assumes(&mut p.bodies[k]);
    }
    if wasm32(os, isa) {
        vsc::lower_package(p, true, false, wgen::keeps_vop);
        if !w64::thunks(p, w64::THUNK_WASM, err) {
            return false;
        }
        wgen::compute_pkg_mv_with(p, true, &mut p.wasm_mv);
        return true;
    }
    if apple_arm64(os, isa) || linux_arm64(os, isa) {
        vsc::lower_package(p, true, true, gen::keeps_vop);
        let tk = ast::pick(apple_arm64(os, isa), w64::THUNK_APPLE_AAPCS64, w64::THUNK_AAPCS64);
        w64::fold_tail_sret_copies(p, tk);
        w64::align_cabi_tail_callees(p, tk);
        return w64::thunks(p, tk, err);
    }
    if linux_x64(os, isa) {
        vsc::lower_package(p, false, false, xgen::keeps_vop);
        w64::fold_tail_sret_copies(p, w64::THUNK_SYSV);
        w64::align_cabi_tail_callees(p, w64::THUNK_SYSV);
        return w64::thunks(p, w64::THUNK_SYSV, err);
    }
    if windows_x64(os, isa) {
        vsc::lower_package(p, false, false, xgen::keeps_vop);
        w64::fold_tail_sret_copies(p, w64::THUNK_WIN64);
        w64::align_cabi_tail_callees(p, w64::THUNK_WIN64);
        return w64::thunks(p, w64::THUNK_WIN64, err);
    }
    return true;
}

/// Compile `funcs`, `datas`, and module-level assembly `text` of `p` into a target object in `out`; return false with `err` on unsupported LIR or assembly.
pub(package) fn object(
    p: &Package,
    os: i32,
    isa: i32,
    funcs: []u32,
    datas: []u32,
    text: str,
    out: &mut Vector<u8>,
    err: &mut String,
) bool {
    let mut syms = pl::Osyms::new();
    return object_with(p, os, isa, funcs, datas, text, out, err, &mut syms);
}

/// Compile an object into `out` like `object`, reusing and leaving `syms` cleared across objects.
pub(package) fn object_with(
    p: &Package,
    os: i32,
    isa: i32,
    funcs: []u32,
    datas: []u32,
    text: str,
    out: &mut Vector<u8>,
    err: &mut String,
    syms: &mut pl::Osyms,
) bool {
    let mut local_ipra = Vector::<u64>::new();
    let mut ip: *mut u64 = null;
    let mut il: usize = 0;
    let mut any_ipra_fn = false;
    if supports_ipra(os, isa) && funcs.len() > 1 {
        for i in 0..funcs.len() {
            let y = p.syms[funcs[i] as usize];
            if y.pkg_internal || y.linkage == SL_LOCAL {
                any_ipra_fn = true;
                break;
            }
        }
    }
    if any_ipra_fn {
        local_ipra.reserve(p.syms.len());
        for _ in 0..p.syms.len() {
            local_ipra.push(~0u64);
        }
        ip = local_ipra.as_mut_ptr();
        il = local_ipra.len();
    }
    return object_with_ipra(p, os, isa, funcs, datas, text, out, err, syms, ip, il, NONE, 0);
}

/// Reusable per-worker `Obj`, target generator, and object-writer buffers for `object_with_scratch`.
pub(package) struct ObjScratch {
    obj: ob::Obj,
    a64: Option<Box<gen::Gen>>,
    x64: Option<Box<xgen::Gen>>,
    wasm: Option<Box<wgen::Gen>>,
    macho: mo::MachoScratch,
    elf: elf::ElfScratch,
    coff: coff::CoffScratch,
}

extend ObjScratch {
    pub(package) fn new() ObjScratch {
        return ObjScratch {
            obj: ob::Obj::new(),
            a64: None,
            x64: None,
            wasm: None,
            macho: mo::MachoScratch::new(),
            elf: elf::ElfScratch::new(),
            coff: coff::CoffScratch::new(),
        };
    }

    /// Release bloated object/generator/writer buffers after an outlier large piece.
    pub(package) fn shrink_if_large(self: &mut Self) {
        self.obj.shrink_if_large();
        self.macho.shrink_if_large();
        self.elf.shrink_if_large();
        self.coff.shrink_if_large();
        if let Some(ga) = &mut self.a64 {
            ga.shrink_if_large();
        }
        if let Some(gx) = &mut self.x64 {
            gx.shrink_if_large();
        }
    }
}

/// Compile an object into `out` with optional bottom-up IPRA clobber table `ipra_ptr[0..ipra_len]`; pass `piece == NONE` for standalone intra-object IPRA.
pub(package) fn object_with_ipra(
    p: &Package,
    os: i32,
    isa: i32,
    funcs: []u32,
    datas: []u32,
    text: str,
    out: &mut Vector<u8>,
    err: &mut String,
    syms: &mut pl::Osyms,
    ipra_ptr: *mut u64,
    ipra_len: usize,
    piece: u32,
    my_scc: u32,
) bool {
    let mut sc = ObjScratch::new();
    let ok = object_with_scratch(p, os, isa, funcs, datas, text, out, err, &mut sc, ipra_ptr, ipra_len, piece, my_scc);
    if let Some(gx) = &mut sc.x64 {
        *syms = gx.take_osyms();
    } else if let Some(ga) = &mut sc.a64 {
        *syms = ga.take_osyms();
    }
    return ok;
}

/// Compile an object into `out` with IPRA like `object_with_ipra`, reusing `sc` across object pieces.
pub(package) fn object_with_scratch(
    p: &Package,
    os: i32,
    isa: i32,
    funcs: []u32,
    datas: []u32,
    text: str,
    out: &mut Vector<u8>,
    err: &mut String,
    sc: &mut ObjScratch,
    ipra_ptr: *mut u64,
    ipra_len: usize,
    piece: u32,
    my_scc: u32,
) bool {
    if text.len() != 0 && !supported(os, isa) {
        err.push_str("module-level assembly");
        return false;
    }
    if wasm32(os, isa) {
        return wasm_object(p, funcs, datas, text, out, err, sc);
    }
    let win = windows_x64(os, isa);
    let x64 = win || linux_x64(os, isa);
    let apple = apple_arm64(os, isa);
    if !x64 && !apple && !linux_arm64(os, isa) {
        err.push_str("no native backend for this target");
        return false;
    }
    sc.obj.clear();
    if x64 {
        sc.obj.code_fill = 0xCC;
    }
    let fmt = if apple {
        asmr::FMT_MACHO
    } else if win {
        asmr::FMT_COFF
    } else {
        asmr::FMT_ELF
    };
    let mut all = String::from_str(text);
    if x64 {
        let op: *const ob::Obj = &sc.obj;
        if sc.x64.is_none() {
            sc.x64 = Some(Box::new(xgen::Gen::new(p, &mut sc.obj, win)));
        } else {
            sc.x64.as_mut().unwrap().rebind(p, &mut sc.obj, win);
        }
        let gx = sc.x64.as_mut().unwrap();
        if ipra_ptr != null {
            let ow = ast::pick(p.ipra_owner.len() != 0, p.ipra_owner.as_ptr(), null);
            let sc_p = ast::pick(p.ipra_scc.len() != 0, p.ipra_scc.as_ptr(), null);
            gx.set_ipra(ipra_ptr, ipra_len, ow, sc_p, p.ipra_scc.len(), piece, my_scc);
        }
        let mut g = Backend::X64(gx.deref_mut());
        let ok = emit_items(p, op, &mut g, funcs, datas, isa, fmt, &mut all, err, ipra_ptr, ipra_len, piece);
        gx.unbind();
        if !ok {
            return false;
        }
    } else {
        let op: *const ob::Obj = &sc.obj;
        if sc.a64.is_none() {
            sc.a64 = Some(Box::new(gen::Gen::new(p, &mut sc.obj, apple, !apple)));
        } else {
            sc.a64.as_mut().unwrap().rebind(p, &mut sc.obj, apple, !apple);
        }
        let ga = sc.a64.as_mut().unwrap();
        if ipra_ptr != null {
            let ow = ast::pick(p.ipra_owner.len() != 0, p.ipra_owner.as_ptr(), null);
            let sc_p = ast::pick(p.ipra_scc.len() != 0, p.ipra_scc.as_ptr(), null);
            ga.set_ipra(ipra_ptr, ipra_len, ow, sc_p, p.ipra_scc.len(), piece, my_scc);
        }
        let mut g = Backend::A64(ga.deref_mut());
        let ok = emit_items(p, op, &mut g, funcs, datas, isa, fmt, &mut all, err, ipra_ptr, ipra_len, piece);
        ga.unbind();
        if !ok {
            return false;
        }
    }
    if all.len() != 0 {
        let mut asr = asmr::Asm::new(ast::pick(x64, asmr::ISA_X64, asmr::ISA_A64), fmt);
        if !asr.module(&mut sc.obj, &all) {
            err.format_into("module-level assembly: {}", asr.err.as_str());
            return false;
        }
    }
    if p.debug && sc.obj.funcs.len() != 0 {
        let d = dw::Dwarf::of_obj(&sc.obj, p, &p.comp_dir, p.ptr_bytes);
        let fmt = if apple {
            dw::F_MACHO
        } else if win {
            dw::F_COFF
        } else {
            dw::F_ELF
        };
        dw::attach(&mut sc.obj, &d, fmt, ast::pick(x64, x::R_ABS64, a::R_ABS64));
    }
    if win {
        coff::write_with(&sc.obj, p.split, out, &mut sc.coff);
        return true;
    }
    if !apple {
        elf::write_with(&sc.obj, !x64, p.split, out, &mut sc.elf);
        return true;
    }
    for k in ob::S_COUNT as usize..sc.obj.secs.len() {
        let mut sect: str = "";
        let mut seg: str = "";
        if mo::named_flags(&sc.obj.secs[k].name, sc.obj.secs[k].code, &mut sect, &mut seg) == mo::NONE32 {
            err.format_into(
                "the section '{}' is not a Mach-O section this backend writes",
                sc.obj.secs[k].name.as_str(),
            );
            return false;
        }
    }
    if p.no_unwind {
        sc.obj.frames.truncate(0);
        sc.obj.calls.truncate(0);
    }
    mo::write_with(&mut sc.obj, out, &mut sc.macho);
    return true;
}

/// Compile SysV x86-64 `funcs` and `datas` into a Mach-O x86-64 object in `out` for local Rosetta 2 verification on macOS arm64.
pub(package) fn object_x64_macho(
    p: &Package,
    funcs: []u32,
    datas: []u32,
    text: str,
    out: &mut Vector<u8>,
    err: &mut String,
) bool {
    let mut sc = ObjScratch::new();
    sc.obj.code_fill = 0xCC;
    let op: *const ob::Obj = &sc.obj;
    sc.x64 = Some(Box::new(xgen::Gen::new(p, &mut sc.obj, false)));
    let gx = sc.x64.as_mut().unwrap();
    let mut all = String::from_str(text);
    let isa = tgt::axis_index("x86_64", true);
    let mut g = Backend::X64(gx.deref_mut());
    let ok = emit_items(p, op, &mut g, funcs, datas, isa, asmr::FMT_MACHO, &mut all, err, null, 0, NONE);
    gx.unbind();
    if !ok {
        return false;
    }
    if all.len() != 0 {
        let mut asr = asmr::Asm::new(asmr::ISA_X64, asmr::FMT_MACHO);
        if !asr.module(&mut sc.obj, &all) {
            err.format_into("module-level assembly: {}", asr.err.as_str());
            return false;
        }
    }
    for r in 0..sc.obj.rels.len() {
        let rk = sc.obj.rels[r].kind;
        if rk == x::R_TLSGD || rk == x::R_TPOFF32 || rk == x::R_SECREL {
            err.push_str("macho x86-64 object does not support ELF/COFF TLS relocations");
            return false;
        }
    }
    mo::write_x64_with(&mut sc.obj, out, &mut sc.macho);
    return true;
}

fn ipra_order(p: &Package, funcs: []u32) Vector<u32> {
    let nf = funcs.len();
    let mut order = Vector::<u32>::with_capacity(nf);
    if nf <= 1 {
        for i in 0..nf {
            order.push(i as u32);
        }
        return order;
    }
    let mut at = Map::<u32, u32>::new();
    for i in 0..nf {
        at.insert(funcs[i], i as u32);
    }
    let mut adj_at = Vector::<u32>::with_capacity(nf + 1);
    let mut adj = Vector::<u32>::new();
    for i in 0..nf {
        adj_at.push(adj.len() as u32);
        let d = p.syms[funcs[i] as usize].def;
        if d == NONE {
            continue;
        }
        let b = &p.bodies[d as usize];
        for k in 0..b.insts.len() {
            let t = b.insts[k];
            if t.op != O_CALL {
                continue;
            }
            let cs = b.syms[t.a as usize];
            if let Some(j) = at.get(&cs) {
                if *j != i as u32 {
                    adj.push(*j);
                }
            }
        }
    }
    adj_at.push(adj.len() as u32);
    let mut st = Vector::<u8>::with_capacity(nf);
    st.resize_default(nf);
    let mut stk_n = Vector::<u32>::new();
    let mut stk_e = Vector::<u32>::new();
    for root in 0..nf {
        if st[root] != 0 {
            continue;
        }
        st.set(root, 1);
        stk_n.push(root as u32);
        stk_e.push(adj_at[root]);
        for _ in 0..nf + adj.len() + 1 {
            let sl = stk_n.len();
            if sl == 0 {
                break;
            }
            let u = stk_n[sl - 1] as usize;
            let ei = stk_e[sl - 1];
            if ei < adj_at[u + 1] {
                stk_e.set(sl - 1, ei + 1);
                let v = adj[ei as usize] as usize;
                if st[v] == 0 {
                    st.set(v, 1);
                    stk_n.push(v as u32);
                    stk_e.push(adj_at[v]);
                }
            } else {
                let _ = stk_n.pop();
                let _ = stk_e.pop();
                st.set(u, 2);
                order.push(u as u32);
            }
        }
    }
    return order;
}

fn emit_items(
    p: &Package,
    o: *const ob::Obj,
    g: &mut Backend,
    funcs: []u32,
    datas: []u32,
    isa: i32,
    fmt: u8,
    all: &mut String,
    err: &mut String,
    ipra_ptr: *mut u64,
    ipra_len: usize,
    piece: u32,
) bool {
    let (pre, _) = pl::tick_syms(p);
    let mut ticks = false;
    let use_ord = ipra_ptr != null && funcs.len() > 1;
    let ord = if use_ord {
        ipra_order(p, funcs)
    } else {
        Vector::<u32>::new()
    };
    for ii in 0..funcs.len() {
        let idx = if use_ord {
            ord[ii] as usize
        } else {
            ii
        };
        let fs = funcs[idx];
        ticks = ticks || fs == pre;
        let op = ctx_op(p, fs);
        if op != NONE16 {
            if all.len() != 0 && !all.as_str().ends_with("\n") {
                all.push_byte(b'\n');
            }
            ctxs::text(op, isa, fmt, p.spell(p.syms[fs as usize].name), all);
            continue;
        }
        if !g.func(fs, false) {
            err.format_into("{}: {}", p.spell(p.syms[fs as usize].name), g.why());
            return false;
        }
        if ipra_ptr != null && fs as usize < ipra_len && (piece == NONE || p.syms[fs as usize].pkg_internal) {
            // Safety: caller guarantees `ipra_ptr` backs `ipra_len` u64 entries with no concurrent writer to `fs`.
            unsafe ipra_ptr[fs as usize] = g.last_clob();
        }
    }
    if ticks {
        g.tick_thunks();
    }
    for i in 0..datas.len() {
        if !g.data(datas[i], false) {
            err.format_into("{}: {}", p.spell(p.syms[datas[i] as usize].name), g.why());
            return false;
        }
    }
    // Emit local copies of unowned package symbols referenced by this object; `on` must not outlive `g.func`/`g.data` mutations to `o`.
    let mut k: usize = 0;
    // Safety: `o` points to `sc.obj` owned by the caller of `emit_items`, read only between `g` mutations.
    while k < unsafe (*o).syms.len() {
        let y = unsafe (*o).syms[k];
        k += 1;
        if y.sec != ob::NOSEC {
            continue;
        }
        let on = unsafe (*o).name_of(k as u32 - 1);
        let s = p.find_symbol(on);
        if s == NONE || on.starts_with("__sc_zst_") {
            continue;
        }
        let ps = p.syms[s as usize];
        if ps.def == NONE || ps.unit != NONE {
            continue;
        }
        let nm = p.spell(ps.name);
        if ps.kind == SK_FUNC {
            if !g.func(s, true) {
                err.format_into("{}: {}", nm, g.why());
                return false;
            }
        } else if !g.data(s, true) {
            err.format_into("{}: {}", nm, g.why());
            return false;
        }
    }
    return true;
}

// Dispatched native codegen backend handle shared across per-symbol emission and tick-thunk lowering.
enum Backend<'a> {
    X64(&'a mut xgen::Gen),
    A64(&'a mut gen::Gen),
}

extend Backend {
    fn func(self: &mut Self, s: u32, local: bool) bool {
        return switch self {
            Backend::X64(x) => x.func(s, local),
            Backend::A64(a) => a.func(s, local),
        };
    }

    fn data(self: &mut Self, s: u32, local: bool) bool {
        return switch self {
            Backend::X64(x) => x.data(s, local),
            Backend::A64(a) => a.data(s, local),
        };
    }

    fn tick_thunks(self: &mut Self) {
        switch self {
            Backend::X64(x) => {
                x.tick_thunks();
            },
            Backend::A64(a) => {
                a.tick_thunks();
            },
        }
    }

    const fn why(self: &Self) str {
        return switch self {
            Backend::X64(x) => x.cr.err.as_str(),
            Backend::A64(a) => a.cr.err.as_str(),
        };
    }

    const fn last_clob(self: &Self) u64 {
        return switch self {
            Backend::X64(x) => x.last_clob(),
            Backend::A64(a) => a.last_clob(),
        };
    }
}

fn wasm_object(
    p: &Package,
    funcs: []u32,
    datas: []u32,
    text: str,
    out: &mut Vector<u8>,
    err: &mut String,
    sc: &mut ObjScratch,
) bool {
    let mut o = wobj::WObj::new();
    if p.debug {
        o.debug = true;
        o.comp_dir = p.comp_dir.clone();
        for k in 0..p.files.len() {
            o.files.push(String::from_str(p.spell(p.files[k])));
        }
    }
    if sc.wasm.is_none() {
        sc.wasm = Some(Box::new(wgen::Gen::new(p, &mut o)));
    } else {
        sc.wasm.as_mut().unwrap().rebind(p, &mut o);
    }
    let g = sc.wasm.as_mut().unwrap();
    for i in 0..funcs.len() {
        if !g.func(funcs[i], false) {
            err.format_into("{}: {}", p.spell(p.syms[funcs[i] as usize].name), g.err.as_str());
            return false;
        }
    }
    for i in 0..datas.len() {
        if !g.data(datas[i], false) {
            err.format_into("{}: {}", p.spell(p.syms[datas[i] as usize].name), g.err.as_str());
            return false;
        }
    }
    let mut k: usize = 0;
    while k < o.syms.len() {
        let y = o.syms[k];
        k += 1;
        if y.def != wobj::NONE || y.kind == wobj::K_GLOBAL || y.kind == wobj::K_TABLE {
            continue;
        }
        let on = o.name_of(k as u32 - 1);
        let s = p.find_symbol(on);
        if s == NONE || on.starts_with("__sc_zst_") {
            continue;
        }
        let ps = p.syms[s as usize];
        if ps.def == NONE || ps.unit != NONE {
            continue;
        }
        let nm = p.spell(ps.name);
        let ok = if ps.kind == SK_FUNC {
            g.func(s, true)
        } else {
            g.data(s, true)
        };
        if !ok {
            err.format_into("{}: {}", nm, g.err.as_str());
            return false;
        }
    }
    if text.len() != 0 {
        let mut e = String::new();
        if !asmr::wasm_module(&mut o, text, &mut e) {
            err.format_into("module-level assembly: {}", e.as_str());
            return false;
        }
    }
    wobj::write(&o, out);
    return true;
}

/// Compile `funcs` and `datas` into an in-memory native `Obj` without serializing Mach-O/ELF/COFF bytes.
pub(package) fn build_native_obj(
    p: &Package,
    os: i32,
    isa: i32,
    funcs: []u32,
    datas: []u32,
    out: &mut ob::Obj,
    err: &mut String,
) bool {
    let win = windows_x64(os, isa);
    let mac_x64 = tgt::os(os).name == "macos" && tgt::isa(isa).name == "x86_64";
    let x64 = win || linux_x64(os, isa) || mac_x64;
    let apple = apple_arm64(os, isa);
    if !x64 && !apple && !linux_arm64(os, isa) {
        err.push_str("no native backend for this target");
        return false;
    }
    out.clear();
    if x64 {
        out.code_fill = 0xCC;
    }
    let fmt = if apple || mac_x64 {
        asmr::FMT_MACHO
    } else if win {
        asmr::FMT_COFF
    } else {
        asmr::FMT_ELF
    };
    let mut all = String::new();
    let op: *const ob::Obj = out;
    if x64 {
        let mut gx = Box::new(xgen::Gen::new(p, out, win));
        let mut g = Backend::X64(gx.deref_mut());
        let ok = emit_items(p, op, &mut g, funcs, datas, isa, fmt, &mut all, err, null, 0, NONE);
        gx.unbind();
        if !ok {
            return false;
        }
    } else {
        let mut ga = Box::new(gen::Gen::new(p, out, apple, !apple));
        let mut g = Backend::A64(ga.deref_mut());
        let ok = emit_items(p, op, &mut g, funcs, datas, isa, fmt, &mut all, err, null, 0, NONE);
        ga.unbind();
        if !ok {
            return false;
        }
    }
    if all.len() != 0 {
        let mut asr = asmr::Asm::new(ast::pick(x64, asmr::ISA_X64, asmr::ISA_A64), fmt);
        if !asr.module(out, &all) {
            err.format_into("module-level assembly: {}", asr.err.as_str());
            return false;
        }
    }
    return true;
}

/// Compile `funcs` and `datas` into an in-memory relocatable `WObj` without serializing Wasm object bytes.
pub(package) fn build_wasm_obj(p: &Package, funcs: []u32, datas: []u32, out: &mut wobj::WObj, err: &mut String) bool {
    *out = wobj::WObj::new();
    if p.debug {
        out.debug = true;
        out.comp_dir = p.comp_dir.clone();
        for k in 0..p.files.len() {
            out.files.push(String::from_str(p.spell(p.files[k])));
        }
    }
    let mut g = Box::new(wgen::Gen::new(p, out));
    for i in 0..funcs.len() {
        if !g.func(funcs[i], false) {
            err.format_into("{}: {}", p.spell(p.syms[funcs[i] as usize].name), g.err.as_str());
            return false;
        }
    }
    for i in 0..datas.len() {
        if !g.data(datas[i], false) {
            err.format_into("{}: {}", p.spell(p.syms[datas[i] as usize].name), g.err.as_str());
            return false;
        }
    }
    let mut k: usize = 0;
    while k < out.syms.len() {
        let y = out.syms[k];
        k += 1;
        if y.def != wobj::NONE || y.kind == wobj::K_GLOBAL || y.kind == wobj::K_TABLE {
            continue;
        }
        let on = out.name_of(k as u32 - 1);
        let s = p.find_symbol(on);
        if s == NONE || on.starts_with("__sc_zst_") {
            continue;
        }
        let ps = p.syms[s as usize];
        if ps.def == NONE || ps.unit != NONE {
            continue;
        }
        let nm = p.spell(ps.name);
        let ok = if ps.kind == SK_FUNC {
            g.func(s, true)
        } else {
            g.data(s, true)
        };
        if !ok {
            err.format_into("{}: {}", nm, g.err.as_str());
            return false;
        }
    }
    return true;
}
