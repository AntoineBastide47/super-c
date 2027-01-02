// Mach-O 64-bit relocatable object writer (`MH_OBJECT`) for macOS arm64 and x86-64. Emits one
// unnamed `LC_SEGMENT_64`, compact unwind (`__LD,__compact_unwind`) or DWARF `__TEXT,__eh_frame`,
// TLV descriptors in `__DATA,__thread_vars` with `<name>$tlv$init` initializers, relocations, and
// `_`-prefixed symbol tables (locals, defined globals, undefined).
import codegen::obj as ob;
import target::a64 as a;
import target::x64 as x64;
import ast::ast as ast;

pub(package) const MH_MAGIC_64: u32 = 0xFEEDFACF;
const CPU_TYPE_X86_64: u32 = 0x01000007;
const CPU_SUBTYPE_X86_64_ALL: u32 = 3;
const CPU_TYPE_ARM64: u32 = 0x0100000C;
pub(package) const MH_OBJECT: u32 = 1;
pub(package) const MH_SUBSECTIONS_VIA_SYMBOLS: u32 = 0x2000;
pub(package) const LC_SEGMENT_64: u32 = 0x19;
pub(package) const LC_SYMTAB: u32 = 0x2;
pub(package) const LC_DYSYMTAB: u32 = 0xB;
pub(package) const LC_BUILD_VERSION: u32 = 0x32;
const PLATFORM_MACOS: u32 = 1;
const MACOS_MIN: u32 = 0x000B0000; // macOS 11.0 minimum deployment target

pub(package) const S_REGULAR: u32 = 0;
pub(package) const S_ZEROFILL: u32 = 1;
const S_CSTRING_LITERALS: u32 = 2;
pub(package) const S_THREAD_LOCAL_REGULAR: u32 = 0x11;
pub(package) const S_THREAD_LOCAL_ZEROFILL: u32 = 0x12;
pub(package) const S_THREAD_LOCAL_VARIABLES: u32 = 0x13;
const S_ATTR_CODE: u32 = 0x80000400;
pub(package) const S_ATTR_SOME_INSTRUCTIONS: u32 = 0x400;
pub(package) const S_ATTR_PURE_INSTRUCTIONS: u32 = 0x80000000;

pub(package) const NONE32: u32 = 0xFFFFFFFF;
const N_EXT: u8 = 1;
const N_SECT: u8 = 0xE;
pub(package) const N_PEXT: u8 = 0x10;
const N_NO_DEAD_STRIP: u32 = 0x20;
const N_WEAK_DEF: u32 = 0x80;
const N_ALT_ENTRY: u32 = 0x200;

const TYPES: [str; 12] = [
    "regular",
    "zerofill",
    "cstring_literals",
    "4byte_literals",
    "8byte_literals",
    "literal_pointers",
    "non_lazy_symbol_pointers",
    "lazy_symbol_pointers",
    "symbol_stubs",
    "mod_init_funcs",
    "mod_term_funcs",
    "coalesced",
];
const ATTRS: [str; 7] = [
    "pure_instructions",
    "no_toc",
    "strip_static_syms",
    "no_dead_strip",
    "live_support",
    "self_modifying_code",
    "debug",
];

const RT_UNSIGNED: u32 = 0;
const RT_SUBTRACTOR: u32 = 1;
const RT_BRANCH26: u32 = 2;
const RT_PAGE21: u32 = 3;
const RT_PAGEOFF12: u32 = 4;
const RT_GOT_PAGE21: u32 = 5;
const RT_GOT_PAGEOFF12: u32 = 6;
const RT_TLVP_PAGE21: u32 = 8;
const RT_TLVP_PAGEOFF12: u32 = 9;
const RT_ADDEND: u32 = 10;

const X64_RT_UNSIGNED: u32 = 0;
const X64_RT_SIGNED: u32 = 1;
const X64_RT_BRANCH: u32 = 2;
const X64_RT_GOT_LOAD: u32 = 3;
const X64_RT_SUBTRACTOR: u32 = 5;
const X64_RT_SIGNED_1: u32 = 6;
const X64_RT_SIGNED_2: u32 = 7;
const X64_RT_SIGNED_4: u32 = 8;

// Private relocation kind emitted internally for `__TEXT,__eh_frame` 64-bit subtractor pairs.
const R_MACHO_SUB64: u8 = 250;
const UNWIND_ARM64_MODE_DWARF: u32 = 0x03000000;

// Mach-O `.eh_frame` CIEs: version 1, "zR" augmentation, 8-byte PC-relative FDE pointers (0x10).
const CIE_A64: [u8; 24] = [20, 0, 0, 0, 0, 0, 0, 0, 1, 0x7A, 0x52, 0, 4, 0x78, 30, 1, 0x10, 0x0C, 31, 0, 0, 0, 0, 0];
const CIE_X64: [u8; 24] = [20, 0, 0, 0, 0, 0, 0, 0, 1, 0x7A, 0x52, 0, 1, 0x78, 16, 1, 0x10, 0x0C, 7, 8, 0x90, 1, 0, 0];

const TV: u8 = 254;

/// Parse a `segment,section[,type[,attr+...]]` Mach-O section spec into `seg`, `sect`, and section flags, or return `NONE32` on an unknown type or attribute.
pub(package) fn named_flags<'a>(spec: str<'a>, code: bool, sect: &mut str<'a>, seg: &mut str<'a>) u32 {
    let mut parts = Vector::<str<'a>>::new();
    let mut at: usize = 0;
    for i in 0..spec.len() + 1 {
        if i == spec.len() || spec.byte_at(i) == b',' {
            parts.push(spec.slice(at, i));
            at = i + 1;
        }
    }
    let np = parts.len();
    if np < 2 || np > 4 {
        return NONE32;
    }
    *seg = parts[0];
    *sect = parts[1];
    let mut fl: u32 = S_REGULAR;
    if np > 2 {
        fl = NONE32;
        let ts: []str = TYPES;
        for t in 0..ts.len() {
            if parts[2] == ts[t] {
                fl = t as u32;
            }
        }
        if fl == NONE32 {
            return NONE32;
        }
    }
    if np > 3 {
        let al = parts[3];
        let mut a0: usize = 0;
        for i in 0..al.len() + 1 {
            if i == al.len() || al.byte_at(i) == b'+' {
                let w = al.slice(a0, i);
                a0 = i + 1;
                let mut bitv: u32 = 0;
                let as_: []str = ATTRS;
                for t in 0..as_.len() {
                    if w == as_[t] {
                        bitv = 0x80000000u32 >> t as u32;
                    }
                }
                if bitv == 0 {
                    return NONE32;
                }
                fl |= bitv;
            }
        }
    } else if code {
        fl |= S_ATTR_PURE_INSTRUCTIONS;
    }
    if code {
        fl |= S_ATTR_SOME_INSTRUCTIONS;
    }
    return fl;
}

fn sec_names<'a>(o: &'a ob::Obj, k: u8, sect: &mut str<'a>, seg: &mut str<'a>) u32 {
    if k >= ob::S_COUNT && k != TV {
        let s = &o.secs[k as usize];
        let fl = named_flags(&s.name, s.code, sect, seg);
        if fl != NONE32 {
            return fl;
        }
        if s.name.as_str() == ".text.unlikely" {
            *seg = "__TEXT";
            *sect = "__text_cold";
            return S_ATTR_CODE;
        }
        if s.name.as_str() == ".text.hot" {
            *seg = "__TEXT";
            *sect = "__text_hot";
            return S_ATTR_CODE;
        }
        return NONE32;
    }
    *seg = "__DATA";
    if k == ob::S_TEXT {
        *sect = "__text";
        *seg = "__TEXT";
        return S_ATTR_CODE;
    }
    if k == ob::S_CSTR {
        *sect = "__cstring";
        *seg = "__TEXT";
        return S_CSTRING_LITERALS;
    }
    if k == ob::S_RODATA {
        *sect = "__const";
        *seg = "__TEXT";
        return S_REGULAR;
    }
    if k == ob::S_RELRO {
        *sect = "__const";
        return S_REGULAR;
    }
    if k == ob::S_DATA {
        *sect = "__data";
        return S_REGULAR;
    }
    if k == ob::S_TDATA {
        *sect = "__thread_data";
        return S_THREAD_LOCAL_REGULAR;
    }
    if k == ob::S_BSS {
        *sect = "__bss";
        return S_ZEROFILL;
    }
    if k == ob::S_TBSS {
        *sect = "__thread_bss";
        return S_THREAD_LOCAL_ZEROFILL;
    }
    *sect = "__thread_vars";
    return S_THREAD_LOCAL_VARIABLES;
}

/// Reusable scratch buffers for `write_with` and `write_x64_with`.
pub(package) struct MachoScratch {
    e: Vector<u8>,
    z: Vector<u8>,
    tv: Vector<u8>,
    tv_rel: Vector<ob::ORel>,
    zf: Vector<bool>,
    kinds: Vector<u8>,
    secno: Vector<u8>,
    addr: Vector<u64>,
    foff: Vector<u32>,
    dbg: Vector<bool>,
    rat: Vector<u32>,
    rix: Vector<u32>,
    rfill: Vector<u32>,
    rel_off: Vector<u32>,
    rel_n: Vector<u32>,
    relbytes: Vector<u8>,
    order: Vector<u32>,
    symix: Vector<u32>,
    strs: Vector<u8>,
    nl: Vector<u8>,
}

extend MachoScratch {
    pub(package) const fn new() MachoScratch {
        return MachoScratch {};
    }

    pub(package) const fn shrink_if_large(self: &mut Self) {
        if self.e.capacity() > 524288 || self.relbytes.capacity() > 524288 || self.strs.capacity() > 262144 || self.order.capacity() > 16384 {
            *self = MachoScratch::new();
        }
    }
}

/// Serialize `o` as a Mach-O arm64 object into `out` (appends unwind/debug sections onto `o`), reusing `sc`.
pub(package) fn write_with(o: &mut ob::Obj, out: &mut Vector<u8>, sc: &mut MachoScratch) {
    write_arch(o, out, sc, false);
}

/// Serialize non-TLS SysV x86-64 object `o` as a Mach-O x86-64 object into `out`, reusing `sc`.
pub(package) fn write_x64_with(o: &mut ob::Obj, out: &mut Vector<u8>, sc: &mut MachoScratch) {
    write_arch(o, out, sc, true);
}

// Emit a 64-bit Mach-O relocatable object for arm64 (`!is_x64`) or x86-64 (`is_x64`) into `out`.
// Synthesizes `__LD,__compact_unwind` and DWARF `__TEXT,__eh_frame` fallback records, lowers TLS
// symbols into Darwin 24-byte `__thread_vars` descriptors, pre-patches in-place addends, partitions
// symbols into local/ext/undef ranges, and writes load commands, payloads, relocations, and `nlist_64`.
fn write_arch(o: &mut ob::Obj, out: &mut Vector<u8>, sc: &mut MachoScratch, is_x64: bool) {
    // Emit `__LD,__compact_unwind` (arm64) and `__TEXT,__eh_frame` FDEs for frames needing DWARF unwind.
    let mut need_eh = false;
    for f in 0..o.frames.len() {
        if is_x64 || o.frames[f].compact == 0 {
            need_eh = true;
            break;
        }
    }
    if !is_x64 && o.frames.len() != 0 {
        let cu = o.own_section("__LD,__compact_unwind,regular,debug");
        let _ = o.align(cu, 3);
        let e = &mut sc.e;
        e.reserve(32);
        for f in 0..o.frames.len() {
            let fr = o.frames[f];
            let at = o.secs[cu as usize].bytes.len() as u32;
            e.truncate(0);
            ob::w64(e, 0);
            ob::w32(e, fr.size);
            ob::w32(e, ast::pick(fr.compact != 0, fr.compact, UNWIND_ARM64_MODE_DWARF));
            ob::w64(e, 0);
            ob::w64(e, 0);
            o.put(cu, e.as_slice());
            o.reloc(cu, a::R_ABS64, at, fr.sym, fr.off);
        }
    }
    if need_eh {
        let eh = o.own_section("__TEXT,__eh_frame,coalesced,no_toc+strip_static_syms+live_support");
        let _ = o.align(eh, 3);
        let eh_base = o.sym(".Lsc_eh_frame_base");
        let eby = o.syms.index_mut(eh_base as usize);
        eby.sec = eh;
        eby.off = 0;
        eby.size = 0;
        eby.flags = ob::SF_TEMP;
        let cie: []u8 = ast::pick(is_x64, CIE_X64, CIE_A64);
        o.put(eh, cie);
        let abs64 = ast::pick(is_x64, x64::R_ABS64, a::R_ABS64);
        let e = &mut sc.e;
        for f in 0..o.frames.len() {
            let fr = o.frames[f];
            if !is_x64 && fr.compact != 0 {
                continue;
            }
            let fde_at = o.secs[eh as usize].bytes.len() as u32;
            let flen = fde_len64(fr.cfi_len);
            e.truncate(0);
            ob::w32(e, flen);
            ob::w32(e, fde_at + 4);
            ob::w64(e, 0);
            ob::w64(e, fr.size);
            e.push(0);
            e.extend_from_slice(o.cfi[fr.cfi_at as usize..(fr.cfi_at + fr.cfi_len) as usize]);
            for _ in 4 + 8 + 8 + 1 + fr.cfi_len..flen {
                e.push(0);
            }
            o.put(eh, e.as_slice());
            let pc_off = fde_at + 8;
            o.reloc(eh, R_MACHO_SUB64, pc_off, eh_base, 0);
            o.reloc(eh, abs64, pc_off, fr.sym, fr.off as i64 - pc_off as i64);
        }
    }
    let mut cg = ob::NOSEC;
    if o.calls.len() != 0 {
        cg = o.own_section(format("__DWARF,{},regular,debug", ob::CALLS_MACHO).as_str());
        let _ = o.align(cg, 2);
        sc.z.assign_fill(12 * o.calls.len(), 0);
        o.put(cg, &sc.z);
    }
    // Lower `SF_TLS` symbols into 24-byte `__DATA,__thread_vars` descriptors pointing to `_tlv_bootstrap` and `$tlv$init`.
    let tv = &mut sc.tv;
    tv.clear_copy();
    let tv_rel = &mut sc.tv_rel;
    tv_rel.clear_copy();
    let ns0 = o.syms.len();
    let mut boot = NONE32;
    for k in 0..ns0 {
        let y = o.syms[k];
        if (y.flags & ob::SF_TLS) == 0 || y.sec == ob::NOSEC {
            continue;
        }
        if boot == NONE32 {
            boot = o.sym("_tlv_bootstrap");
        }
        let mut init = String::from_str(o.name_of(k as u32));
        init.push_str("$tlv$init");
        let ik = o.sym(&init);
        let iy = o.syms.index_mut(ik as usize);
        iy.sec = y.sec;
        iy.off = y.off;
        iy.size = y.size;
        iy.flags = 0;
        let at = tv.len() as u32;
        tv_rel.push(ob::ORel { sec: TV, kind: a::R_ABS64, part: false, off: at, sym: boot, addend: 0 });
        tv_rel.push(ob::ORel { sec: TV, kind: a::R_ABS64, part: false, off: at + 16, sym: ik, addend: 0 });
        tv.resize_default(tv.len() + 24);
        let vy = o.syms.index_mut(k);
        vy.sec = TV;
        vy.off = at;
        vy.size = 24;
    }
    // Order file-backed sections before zerofill sections, lay out section VAs, and pre-patch inline addends.
    let ns = o.secs.len();
    let zf = &mut sc.zf;
    zf.clear_copy();
    zf.reserve(ns);
    for k in 0..ns {
        zf.push(zerofill(o, k as u8));
    }
    let kinds = &mut sc.kinds;
    kinds.clear_copy();
    for k in 0..ns {
        if o.secs[k].size != 0 && !zf[k] {
            kinds.push(k as u8);
        }
    }
    if tv.len() != 0 {
        kinds.push(TV);
    }
    let nfile = kinds.len();
    for k in 0..ns {
        if o.secs[k].size != 0 && zf[k] {
            kinds.push(k as u8);
        }
    }
    let nsect = kinds.len() as u32;
    let secno = &mut sc.secno;
    secno.assign_fill(256, 0);
    for i in 0..kinds.len() {
        secno[kinds[i] as usize] = (i + 1) as u8;
    }
    let hdr: u32 = 32;
    let seg_sz: u32 = 72 + 80 * nsect;
    let cmds: u32 = seg_sz + 24 + 24 + 80;
    let addr = &mut sc.addr;
    addr.clear_copy();
    let foff = &mut sc.foff;
    foff.clear_copy();
    let mut va: u64 = 0;
    let mut fal: u64 = 1;
    for i in 0..kinds.len() {
        let k = kinds[i];
        let (size, al) = sec_size(o, tv, k);
        let a = 1u64 << al as u64;
        va = va + a - 1 & ~(a - 1);
        addr.push(va);
        va += size;
        if i < nfile && a > fal {
            fal = a;
        }
    }
    let data_start = (hdr + cmds) as u64 + fal - 1 & ~(fal - 1);
    let dbg = &mut sc.dbg;
    dbg.assign_fill(ns, false);
    for k in ob::S_COUNT as usize..ns {
        dbg[k] = o.secs[k].name.as_str().starts_with("__DWARF,");
    }
    let rat = &mut sc.rat;
    rat.assign_fill(ns + 1, 0);
    for r in 0..o.rels.len() {
        let x = o.rels[r];
        rat[x.sec as usize + 1] += 1;
        if is_x64 {
            let b = o.secs.index_mut(x.sec as usize);
            if x.kind == x64::R_ABS64 {
                let v = x.addend as u64;
                for j in 0..8u32 {
                    b.bytes[(x.off + j) as usize] = (v >> (8 * j) as u64 & 0xFF) as u8;
                }
            } else if x.kind == x64::R_PC32 || x.kind == x64::R_PLT32 || x.kind == x64::R_GOTPCRELX || x.kind == x64::R_REX_GOTPCRELX {
                let v = (x.addend + 4) as u32;
                for j in 0..4u32 {
                    b.bytes[(x.off + j) as usize] = (v >> 8 * j & 0xFF) as u8;
                }
            }
            continue;
        }
        let v = if dbg[x.sec as usize] {
            let y = o.syms[x.sym as usize];
            assert(x.kind == a::R_ABS64 && y.sec != ob::NOSEC, "macho: a debug address of a function of the object");
            addr[(secno[y.sec as usize] - 1) as usize] + y.off + x.addend as u64
        } else if x.kind == a::R_ABS64 {
            x.addend as u64
        } else {
            continue;
        };
        let b = o.secs.index_mut(x.sec as usize);
        for j in 0..8u32 {
            b.bytes[(x.off + j) as usize] = (v >> (8 * j) as u64 & 0xFF) as u8;
        }
    }
    for k in 0..ns {
        rat[k + 1] += rat[k];
    }
    let rix = &mut sc.rix;
    rix.clear_copy();
    rix.resize_default(o.rels.len());
    let rfill = &mut sc.rfill;
    rfill.clear_copy();
    rfill.extend_copy(rat);
    for r in 0..o.rels.len() {
        let s = o.rels[r].sec as usize;
        rix[rfill[s] as usize] = r as u32;
        rfill[s] += 1;
    }
    let mut filesz: u64 = 0;
    for i in 0..kinds.len() {
        let k = kinds[i];
        if i >= nfile {
            foff.push(0);
        } else {
            let (size, _al) = sec_size(o, tv, k);
            foff.push((data_start + addr[i]) as u32);
            filesz = addr[i] + size;
        }
    }
    let rel_off = &mut sc.rel_off;
    rel_off.clear_copy();
    let rel_n = &mut sc.rel_n;
    rel_n.clear_copy();
    let relbytes = &mut sc.relbytes;
    relbytes.clear_copy();
    // Partition symbols into local/defined-external/undefined groups for `LC_DYSYMTAB` and encode 8-byte relocations.
    let order = &mut sc.order;
    order.clear_copy();
    order.reserve(o.syms.len());
    let mut nloc: u32 = 0;
    let mut next: u32 = 0;
    for pass in 0..3 {
        for k in 0..o.syms.len() {
            let y = o.syms[k];
            let grp = if y.sec == ob::NOSEC {
                2
            } else if (y.flags & ob::SF_GLOBAL) != 0 {
                1
            } else {
                0
            };
            if grp == pass {
                order.push(k as u32);
                if pass == 0 {
                    nloc += 1;
                } else if pass == 1 {
                    next += 1;
                }
            }
        }
    }
    let symix = &mut sc.symix;
    symix.clear_copy();
    symix.resize_default(o.syms.len());
    for i in 0..order.len() {
        symix[order[i] as usize] = i as u32;
    }
    if cg != ob::NOSEC {
        let cb = o.secs.index_mut(cg as usize);
        cb.bytes.truncate(0);
        ob::put_calls(&mut cb.bytes, &o.calls, symix);
    }
    let reloc_start = data_start + filesz + 7 & ~7u64;
    let need_rel = 8 * (o.rels.len() + tv_rel.len());
    if relbytes.capacity() < need_rel {
        relbytes.reserve_exact(need_rel - relbytes.len());
    }
    for i in 0..kinds.len() {
        let k = kinds[i];
        rel_off.push((reloc_start + relbytes.len() as u64) as u32);
        let n0 = relbytes.len();
        if k == TV {
            for r in 0..tv_rel.len() {
                put_rel(relbytes, tv_rel[r], symix);
            }
        } else {
            for q in rat[k as usize]..rat[k as usize + 1] {
                let x = o.rels[rix[q as usize] as usize];
                if dbg[k as usize] {
                    ob::w32(relbytes, x.off);
                    ob::w32(
                        relbytes,
                        secno[o.syms[x.sym as usize].sec as usize] as u32 | 3u32 << 25 | RT_UNSIGNED << 28,
                    );
                } else if is_x64 {
                    put_rel_x64(relbytes, x, symix);
                } else {
                    put_rel(relbytes, x, symix);
                }
            }
        }
        rel_n.push(((relbytes.len() - n0) / 8) as u32);
    }
    let symoff = reloc_start + relbytes.len() as u64;
    let mut nstr: usize = 2 + 7;
    for i in 0..order.len() {
        nstr += o.name_of(order[i]).len() + 2;
    }
    let strs = &mut sc.strs;
    strs.clear_copy();
    strs.reserve(nstr);
    strs.push(b' ');
    strs.push(0);
    let nl = &mut sc.nl;
    nl.clear_copy();
    nl.reserve(16 * order.len());
    for i in 0..order.len() {
        let k = order[i];
        let y = o.syms[k as usize];
        ob::w32(nl, strs.len() as u32);
        let s = o.name_of(k);
        if y.sec != ob::NOSEC && (y.flags & ob::SF_GLOBAL) == 0 && (y.flags & ob::SF_TEMP) != 0 {
            strs.push(b'l');
        } else {
            strs.push(b'_');
        }
        for j in 0..s.len() {
            strs.push(s.byte_at(j));
        }
        strs.push(0);
        if y.sec == ob::NOSEC {
            nl.push(N_EXT);
            nl.push(0);
            ob::w16(nl, 0);
            ob::w64(nl, 0);
        } else {
            let si = secno[y.sec as usize];
            nl.push(
                N_SECT | ast::pick((y.flags & ob::SF_GLOBAL) != 0, N_EXT, 0) | ast::pick(
                    (y.flags & ob::SF_HIDDEN) != 0,
                    N_PEXT,
                    0,
                ),
            );
            nl.push(si);
            ob::w16(
                nl,
                ast::pick((y.flags & ob::SF_USED) != 0, N_NO_DEAD_STRIP, 0) | ast::pick(
                    (y.flags & ob::SF_WEAK) != 0,
                    N_WEAK_DEF,
                    0,
                ) | ast::pick((y.flags & ob::SF_ALT) != 0, N_ALT_ENTRY, 0),
            );
            ob::w64(nl, addr[(si - 1) as usize] + y.off);
        }
    }
    while strs.len() % 8 != 0 {
        strs.push(0);
    }
    let stroff = symoff + nl.len() as u64;
    // Write `mach_header_64`, `LC_SEGMENT_64`, `LC_BUILD_VERSION`, `LC_SYMTAB`/`LC_DYSYMTAB`, payloads, relocs, and symtab.
    out.truncate(0);
    out.reserve_exact((stroff + strs.len() as u64) as usize);
    ob::w32(out, MH_MAGIC_64);
    ob::w32(out, ast::pick(is_x64, CPU_TYPE_X86_64, CPU_TYPE_ARM64));
    ob::w32(out, ast::pick(is_x64, CPU_SUBTYPE_X86_64_ALL, 0u32));
    ob::w32(out, MH_OBJECT);
    ob::w32(out, 4);
    ob::w32(out, cmds);
    ob::w32(out, ast::pick(is_x64, 0u32, MH_SUBSECTIONS_VIA_SYMBOLS));
    ob::w32(out, 0);
    ob::w32(out, LC_SEGMENT_64);
    ob::w32(out, seg_sz);
    ob::put_padded(out, "", 16);
    ob::w64(out, 0);
    ob::w64(out, va);
    ob::w64(out, data_start);
    ob::w64(out, filesz);
    ob::w32(out, 7);
    ob::w32(out, 7);
    ob::w32(out, nsect);
    ob::w32(out, 0);
    for i in 0..kinds.len() {
        let k = kinds[i];
        let mut sect: str = "";
        let mut seg: str = "";
        let fl = sec_names(o, k, &mut sect, &mut seg);
        let (size, al) = sec_size(o, tv, k);
        ob::put_padded(out, sect, 16);
        ob::put_padded(out, seg, 16);
        ob::w64(out, addr[i]);
        ob::w64(out, size);
        ob::w32(out, foff[i]);
        ob::w32(out, al);
        ob::w32(
            out,
            if rel_n[i] != 0 {
                rel_off[i]
            } else {
                0
            },
        );
        ob::w32(out, rel_n[i]);
        ob::w32(out, fl);
        ob::w32(out, 0);
        ob::w32(out, 0);
        ob::w32(out, 0);
    }
    ob::w32(out, LC_BUILD_VERSION);
    ob::w32(out, 24);
    ob::w32(out, PLATFORM_MACOS);
    ob::w32(out, MACOS_MIN);
    ob::w32(out, 0);
    ob::w32(out, 0);
    ob::w32(out, LC_SYMTAB);
    ob::w32(out, 24);
    ob::w32(out, symoff as u32);
    ob::w32(out, order.len() as u32);
    ob::w32(out, stroff as u32);
    ob::w32(out, strs.len() as u32);
    ob::w32(out, LC_DYSYMTAB);
    ob::w32(out, 80);
    ob::w32(out, 0);
    ob::w32(out, nloc);
    ob::w32(out, nloc);
    ob::w32(out, next);
    ob::w32(out, nloc + next);
    ob::w32(out, order.len() as u32 - nloc - next);
    for _ in 0..12 {
        ob::w32(out, 0);
    }
    for i in 0..kinds.len() {
        let k = kinds[i];
        if i >= nfile {
            continue;
        }
        ob::pad(out, foff[i]);
        if k == TV {
            out.extend_from_slice(tv.as_slice());
        } else {
            let b = &o.secs[k as usize].bytes;
            out.extend_from_slice(b.as_slice());
        }
    }
    ob::pad(out, reloc_start);
    out.extend_from_slice(relbytes.as_slice());
    out.extend_from_slice(nl.as_slice());
    out.extend_from_slice(strs.as_slice());
}

fn zerofill(o: &ob::Obj, k: u8) bool {
    if k >= ob::S_COUNT && k != TV {
        let mut sect: str = "";
        let mut seg: str = "";
        let fl = named_flags(&o.secs[k as usize].name, false, &mut sect, &mut seg);
        return fl != NONE32 && (fl & 0xFF) == S_ZEROFILL;
    }
    return k == ob::S_BSS || k == ob::S_TBSS;
}

const fn sec_size(o: &ob::Obj, tv: &Vector<u8>, k: u8) (u64, u8) {
    if k == TV {
        return (tv.len() as u64, 3);
    }
    let s = &o.secs[k as usize];
    return (s.size, s.align_log2);
}

fn put_rel(out: &mut Vector<u8>, r: ob::ORel, symix: &Vector<u32>) {
    let mut ty = RT_UNSIGNED;
    let mut pcrel: u32 = 0;
    let mut len: u32 = 2;
    if r.kind == a::R_BRANCH26 {
        ty = RT_BRANCH26;
        pcrel = 1;
    } else if r.kind == a::R_PAGE21 {
        ty = RT_PAGE21;
        pcrel = 1;
    } else if r.kind == a::R_PAGEOFF12 {
        ty = RT_PAGEOFF12;
    } else if r.kind == a::R_GOT_PAGE21 {
        ty = RT_GOT_PAGE21;
        pcrel = 1;
    } else if r.kind == a::R_GOT_PAGEOFF12 {
        ty = RT_GOT_PAGEOFF12;
    } else if r.kind == a::R_TLV_PAGE21 {
        ty = RT_TLVP_PAGE21;
        pcrel = 1;
    } else if r.kind == a::R_TLV_PAGEOFF12 {
        ty = RT_TLVP_PAGEOFF12;
    } else if r.kind == R_MACHO_SUB64 {
        ty = RT_SUBTRACTOR;
        len = 3;
    } else {
        len = 3;
    }
    if r.addend != 0 && ty != RT_UNSIGNED {
        assert(r.addend >= -0x800000 && r.addend <= 0x7FFFFF, "macho: ARM64_RELOC_ADDEND out of 24-bit signed range");
        ob::w32(out, r.off);
        ob::w32(out, r.addend as u32 & 0xFFFFFF | 2u32 << 25 | RT_ADDEND << 28);
    }
    ob::w32(out, r.off);
    ob::w32(out, symix[r.sym as usize] | pcrel << 24 | len << 25 | 1u32 << 27 | ty << 28);
}

fn put_rel_x64(out: &mut Vector<u8>, r: ob::ORel, symix: &Vector<u32>) {
    let mut ty = X64_RT_UNSIGNED;
    let mut pcrel: u32 = 0;
    let mut len: u32 = 2;
    if r.kind == x64::R_PLT32 {
        ty = X64_RT_BRANCH;
        pcrel = 1;
    } else if r.kind == x64::R_GOTPCRELX || r.kind == x64::R_REX_GOTPCRELX {
        ty = X64_RT_GOT_LOAD;
        pcrel = 1;
    } else if r.kind == x64::R_PC32 {
        ty = if r.addend == -5 {
            X64_RT_SIGNED_1
        } else if r.addend == -6 {
            X64_RT_SIGNED_2
        } else if r.addend == -8 {
            X64_RT_SIGNED_4
        } else {
            X64_RT_SIGNED
        };
        pcrel = 1;
    } else if r.kind == R_MACHO_SUB64 {
        ty = X64_RT_SUBTRACTOR;
        len = 3;
    } else {
        len = 3;
    }
    ob::w32(out, r.off);
    ob::w32(out, symix[r.sym as usize] | pcrel << 24 | len << 25 | 1u32 << 27 | ty << 28);
}

const fn fde_len64(cfi: u32) u32 {
    let n = 4 + 8 + 8 + 1 + cfi;
    return (n + 4 + 7 & ~7u32) - 4;
}
