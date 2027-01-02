// COFF relocatable object writer for Windows x86-64. Serializes `codegen::obj::Obj` sections,
// `.xdata`/`.pdata` unwind tables, implicit-addend relocations, symbols, and strings into `out`.
// Splitting (`ob::SPLIT_*`) emits COMDAT sections with associative `.xdata`/`.pdata`; TLS data
// lands in `.tls$` and call-graph metadata in `ob::CALLS_COFF`.
import codegen::obj as ob;
import target::x64 as x;
import ast::ast as ast;

pub(package) const SCN_CODE: u32 = 0x20;
const SCN_DATA: u32 = 0x40;
const SCN_BSS: u32 = 0x80;
pub(package) const SCN_LNK_INFO: u32 = 0x200;
pub(package) const SCN_LNK_REMOVE: u32 = 0x800;
pub(package) const SCN_LNK_COMDAT: u32 = 0x1000;
const SCN_ALIGN_4: u32 = 0x00300000;
pub(package) const SCN_NRELOC_OVFL: u32 = 0x01000000;
pub(package) const SCN_DISCARDABLE: u32 = 0x02000000;
pub(package) const SCN_EXEC: u32 = 0x20000000;
pub(package) const SCN_READ: u32 = 0x40000000;
pub(package) const SCN_WRITE: u32 = 0x80000000;

pub(package) const REL_ADDR64: u32 = 1;
pub(package) const REL_ADDR32NB: u32 = 3;
pub(package) const REL_REL32: u32 = 4;
pub(package) const REL_SECREL: u32 = 11;

const CLASS_EXTERNAL: u32 = 2;
const CLASS_STATIC: u32 = 3;

const SEL_NODUPLICATES: u32 = 1;
const SEL_ANY: u32 = 2;
const SEL_ASSOCIATIVE: u32 = 5;

const CS_PART: u8 = 0;
const CS_XDATA: u8 = 1;
const CS_PDATA: u8 = 2;
const CS_CALLS: u8 = 3;

// Planned COFF section header entry covering a split `ob::Part`, `.xdata`/`.pdata` unwind table, or call-graph blob.
struct CSec {
    pub(package) kind: u8, // `CS_PART`, `CS_XDATA`, `CS_PDATA`, or `CS_CALLS`
    pub(package) q: u32, // part or frame index, or `ob::NONE32` for unsplit tables
    pub(package) flags: u32, // COFF `IMAGE_SCN_*` characteristics including encoded log2+1 alignment
    pub(package) size: u64,
    pub(package) nrel: u32,
    pub(package) sel: u32, // COMDAT selection rule (`SEL_*`, 0 if non-COMDAT)
    pub(package) assoc: u32, // 1-based associated leader section index for `SEL_ASSOCIATIVE`
    pub(package) raw: u32, // file offset of raw section bytes (0 for `.bss`)
    pub(package) rat: u32, // file offset of COFF relocation array (0 if `nrel == 0`)
}

extend CSec as Copy {}

fn csec_name<'a>(o: &'a ob::Obj, parts: &Vector<ob::Part>, has_tls: &Vector<bool>, s: CSec) str<'a> {
    if s.kind == CS_XDATA {
        return ".xdata";
    }
    if s.kind == CS_PDATA {
        return ".pdata";
    }
    if s.kind == CS_CALLS {
        return ob::CALLS_COFF;
    }
    let k = parts[s.q as usize].k;
    if k >= ob::S_COUNT {
        let name = o.secs[k as usize].name.as_str();
        if has_tls[s.q as usize] && !name.starts_with(".tls$") {
            return ".tls$";
        }
        return name;
    }
    if k == ob::S_TEXT {
        return ".text";
    }
    if k == ob::S_CSTR || k == ob::S_RODATA || k == ob::S_RELRO {
        return ".rdata";
    }
    if k == ob::S_DATA {
        return ".data";
    }
    if k == ob::S_TDATA {
        return ".tls$";
    }
    assert(k == ob::S_BSS, "coff: a thread-local section without bytes");
    return ".bss";
}

fn sec_flags(o: &ob::Obj, k: u8) u32 {
    let al = o.secs[k as usize].align_log2 as u32 + 1 << 20;
    if k >= ob::S_COUNT {
        if o.secs[k as usize].code {
            return SCN_CODE | SCN_EXEC | SCN_READ | al;
        }
        if o.secs[k as usize].name.as_str().starts_with(".debug_") {
            return SCN_DATA | SCN_DISCARDABLE | SCN_READ | al;
        }
        return SCN_DATA | SCN_READ | SCN_WRITE | al;
    }
    if k == ob::S_TEXT {
        return SCN_CODE | SCN_EXEC | SCN_READ | al;
    }
    if k == ob::S_CSTR || k == ob::S_RODATA || k == ob::S_RELRO {
        return SCN_DATA | SCN_READ | al;
    }
    if k == ob::S_DATA || k == ob::S_TDATA {
        return SCN_DATA | SCN_READ | SCN_WRITE | al;
    }
    assert(k == ob::S_BSS, "coff: a thread-local section without bytes");
    return SCN_BSS | SCN_READ | SCN_WRITE | al;
}

fn unwind_pair(secs: &mut Vector<CSec>, q: u32, size: u64, n: u32, assoc: u32) {
    let (fl, sel) = if assoc != 0 {
        (SCN_LNK_COMDAT, SEL_ASSOCIATIVE)
    } else {
        (0u32, 0u32)
    };
    let flags = SCN_DATA | SCN_READ | 3 << 20 | fl;
    secs.push(CSec { kind: CS_XDATA, q: q, flags: flags, size: size, nrel: 0, sel: sel, assoc: assoc, raw: 0, rat: 0 });
    secs.push(
        CSec {
            kind: CS_PDATA,
            q: q,
            flags: flags,
            size: 12 * n as u64,
            nrel: 3 * n,
            sel: sel,
            assoc: assoc,
            raw: 0,
            rat: 0,
        },
    );
}

fn put_rel(out: &mut Vector<u8>, at: u32, sym: u32, ty: u32) {
    ob::w32(out, at);
    ob::w32(out, sym);
    ob::w16(out, ty);
}

const fn add_field(b: &mut Vector<u8>, at: u32, n: u32, v: u64) {
    let mut cur: u64 = 0;
    for q in 0..n {
        cur |= b[(at + q) as usize] as u64 << (8 * q) as u64;
    }
    cur = cur.wrapping_add(v);
    for q in 0..n {
        b[(at + q) as usize] = (cur >> (8 * q) as u64 & 0xFF) as u8;
    }
}

const fn str_len(name: str) u32 {
    return if name.len() <= 8 {
        0u32
    } else {
        name.len() as u32 + 1
    };
}

fn put_name(out: &mut Vector<u8>, soff: &mut u32, name: str, slash: bool) {
    if name.len() <= 8 {
        for i in 0..8usize {
            out.push(
                if i < name.len() {
                    name.byte_at(i)
                } else {
                    0
                },
            );
        }
        return;
    }
    if slash {
        let mut d: [u8; 10] = [0; 10];
        let mut n: usize = 0;
        let mut v = *soff;
        for _ in 0..10 {
            d[n] = b'0' + (v % 10) as u8;
            n += 1;
            v /= 10;
            if v == 0 {
                break;
            }
        }
        let w = n.min(7);
        out.push(b'/');
        for i in 0..w {
            out.push(d[n - 1 - i]);
        }
        for _ in w + 1..8 {
            out.push(0);
        }
    } else {
        ob::w32(out, 0);
        ob::w32(out, *soff);
    }
    *soff += name.len() as u32 + 1;
}

fn put_sym(out: &mut Vector<u8>, soff: &mut u32, name: str, value: u32, sec: u32, ty: u32, class: u32, aux: u32) {
    put_name(out, soff, name, false);
    ob::w32(out, value);
    ob::w16(out, sec);
    ob::w16(out, ty);
    out.push(class as u8);
    out.push(aux as u8);
}

fn put_str(out: &mut Vector<u8>, name: str) {
    if name.len() > 8 {
        for i in 0..name.len() {
            out.push(name.byte_at(i));
        }
        out.push(0);
    }
}

/// Reusable scratch buffers for `write_with`, avoiding per-object vector allocations.
pub(package) struct CoffScratch {
    parts: Vector<ob::Part>,
    first: Vector<u32>,
    sp: Vector<u32>,
    kept: Vector<bool>,
    has_tls: Vector<bool>,
    secs: Vector<CSec>,
    fxs: Vector<u32>,
    fps: Vector<u32>,
    order: Vector<u64>,
    symix: Vector<u32>,
    rsec: Vector<u32>,
    rfrom: Vector<u32>,
    rord: Vector<u32>,
    rat_fill: Vector<u32>,
}

extend CoffScratch {
    pub(package) const fn new() CoffScratch {
        return CoffScratch {};
    }

    pub(package) const fn shrink_if_large(self: &mut Self) {
        if self.rord.capacity() > 16384 || self.symix.capacity() > 16384 || self.secs.capacity() > 4096 {
            *self = CoffScratch::new();
        }
    }
}

/// Serialize `o` as a Windows x86-64 COFF object into `out`, splitting sections per `split` (`ob::SPLIT_*`).
pub(package) fn write(o: &ob::Obj, split: u8, out: &mut Vector<u8>) {
    let mut sc = CoffScratch::new();
    write_with(o, split, out, &mut sc);
}

/// Serialize `o` as a Windows x86-64 COFF object into `out`, reusing `sc`'s buffers across objects.
/// Splits sections into COMDATs per `split`, pairs `.xdata`/`.pdata` unwind records, falls back to
/// unsplit emission if section count exceeds the 65279 COFF limit without weak COMDATs, and verifies
/// exact byte counts against the precomputed layout.
pub(package) fn write_with(o: &ob::Obj, split: u8, out: &mut Vector<u8>, sc: &mut CoffScratch) {
    // Partition sections per `split` and mark parts containing `SF_USED` or `SF_TLS` symbols.
    let parts = &mut sc.parts;
    let first = &mut sc.first;
    parts.clear_copy();
    first.clear_copy();
    ob::parts_of(o, split, parts, first);
    let sp = &mut sc.sp;
    sp.clear_copy();
    sp.reserve(o.syms.len());
    for k in 0..o.syms.len() {
        let y = o.syms[k];
        sp.push(
            if y.sec == ob::NOSEC {
                ob::NONE32
            } else {
                ob::part_at(parts, first, y.sec, y.off)
            },
        );
    }
    let kept = &mut sc.kept;
    kept.assign_fill(parts.len(), false);
    let has_tls = &mut sc.has_tls;
    has_tls.assign_fill(parts.len(), false);
    for y in 0..o.syms.len() {
        let sy = o.syms[y];
        let q = sp[y];
        if q != ob::NONE32 {
            if (sy.flags & ob::SF_USED) != 0 {
                kept[q as usize] = true;
            }
            if (sy.flags & ob::SF_TLS) != 0 {
                has_tls[q as usize] = true;
            }
        }
    }
    let per_fn = (split & ob::SPLIT_FUNCS) != 0;
    let secs = &mut sc.secs;
    secs.clear_copy();
    secs.reserve(
        parts.len() + 2 * if per_fn {
            o.frames.len()
        } else {
            1
        },
    );
    for q in 0..parts.len() {
        let pt = parts[q];
        let mut fl = sec_flags(o, pt.k) & ~0x00F00000u32 | pt.al as u32 + 1 << 20;
        let comdat = pt.sym != ob::NONE32 && !kept[q];
        if comdat {
            fl |= SCN_LNK_COMDAT;
        }
        secs.push(
            CSec {
                kind: CS_PART,
                q: q as u32,
                flags: fl,
                size: pt.hi - pt.lo,
                nrel: 0,
                sel: if !comdat {
                    0u32
                } else if (o.syms[pt.sym as usize].flags & ob::SF_WEAK) != 0 {
                    SEL_ANY
                } else {
                    SEL_NODUPLICATES
                },
                assoc: 0,
                raw: 0,
                rat: 0,
            },
        );
        parts.index_mut(q).hdr = secs.len() as u32;
    }
    let fxs = &mut sc.fxs;
    let fps = &mut sc.fps;
    fxs.clear_copy();
    fps.clear_copy();
    fxs.reserve(o.frames.len());
    fps.reserve(o.frames.len());
    if o.frames.len() != 0 && !per_fn {
        let mut size: u64 = 0;
        for f in 0..o.frames.len() {
            size += o.frames[f].cfi_len;
        }
        unwind_pair(secs, ob::NONE32, size, o.frames.len() as u32, 0);
    }
    for f in 0..o.frames.len() {
        if per_fn {
            let fr = o.frames[f];
            let q = sp[fr.sym as usize] as usize;
            let assoc = if secs[parts[q].hdr as usize - 1].sel != 0 {
                parts[q].hdr
            } else {
                0u32
            };
            unwind_pair(secs, f as u32, fr.cfi_len, 1, assoc);
        }
        fxs.push(secs.len() as u32 - 1);
        fps.push(secs.len() as u32);
    }
    if o.calls.len() != 0 {
        secs.push(
            CSec {
                kind: CS_CALLS,
                q: ob::NONE32,
                flags: SCN_LNK_INFO | SCN_LNK_REMOVE | SCN_ALIGN_4,
                size: 12 * o.calls.len() as u64,
                nrel: 0,
                sel: 0,
                assoc: 0,
                raw: 0,
                rat: 0,
            },
        );
    }
    if secs.len() > 0xFEFF && split != 0 {
        // Standard COFF caps NumberOfSections at 65279 (0xFEFF); retry unsplit unless weak COMDATs require splitting.
        let mut has_weak = false;
        for y in 0..o.syms.len() {
            if (o.syms[y].flags & ob::SF_WEAK) != 0 && o.syms[y].sec != ob::NOSEC {
                has_weak = true;
                break;
            }
        }
        if !has_weak {
            write_with(o, 0, out, sc);
            return;
        }
    }
    assert(secs.len() <= 0xFEFF, "coff: object exceeds 65279 COFF sections");
    // Order symbols so COMDAT leaders come first, bucket relocations per section, and compute file offsets.
    let nsec = secs.len() as u32;
    let order = &mut sc.order;
    order.clear_copy();
    order.reserve(o.syms.len());
    for k in 0..o.syms.len() {
        // Under COMDAT splitting, each section's defining symbol must precede other symbols in that section.
        let mut key: u64 = 0;
        if split != 0 {
            let q = sp[k];
            let lead = q != ob::NONE32 && parts[q as usize].sym == k as u32;
            key = q as u64 << 1 | (!lead) as u64;
        }
        order.push(key << 32 | k as u64);
    }
    if split != 0 {
        order.sort();
    }
    let symix = &mut sc.symix;
    symix.assign_fill(o.syms.len(), 0);
    for i in 0..order.len() {
        symix[(order[i] & 0xFFFFFFFF) as usize] = 2 * nsec + i as u32;
    }
    let rsec = &mut sc.rsec;
    rsec.clear_copy();
    rsec.reserve(o.rels.len());
    for r in 0..o.rels.len() {
        let rl = o.rels[r];
        let s = parts[ob::part_at(parts, first, rl.sec, rl.off) as usize].hdr - 1;
        rsec.push(s);
        secs.index_mut(s as usize).nrel += 1;
    }
    let rfrom = &mut sc.rfrom;
    rfrom.assign_fill(nsec as usize + 1, 0);
    for s in 0..nsec as usize {
        rfrom[s + 1] = rfrom[s] + if secs[s].kind == CS_PART {
            secs[s].nrel
        } else {
            0
        };
    }
    let rord = &mut sc.rord;
    rord.assign_fill(o.rels.len(), 0);
    {
        let at = &mut sc.rat_fill;
        at.clear_copy();
        at.reserve(nsec as usize);
        for s in 0..nsec as usize {
            at.push(rfrom[s]);
        }
        for r in 0..o.rels.len() {
            let s = rsec[r] as usize;
            rord[at[s] as usize] = r as u32;
            at[s] += 1;
        }
    }
    let mut at = 20 + 40 * nsec;
    let mut nstr: u32 = 4;
    for k in 0..nsec as usize {
        nstr += 2 * str_len(csec_name(o, parts, has_tls, secs[k]));
        let s = secs.index_mut(k);
        let n = if (s.flags & SCN_BSS) != 0 {
            0u32
        } else {
            s.size as u32
        };
        if n != 0 {
            at = at + 3 & ~3u32;
            s.raw = at;
        }
        at += n;
        if s.nrel != 0 {
            s.rat = at;
        }
        at += 10 * (s.nrel + (s.nrel > 0xFFFF) as u32);
    }
    let symtab = at;
    let nsyms = 2 * nsec + o.syms.len() as u32;
    for k in 0..o.syms.len() {
        nstr += str_len(o.name_of(k as u32));
    }
    let size = symtab as usize + 18 * nsyms as usize + nstr as usize;
    // Emit COFF file header, section headers, raw payloads with inline addends, and 10-byte relocations.
    out.truncate(0);
    out.reserve_exact(size);
    ob::w16(out, 0x8664);
    ob::w16(out, nsec);
    ob::w32(out, 0);
    ob::w32(out, symtab);
    ob::w32(out, nsyms);
    ob::w16(out, 0);
    ob::w16(out, 0);
    let mut soff: u32 = 4;
    for k in 0..nsec as usize {
        let s = secs[k];
        put_name(out, &mut soff, csec_name(o, parts, has_tls, s), true);
        let ovf = s.nrel > 0xFFFF;
        ob::w32(out, 0);
        ob::w32(out, 0);
        ob::w32(out, s.size as u32);
        ob::w32(out, s.raw);
        ob::w32(out, s.rat);
        ob::w32(out, 0);
        ob::w16(out, ast::pick(ovf, 0xFFFF, s.nrel));
        ob::w16(out, 0);
        ob::w32(out, s.flags | ast::pick(ovf, SCN_NRELOC_OVFL, 0));
    }
    let mut xat: u32 = 0;
    for k in 0..nsec as usize {
        let s = secs[k];
        if s.raw != 0 {
            ob::pad(out, s.raw);
        }
        if s.kind == CS_PART {
            let pt = parts[s.q as usize];
            if s.raw != 0 {
                out.extend_from_slice(o.secs[pt.k as usize].bytes[pt.lo as usize..pt.hi as usize]);
            }
            for i in rfrom[k]..rfrom[k + 1] {
                let rl = o.rels[rord[i as usize] as usize];
                let f = s.raw + (rl.off as u64 - pt.lo) as u32;
                if rl.kind == x::R_ABS64 {
                    add_field(out, f, 8, rl.addend as u64);
                } else if rl.kind == x::R_SECREL || rl.kind == ob::R_SECOFF32 {
                    add_field(out, f, 4, rl.addend as u64);
                } else {
                    assert(rl.kind == x::R_PC32 || rl.kind == x::R_PLT32, "coff: a relocation kind ELF alone takes");
                    add_field(out, f, 4, (rl.addend + 4) as u64);
                }
            }
            if s.nrel > 0xFFFF {
                put_rel(out, s.nrel + 1, 0, 0);
            }
            for i in rfrom[k]..rfrom[k + 1] {
                let rl = o.rels[rord[i as usize] as usize];
                let ty = if rl.kind == x::R_ABS64 {
                    REL_ADDR64
                } else if rl.kind == x::R_SECREL || rl.kind == ob::R_SECOFF32 {
                    REL_SECREL
                } else {
                    REL_REL32
                };
                put_rel(out, (rl.off as u64 - pt.lo) as u32, symix[rl.sym as usize], ty);
            }
        } else if s.kind == CS_CALLS {
            ob::put_calls(out, &o.calls, symix);
        } else if s.kind == CS_XDATA {
            let (f0, f1) = if s.q == ob::NONE32 {
                (0usize, o.frames.len())
            } else {
                (s.q as usize, s.q as usize + 1)
            };
            for f in f0..f1 {
                let fr = o.frames[f];
                out.extend_from_slice(o.cfi[fr.cfi_at as usize..(fr.cfi_at + fr.cfi_len) as usize]);
            }
        } else {
            let (f0, f1) = if s.q == ob::NONE32 {
                (0usize, o.frames.len())
            } else {
                (s.q as usize, s.q as usize + 1)
            };
            for f in f0..f1 {
                let fr = o.frames[f];
                ob::w32(out, fr.off);
                ob::w32(out, fr.off + fr.size);
                ob::w32(out, ast::pick(per_fn, 0u32, xat));
                xat += fr.cfi_len;
            }
            if s.nrel > 0xFFFF {
                put_rel(out, s.nrel + 1, 0, 0);
            }
            for f in f0..f1 {
                let fr = o.frames[f];
                let at = 12 * (f - f0) as u32;
                put_rel(out, at, symix[fr.sym as usize], REL_ADDR32NB);
                put_rel(out, at + 4, symix[fr.sym as usize], REL_ADDR32NB);
                put_rel(out, at + 8, 2 * (fxs[f] - 1), REL_ADDR32NB);
            }
        }
    }
    assert(out.len() as u32 == symtab, "coff: the laid out size differs from the written one");
    // Emit section+aux symbol pairs, user symbols in COMDAT-valid order, and the 4-byte-prefixed string table.
    for k in 0..nsec as usize {
        let s = secs[k];
        put_sym(out, &mut soff, csec_name(o, parts, has_tls, s), 0, k as u32 + 1, 0, CLASS_STATIC, 1);
        ob::w32(out, s.size as u32);
        ob::w16(out, ast::pick(s.nrel > 0xFFFF, 0xFFFF, s.nrel));
        ob::w16(out, 0);
        ob::w32(out, 0);
        ob::w16(out, s.assoc);
        out.push(s.sel as u8);
        out.resize_default(out.len() + 3);
    }
    for i in 0..order.len() {
        let k = (order[i] & 0xFFFFFFFF) as usize;
        let y = o.syms[k];
        let q = sp[k];
        let global = y.sec == ob::NOSEC || (y.flags & ob::SF_GLOBAL) != 0;
        put_sym(
            out,
            &mut soff,
            o.name_of(k as u32),
            if q == ob::NONE32 {
                y.off as u32
            } else {
                (y.off - parts[q as usize].lo) as u32
            },
            if q == ob::NONE32 {
                0
            } else {
                parts[q as usize].hdr
            },
            ast::pick((y.flags & ob::SF_FUNC) != 0, 0x20u32, 0),
            ast::pick(global, CLASS_EXTERNAL, CLASS_STATIC),
            0,
        );
    }
    assert(soff == nstr, "coff: the string table counted differs from the one named");
    ob::w32(out, nstr);
    for k in 0..nsec as usize {
        put_str(out, csec_name(o, parts, has_tls, secs[k]));
    }
    for k in 0..nsec as usize {
        put_str(out, csec_name(o, parts, has_tls, secs[k]));
    }
    for i in 0..order.len() {
        put_str(out, o.name_of((order[i] & 0xFFFFFFFF) as u32));
    }
    assert(out.len() == size, "coff: the file's size differs from its layout");
}
