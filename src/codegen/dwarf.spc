// Format-independent DWARF 4 debug info builder for native and Wasm objects: consumes `Obj`
// function/line tables and produces `.debug_abbrev`, `.debug_info`, `.debug_line`, and
// `.debug_ranges` payloads plus relocatable fixups. DWARF 4 matches clang's macOS 11+ deployment
// baseline and every target debugger. `attach` binds the sections into ELF, COFF, or Mach-O objects.

import codegen::obj as ob;
import lir::ir as ir;
import ast::ast as ast;

pub(package) const D_ABBREV: u8 = 0;
pub(package) const D_INFO: u8 = 1;
pub(package) const D_LINE: u8 = 2;
pub(package) const D_RANGES: u8 = 3;
pub(package) const D_COUNT: u8 = 4;

/// Fixup kinds: `FX_ADDR` relocates a pointer-sized symbol address plus addend; `FX_SECOFF`
/// relocates a 4-byte offset into debug section `sym` (resolved in place on Mach-O).
pub(package) const FX_ADDR: u8 = 0;
pub(package) const FX_SECOFF: u8 = 1;

/// Relocatable fixup into `Dwarf.secs[sec]` at byte offset `off`.
/// For `FX_ADDR`, `sym` is an `Obj` symbol index; for `FX_SECOFF`, `sym` is a `D_*` section index.
pub(package) struct DFix {
    pub(package) sec: u8, /// target debug section (`D_*`)
    pub(package) off: u32, /// byte offset inside `Dwarf.secs[sec]`
    pub(package) kind: u8, /// `FX_ADDR` or `FX_SECOFF`
    pub(package) sym: u32, /// `Obj` symbol id (`FX_ADDR`) or `D_*` section id (`FX_SECOFF`)
    pub(package) addend: i64,
}

extend DFix as Copy {}

/// Format-neutral debug payloads (`D_*` order) and fixups. Fixup slots in `secs` hold zero bytes;
/// the object format writer or `attach` installs the addend and relocation.
pub(package) struct Dwarf {
    pub(package) secs: Vector<Vector<u8>>,
    pub(package) fixes: Vector<DFix>,
}

pub(package) const NAMES: [str; 4] = [".debug_abbrev", ".debug_info", ".debug_line", ".debug_ranges"];

// Subprogram abbrev codes encode two independent offsets on top of `AB_SUB`/`AB_SUB_EXT`:
// +2 omits file/line attributes (functions with no line rows); +4 adds `DW_AT_calling_convention`
// (`DW_CC_nocall`) for non-C calling conventions.
const AB_CU: u8 = 1;
const AB_SUB: u8 = 2;
const AB_SUB_EXT: u8 = 3;
const AB_CU_EMPTY: u8 = 10;
const DW_CC_NOCALL: u8 = 0x03;
const ABBREVS: [u8; 159] = [
    AB_CU,
    0x11,
    1,
    0x25,
    0x08,
    0x13,
    0x05,
    0x03,
    0x08,
    0x10,
    0x17,
    0x1B,
    0x08,
    0x11,
    0x01,
    0x55,
    0x17,
    0,
    0,
    AB_SUB,
    0x2E,
    0,
    0x11,
    0x01,
    0x12,
    0x06,
    0x03,
    0x08,
    0x3A,
    0x0F,
    0x3B,
    0x0F,
    0,
    0,
    AB_SUB_EXT,
    0x2E,
    0,
    0x11,
    0x01,
    0x12,
    0x06,
    0x03,
    0x08,
    0x3A,
    0x0F,
    0x3B,
    0x0F,
    0x3F,
    0x19,
    0,
    0,
    AB_SUB + 2,
    0x2E,
    0,
    0x11,
    0x01,
    0x12,
    0x06,
    0x03,
    0x08,
    0,
    0,
    AB_SUB_EXT + 2,
    0x2E,
    0,
    0x11,
    0x01,
    0x12,
    0x06,
    0x03,
    0x08,
    0x3F,
    0x19,
    0,
    0,
    AB_SUB + 4,
    0x2E,
    0,
    0x11,
    0x01,
    0x12,
    0x06,
    0x03,
    0x08,
    0x3A,
    0x0F,
    0x3B,
    0x0F,
    0x36,
    0x0B,
    0,
    0,
    AB_SUB_EXT + 4,
    0x2E,
    0,
    0x11,
    0x01,
    0x12,
    0x06,
    0x03,
    0x08,
    0x3A,
    0x0F,
    0x3B,
    0x0F,
    0x3F,
    0x19,
    0x36,
    0x0B,
    0,
    0,
    AB_SUB + 6,
    0x2E,
    0,
    0x11,
    0x01,
    0x12,
    0x06,
    0x03,
    0x08,
    0x36,
    0x0B,
    0,
    0,
    AB_SUB_EXT + 6,
    0x2E,
    0,
    0x11,
    0x01,
    0x12,
    0x06,
    0x03,
    0x08,
    0x3F,
    0x19,
    0x36,
    0x0B,
    0,
    0,
    AB_CU_EMPTY,
    0x11,
    0,
    0x25,
    0x08,
    0x13,
    0x05,
    0x03,
    0x08,
    0x10,
    0x17,
    0x1B,
    0x08,
    0x11,
    0x01,
    0x55,
    0x17,
    0,
    0,
    0,
];

const DW_LANG_C11: u32 = 0x1D;
const LINE_BASE: i32 = -5;
const LINE_RANGE: u32 = 14;
const OPCODE_BASE: u32 = 13;
const STD_LENGTHS: [u8; 12] = [0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1];

fn cstr(o: &mut Vector<u8>, s: str) {
    for i in 0..s.len() {
        o.push(s.byte_at(i));
    }
    o.push(0);
}

const fn patch32(o: &mut Vector<u8>, at: usize, v: u32) {
    for j in 0..4usize {
        o[at + j] = (v >> (8 * j) as u32 & 0xFF) as u8;
    }
}

extend Dwarf {
    pub(package) fn of_obj(o: &ob::Obj, p: &ir::Package, comp_dir: str, ptr: u32) Dwarf {
        let mut names = Vector::<str>::with_capacity(o.funcs.len());
        let mut globals = Vector::<bool>::with_capacity(o.funcs.len());
        for k in 0..o.funcs.len() {
            let y = o.funcs[k].sym;
            names.push(o.name_of(y));
            globals.push((o.syms[y as usize].flags & ob::SF_GLOBAL) != 0);
        }
        let files = file_names(p);
        return Dwarf::build(&o.funcs, &o.lines, &names, &globals, &files, comp_dir, ptr);
    }

    pub(package) fn build(
        funcs: []ob::OFunc,
        lines: []ob::OLine,
        names: []str,
        globals: []bool,
        files: []str,
        comp_dir: str,
        ptr: u32,
    ) Dwarf {
        let mut fx = Vector::<DFix>::new();
        let mut abbrev = Vector::<u8>::new();
        let ab: []u8 = ABBREVS;
        abbrev.extend_from_slice(ab);
        let mut fidx = Vector::<u32>::new();
        let mut used = Vector::<u32>::new();
        for k in 0..lines.len() {
            let f = lines[k].file;
            while fidx.len() <= f as usize {
                fidx.push(0);
            }
            if fidx[f as usize] == 0 {
                used.push(f);
                fidx[f as usize] = used.len() as u32;
            }
        }
        let line = line_program(funcs, lines, files, &used, &fidx, ptr, &mut fx);
        let name = if used.len() != 0 {
            files[used[0] as usize]
        } else {
            ""
        };
        let mut needs_comp_dir = false;
        for k in 0..used.len() {
            let f = files[used[k] as usize];
            if f.len() != 0 && !is_abs_path(f) {
                needs_comp_dir = true;
                break;
            }
        }
        let eff_comp_dir = if needs_comp_dir {
            comp_dir
        } else {
            ""
        };
        let mut info = Vector::<u8>::new();
        let mut ranges = Vector::<u8>::new();
        ob::w32(&mut info, 0);
        ob::w16(&mut info, 4);
        fix(&mut info, &mut fx, D_INFO, FX_SECOFF, D_ABBREV, 4);
        info.push(ptr as u8);
        ob::uleb(&mut info, ast::pick(funcs.len() != 0, AB_CU, AB_CU_EMPTY));
        cstr(&mut info, "super-c");
        ob::w16(&mut info, DW_LANG_C11);
        cstr(&mut info, name);
        fix(&mut info, &mut fx, D_INFO, FX_SECOFF, D_LINE, 4);
        cstr(&mut info, eff_comp_dir);
        info.resize_default(info.len() + ptr as usize);
        fix(&mut info, &mut fx, D_INFO, FX_SECOFF, D_RANGES, 4);
        for k in 0..funcs.len() {
            let f = funcs[k];
            ob::uleb(
                &mut info,
                ast::pick(globals[k], AB_SUB_EXT, AB_SUB) + ast::pick(f.n == 0, 2u8, 0u8) + ast::pick(
                    f.nocall,
                    4u8,
                    0u8,
                ),
            );
            fix(&mut info, &mut fx, D_INFO, FX_ADDR, f.sym, ptr);
            ob::w32(&mut info, f.size);
            cstr(&mut info, names[k]);
            if f.n != 0 {
                ob::uleb(&mut info, fidx[lines[f.start as usize].file as usize]);
                ob::uleb(&mut info, lines[f.start as usize].line);
            }
            if f.nocall {
                info.push(DW_CC_NOCALL);
            }
            // Range end is one byte past the function.
            fix(&mut ranges, &mut fx, D_RANGES, FX_ADDR, f.sym, ptr);
            fix(&mut ranges, &mut fx, D_RANGES, FX_ADDR, f.sym, ptr);
            fx.index_mut(fx.len() - 1).addend = f.size;
        }
        if funcs.len() != 0 {
            info.push(0);
        }
        let n = info.len() as u32;
        patch32(&mut info, 0, n - 4);
        for _ in 0..2 * ptr {
            ranges.push(0);
        }
        let mut secs = Vector::<Vector<u8>>::with_capacity(D_COUNT as usize);
        secs.push(abbrev);
        secs.push(info);
        secs.push(line);
        secs.push(ranges);
        return Dwarf { secs: secs, fixes: fx };
    }
}

fn fix(b: &mut Vector<u8>, fx: &mut Vector<DFix>, sec: u8, kind: u8, sym: u32, size: u32) {
    fx.push(DFix { sec: sec, off: b.len() as u32, kind: kind, sym: sym, addend: 0 });
    b.resize_default(b.len() + size as usize);
}

fn line_program(
    funcs: []ob::OFunc,
    lines: []ob::OLine,
    files: []str,
    used: &Vector<u32>,
    fidx: &Vector<u32>,
    ptr: u32,
    fx: &mut Vector<DFix>,
) Vector<u8> {
    let mut l = Vector::<u8>::new();
    ob::w32(&mut l, 0);
    ob::w16(&mut l, 4);
    ob::w32(&mut l, 0);
    let hdr = l.len();
    l.push(1);
    l.push(1);
    l.push(1);
    l.push(LINE_BASE as u8);
    l.push(LINE_RANGE as u8);
    l.push(OPCODE_BASE as u8);
    let sl: []u8 = STD_LENGTHS;
    l.extend_from_slice(sl);
    l.push(0);
    for k in 0..used.len() {
        cstr(&mut l, files[used[k] as usize]);
        l.push(0);
        l.push(0);
        l.push(0);
    }
    l.push(0);
    let hl = (l.len() - hdr) as u32;
    patch32(&mut l, 6, hl);
    for k in 0..funcs.len() {
        let f = funcs[k];
        if f.n == 0 {
            continue;
        }
        // Emit `DW_LNE_set_address` (0, 1+ptr, 2) for each function sequence.
        l.push(0);
        ob::uleb(&mut l, 1 + ptr as u64);
        l.push(2);
        fix(&mut l, fx, D_LINE, FX_ADDR, f.sym, ptr);
        let mut at: u32 = 0;
        let mut file: u32 = 1;
        let mut line: u32 = 1;
        let mut col: u32 = 0;
        for r in 0..f.n {
            let row = lines[(f.start + r) as usize];
            row_op(&mut l, row, fidx[row.file as usize], &mut at, &mut file, &mut line, &mut col, false);
            let next = if r + 1 < f.n {
                lines[(f.start + r + 1) as usize].off
            } else {
                f.size
            };
            // Emit a prologue-end row (`DW_LNS_set_prologue_end`) at `f.body` before the next row.
            if r == 0 && f.body < next {
                let mut b = row;
                b.off = f.body;
                row_op(&mut l, b, fidx[row.file as usize], &mut at, &mut file, &mut line, &mut col, true);
            }
        }
        // Advance PC to function end (`DW_LNS_advance_pc`) and close sequence (`DW_LNE_end_sequence`).
        if f.size > at {
            l.push(2);
            ob::uleb(&mut l, f.size - at);
        }
        l.push(0);
        l.push(1);
        l.push(1);
    }
    let n = l.len() as u32;
    patch32(&mut l, 0, n - 4);
    return l;
}

fn row_op(
    l: &mut Vector<u8>,
    r: ob::OLine,
    fno: u32,
    at: &mut u32,
    file: &mut u32,
    line: &mut u32,
    col: &mut u32,
    pend: bool,
) {
    if fno != *file {
        l.push(4);
        ob::uleb(l, fno);
        *file = fno;
    }
    if r.col != *col {
        l.push(5);
        ob::uleb(l, r.col);
        *col = r.col;
    }
    if pend {
        l.push(10);
    }
    let ad = r.off - *at;
    let ld = r.line as i64 - (*line) as i64;
    *at = r.off;
    *line = r.line;
    if ld >= LINE_BASE as i64 && ld < LINE_BASE as i64 + LINE_RANGE as i64 {
        let op = (ld - LINE_BASE as i64) as u64 + LINE_RANGE as u64 * ad as u64 + OPCODE_BASE as u64;
        if op <= 255 {
            l.push(op as u8);
            return;
        }
    }
    if ld != 0 {
        l.push(3);
        ob::sleb(l, ld);
    }
    if ad != 0 {
        l.push(2);
        ob::uleb(l, ad);
    }
    l.push(1);
}

const NONE32: u32 = 0xFFFFFFFF;

pub(package) fn file_names(p: &ir::Package) Vector<str> {
    let mut v = Vector::<str>::with_capacity(p.files.len());
    for k in 0..p.files.len() {
        v.push(p.spell(p.files[k]));
    }
    return v;
}

/// Record packed `(body_unit << 32 | line_idx)` rows for function `sym` into `o.lines`/`o.funcs`.
/// Row 0 covers the prologue at offset 0; rows past `nbody` (branches rewritten to epilogue) clamp
/// to the epilogue start at `body + nbody * unit`.
pub(package) fn rows(
    o: &mut ob::Obj,
    b: &ir::Body,
    sym: u32,
    size: u32,
    body: u32,
    rows: &Vector<u64>,
    nbody: u32,
    unit: u32,
    nocall: bool,
) {
    let start = o.lines.len() as u32;
    for k in 0..rows.len() {
        let w = (rows[k] >> 32) as u32;
        let l = b.lines[(rows[k] & 0xFFFFFFFF) as usize];
        let off = if k == 0 {
            0
        } else if w < nbody {
            body + w * unit
        } else {
            body + nbody * unit
        };
        o.lines.push(ob::OLine { off: off, file: l.file, line: l.line, col: l.col });
    }
    o.funcs.push(
        ob::OFunc { sym: sym, size: size, start: start, n: o.lines.len() as u32 - start, body: body, nocall: nocall },
    );
}

pub(package) const F_MACHO: u8 = 0;
pub(package) const F_ELF: u8 = 1;
pub(package) const F_COFF: u8 = 2;

/// Attach DWARF sections and fixups to `o` for format `fmt`, using `abs` for `FX_ADDR` relocations.
/// Mach-O leaves debug sections in object files for `dsymutil` (section offsets patch in place);
/// ELF and COFF merge debug sections at link time and relocate `FX_SECOFF` via `ob::R_SECOFF32`.
pub(package) fn attach(o: &mut ob::Obj, d: &Dwarf, fmt: u8, abs: u8) {
    let names: []str = NAMES;
    let mut sec = Vector::<u8>::new();
    let mut start = Vector::<u32>::new();
    for k in 0..D_COUNT as usize {
        let spec = if fmt == F_MACHO {
            format("__DWARF,__{},regular,debug", names[k].slice(1, names[k].len()))
        } else {
            String::from_str(names[k])
        };
        let s = o.own_section(&spec);
        sec.push(s);
        let mut y = NONE32;
        if fmt != F_MACHO {
            y = o.sym(format("__sc_dw{}", names[k].slice(6, names[k].len())).as_str());
            let _ = o.define(y, s, 0, d.secs[k].len() as u64, 0);
        }
        start.push(y);
        o.put(s, &d.secs[k]);
    }
    for k in 0..d.fixes.len() {
        let x = d.fixes[k];
        let s = sec[x.sec as usize];
        if x.kind == FX_ADDR {
            o.reloc(s, abs, x.off, x.sym, x.addend);
        } else if fmt != F_MACHO {
            o.reloc(s, ob::R_SECOFF32, x.off, start[x.sym as usize], x.addend);
        } else {
            let b = &mut o.secs.index_mut(s as usize).bytes;
            for j in 0..4u32 {
                b[(x.off + j) as usize] = (x.addend as u64 >> (8 * j) as u64 & 0xFF) as u8;
            }
        }
    }
}

const fn is_abs_path(s: str) bool {
    if s.len() == 0 {
        return false;
    }
    let c0 = s[0];
    if c0 == b'/' || c0 == b'\\' {
        return true;
    }
    return s.len() >= 3 && (c0 >= b'A' && c0 <= b'Z' || c0 >= b'a' && c0 <= b'z') && s[1] == b':' && (s[2] == b'/' || s[2] == b'\\');
}
