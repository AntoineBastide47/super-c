// In-memory compiler inspection (`super-c inspect`): renders unoptimized LIR, optimized LIR,
// and disassembled machine code (`x86_64`, `aarch64`, `wasm32`) with per-line source mapping
// for CLI inspection and Compiler Explorer-style playground views.
import ast::ast as ast;
import codegen::obj as ob;
import lir::ir as lir_ir;
import lir::print as lir_print;
import module::loader as loader;
import target::a64asm as a64asm;
import target::native as nat;
import target::wasm as w;
import target::wasmasm as wasmasm;
import target::wasmobj as wobj;
import target::x64asm as x64asm;

/// User-facing options controlling which stages and functions `super-c inspect` renders.
pub(package) struct InspectOpts {
    pub(package) want_lir: bool,
    pub(package) want_opt_lir: bool,
    pub(package) want_asm: bool,
    pub(package) include_std: bool,
    pub(package) json: bool,
    pub(package) fn_filter: String,
}

/// Rendered text for one inspection stage plus parallel 1-based source line numbers (`0` = unmapped).
pub(package) struct StageOutput {
    pub(package) text: String,
    pub(package) lines: Vector<u32>,
}

extend StageOutput {
    pub(package) fn empty() StageOutput {
        return StageOutput { text: String::new(), lines: Vector::<u32>::new() };
    }
}

/// Complete output of `super-c inspect` across requested LIR and native/Wasm disassembly stages.
pub(package) struct InspectResult {
    pub(package) target_name: String,
    pub(package) arch_name: String,
    pub(package) opt: i32,
    pub(package) source_file: String,
    pub(package) lir: StageOutput,
    pub(package) opt_lir: StageOutput,
    pub(package) disasm: StageOutput,
    pub(package) has_lir: bool,
    pub(package) has_opt_lir: bool,
    pub(package) has_asm: bool,
}

extend InspectResult {
    pub(package) fn empty() InspectResult {
        return InspectResult {
            target_name: String::new(),
            arch_name: String::new(),
            opt: 0,
            source_file: String::new(),
            lir: StageOutput::empty(),
            opt_lir: StageOutput::empty(),
            disasm: StageOutput::empty(),
            has_lir: false,
            has_opt_lir: false,
            has_asm: false,
        };
    }
}

pub(package) const fn is_user_module(p: &loader::Package, m: usize) bool {
    if m >= p.modules.len() {
        return false;
    }
    let md = p.modules.at(m);
    if md.prelude || md.backend || md.pkg == loader::PKG_STD || md.pkg == loader::PKG_FFI || p.is_rt(m as i32) {
        return false;
    }
    let mp = md.path.as_str();
    if mp.starts_with("__std::") || mp.starts_with("std::") || mp.starts_with("ffi::") || mp.starts_with("__") {
        return false;
    }
    let f = md.file.as_str();
    if f.starts_with("std/") || f.starts_with("ffi/") || f.starts_with("./std/") || f.starts_with("./ffi/") || f.starts_with(
        "/std/",
    ) || f.starts_with("/ffi/") {
        return false;
    }
    let sr = p.std_root.as_str();
    if sr.len() != 0 && f.len() > sr.len() + 4 && f.starts_with(sr) {
        let rest = f.slice(sr.len(), f.len());
        if rest.starts_with("/std/") || rest.starts_with("/ffi/") {
            return false;
        }
    }
    return true;
}

/// Find the LIR file table index matching `source_file` (or `NONE` if absent).
pub(package) const fn primary_lir_file(pkg: &lir_ir::Package, source_file: str) u32 {
    if source_file.len() == 0 {
        return lir_ir::NONE;
    }
    for i in 0..pkg.files.len() {
        let f = pkg.spell(pkg.files[i]);
        if f == source_file || f.ends_with(source_file) || source_file.ends_with(f) {
            return i as u32;
        }
    }
    return lir_ir::NONE;
}

const fn name_matches_filter(name: str, filter: str) bool {
    if filter.len() == 0 {
        return true;
    }
    let clean = if name.len() > 1 && name[name.len() - 1] == b'_' {
        name.slice(0, name.len() - 1)
    } else {
        name
    };
    if name == filter || clean == filter {
        return true;
    }
    if filter == "main" && name == "__sc_user_main" {
        return true;
    }
    if clean.len() > filter.len() + 2 && clean.ends_with(filter) {
        let off = clean.len() - filter.len();
        if clean[off - 1] == b'_' && clean[off - 2] == b'_' {
            return true;
        }
    }
    return false;
}

const fn body_primary_file(b: &lir_ir::Body) u32 {
    for i in 0..b.locs.len() {
        if b.locs[i] != 0 {
            return b.lines[b.locs[i] as usize].file;
        }
    }
    return lir_ir::NONE;
}

/// Select defined LIR function symbol indices matching `include_std` and `fn_filter`.
pub(package) fn select_funcs(
    loader_p: &loader::Package,
    pkg: &lir_ir::Package,
    primary_file: u32,
    include_std: bool,
    fn_filter: str,
) Vector<u32> {
    let mut has_user_main = false;
    for s in 0..pkg.syms.len() {
        let y = pkg.syms[s];
        if y.kind == lir_ir::SK_FUNC && y.def != lir_ir::NONE && pkg.spell(y.name) == "__sc_user_main" {
            has_user_main = true;
            break;
        }
    }
    let mut out = Vector::<u32>::new();
    for s in 0..pkg.syms.len() {
        let y = pkg.syms[s];
        if y.kind != lir_ir::SK_FUNC || y.def == lir_ir::NONE {
            continue;
        }
        if y.unit == lir_ir::NONE && y.linkage == lir_ir::SL_LOCAL {
            continue;
        }
        let nm = pkg.spell(y.name);
        if !include_std {
            if has_user_main && nm == "main" {
                continue;
            }
            if nm != "__sc_user_main" && nm.starts_with("__sc_") {
                continue;
            }
            let user_unit = y.unit != lir_ir::NONE && is_user_module(loader_p, y.unit as usize);
            let user_file = primary_file != lir_ir::NONE && body_primary_file(&pkg.bodies[y.def as usize]) == primary_file;
            if !user_unit && !user_file {
                continue;
            }
        }
        if !name_matches_filter(nm, fn_filter) {
            continue;
        }
        out.push(s as u32);
    }
    return out;
}

const fn parse_u32_prefix(s: str, at: usize) (u32, usize) {
    let mut i = at;
    let mut v: u32 = 0;
    while i < s.len() && s[i] >= b'0' && s[i] <= b'9' {
        v = v * 10 + (s[i] - b'0') as u32;
        i += 1;
    }
    return (v, i);
}

const fn extract_lir_line(line: str, body_file: u32, primary_file: u32) u32 {
    if primary_file == lir_ir::NONE {
        return 0;
    }
    let mut bang: i64 = -1;
    let mut i = line.len();
    while i >= 2 {
        i -= 1;
        if line[i] == b'!' && line[i - 1] == b' ' {
            bang = i as i64;
            break;
        }
    }
    if bang < 0 {
        return 0;
    }
    let mut pos = (bang + 1) as usize;
    let mut f = body_file;
    if pos < line.len() && line[pos] == b'f' {
        let (fid, np) = parse_u32_prefix(line, pos + 1);
        if np == pos + 1 || np >= line.len() || line[np] != b':' {
            return 0;
        }
        f = fid;
        pos = np + 1;
    }
    if f != primary_file {
        return 0;
    }
    let (ln, np2) = parse_u32_prefix(line, pos);
    if np2 == pos {
        return 0;
    }
    return ln;
}

const fn display_fn_name(nm: str) str {
    if nm == "__sc_user_main" {
        return "main";
    }
    return nm;
}

/// Collect `SK_DATA` symbol indices transitively referenced by `funcs` in deterministic order.
fn collect_referenced_datas(pkg: &lir_ir::Package, funcs: []u32) Vector<u32> {
    let ns = pkg.syms.len();
    let mut seen = Vector::<bool>::new();
    seen.resize_default(ns);
    let mut out = Vector::<u32>::new();
    let mut work = Vector::<u32>::new();
    for fi in 0..funcs.len() {
        let s = funcs[fi] as usize;
        if s >= ns {
            continue;
        }
        let y = pkg.syms[s];
        if y.def == lir_ir::NONE {
            continue;
        }
        let b = &pkg.bodies[y.def as usize];
        for bi in 0..b.blocks.len() {
            let blk = b.blocks[bi];
            for ii in blk.start..blk.start + blk.len {
                let t = b.insts[ii as usize];
                if t.op != lir_ir::O_SYMADDR || t.a as usize >= b.syms.len() {
                    continue;
                }
                let cs = b.syms[t.a as usize] as usize;
                if cs < ns && !seen[cs] && pkg.syms[cs].kind == lir_ir::SK_DATA && pkg.syms[cs].def != lir_ir::NONE {
                    seen[cs] = true;
                    out.push(cs as u32);
                    work.push(cs as u32);
                }
            }
        }
    }
    let mut wi: usize = 0;
    while wi < work.len() {
        let ds = work[wi] as usize;
        wi += 1;
        let dd = pkg.data[pkg.syms[ds].def as usize];
        for r in dd.relocs..dd.relocs + dd.nrelocs {
            let ts = pkg.relocs[r as usize].sym as usize;
            if ts < ns && !seen[ts] && pkg.syms[ts].kind == lir_ir::SK_DATA && pkg.syms[ts].def != lir_ir::NONE {
                seen[ts] = true;
                out.push(ts as u32);
                work.push(ts as u32);
            }
        }
    }
    return out;
}

const fn is_printable_text_byte(b: u8) bool {
    return b >= 0x20 && b <= 0x7E || b == b'\n' || b == b'\r' || b == b'\t';
}

const fn classify_ascii_data(bs: []u8, total_size: u32, is_str_sym: bool) u8 {
    // Returns 0 = binary, 1 = .ascii (no trailing NUL), 2 = .asciz (trailing NUL).
    if bs.len() != total_size as usize || bs.len() == 0 {
        return 0;
    }
    if bs.len() == 1 && bs[0] == 0 {
        return if is_str_sym {
            2
        } else {
            0
        };
    }
    let nul_term = bs[bs.len() - 1] == 0;
    let body_len = if nul_term {
        bs.len() - 1
    } else {
        bs.len()
    };
    if body_len == 0 {
        return 0;
    }
    let mut has_visible = false;
    for i in 0..body_len {
        let b = bs[i];
        if !is_printable_text_byte(b) {
            return 0;
        }
        if b >= 0x21 && b <= 0x7E {
            has_visible = true;
        }
    }
    if !has_visible && !is_str_sym {
        return 0;
    }
    return if nul_term {
        2
    } else {
        1
    };
}

fn push_asm_escaped_str(out: &mut String, bs: []u8) {
    out.push_byte(b'"');
    for i in 0..bs.len() {
        let b = bs[i];
        if b == b'"' {
            out.push_str("\\\"");
        } else if b == b'\\' {
            out.push_str("\\\\");
        } else if b == b'\n' {
            out.push_str("\\n");
        } else if b == b'\r' {
            out.push_str("\\r");
        } else if b == b'\t' {
            out.push_str("\\t");
        } else {
            out.push_byte(b);
        }
    }
    out.push_byte(b'"');
}

fn push_asm_data_val(out: &mut String, v: u64) {
    if v < 16 {
        out.push_u64(v);
    } else {
        out.push_str("0x");
        out.push_hex(v, false);
    }
}

fn emit_asm_raw_chunk(out: &mut StageOutput, bs: []u8, start: usize, end: usize, align_log2: u8) {
    let mut off = start;
    while off < end {
        // Collapse runs of >= 8 zero bytes into `.zero`.
        let mut z = off;
        while z < end && bs[z] == 0 {
            z += 1;
        }
        if z - off >= 8 {
            out.text.format_into("        .zero   {}\n", z - off);
            out.lines.push(0);
            off = z;
            continue;
        }
        let rem = end - off;
        if (off & 7) == 0 && rem >= 8 && align_log2 >= 3 {
            let lo = bs[off] as u64 | bs[off + 1] as u64 << 8 | bs[off + 2] as u64 << 16 | bs[off + 3] as u64 << 24;
            let hi = bs[off + 4] as u64 | bs[off + 5] as u64 << 8 | bs[off + 6] as u64 << 16 | bs[off + 7] as u64 << 24;
            let v = lo | hi << 32;
            out.text.push_str("        .quad   ");
            push_asm_data_val(&mut out.text, v);
            out.text.push_byte(b'\n');
            out.lines.push(0);
            off += 8;
        } else if (off & 3) == 0 && rem >= 4 && align_log2 >= 2 {
            let v = bs[off] as u64 | bs[off + 1] as u64 << 8 | bs[off + 2] as u64 << 16 | bs[off + 3] as u64 << 24;
            out.text.push_str("        .long   ");
            push_asm_data_val(&mut out.text, v);
            out.text.push_byte(b'\n');
            out.lines.push(0);
            off += 4;
        } else if (off & 1) == 0 && rem >= 2 && align_log2 >= 1 {
            let v = bs[off] as u64 | bs[off + 1] as u64 << 8;
            out.text.push_str("        .short  ");
            push_asm_data_val(&mut out.text, v);
            out.text.push_byte(b'\n');
            out.lines.push(0);
            off += 2;
        } else {
            let mut take = rem.min(8);
            if align_log2 >= 1 && (off & 1) != 0 {
                take = 1;
            } else if align_log2 >= 2 && (off & 3) != 0 {
                take = take.min(4 - (off & 3));
            } else if align_log2 >= 3 && (off & 7) != 0 {
                take = take.min(8 - (off & 7));
            }
            out.text.push_str("        .byte   ");
            for k in 0..take {
                if k != 0 {
                    out.text.push_str(", ");
                }
                push_asm_data_val(&mut out.text, bs[off + k]);
            }
            out.text.push_byte(b'\n');
            out.lines.push(0);
            off += take;
        }
    }
}

fn emit_asm_pkg_data(pkg: &lir_ir::Package, s: usize, out: &mut StageOutput, emitted_any: &mut bool) {
    let y = pkg.syms[s];
    if y.kind != lir_ir::SK_DATA || y.def == lir_ir::NONE {
        return;
    }
    let dd = pkg.data[y.def as usize];
    let nm = pkg.spell(y.name);
    if *emitted_any {
        out.text.push_byte(b'\n');
        out.lines.push(0);
    }
    *emitted_any = true;
    out.text.push_str(nm);
    out.text.push_str(":\n");
    out.lines.push(0);

    let bs = pkg.data_bytes(&dd);
    if dd.nrelocs == 0 {
        let str_kind = classify_ascii_data(bs, dd.size, nm.starts_with(".str."));
        if str_kind == 2 {
            out.text.push_str("        .asciz  ");
            push_asm_escaped_str(&mut out.text, bs[0..bs.len() - 1]);
            out.text.push_byte(b'\n');
            out.lines.push(0);
            return;
        } else if str_kind == 1 {
            out.text.push_str("        .ascii  ");
            push_asm_escaped_str(&mut out.text, bs);
            out.text.push_byte(b'\n');
            out.lines.push(0);
            return;
        }
    }

    let mut rels = Vector::<u32>::with_capacity(dd.nrelocs as usize);
    for k in 0..dd.nrelocs {
        rels.push(dd.relocs + k);
    }
    rels.sort_by(
        fn(a: &u32, b: &u32) i32 {
            return pkg.relocs[(*a) as usize].offset.cmp(&pkg.relocs[(*b) as usize].offset);
        },
    );
    let ptr_sz = pkg.ptr_bytes as usize;
    let total = dd.size as usize;
    let mut off: usize = 0;
    let mut ri: usize = 0;
    while off < total {
        if ri < rels.len() && pkg.relocs[rels[ri] as usize].offset as usize == off {
            let r = pkg.relocs[rels[ri] as usize];
            ri += 1;
            let dir = if ptr_sz == 8 {
                "        .quad   "
            } else {
                "        .long   "
            };
            out.text.push_str(dir);
            out.text.push_str(display_fn_name(pkg.spell(pkg.syms[r.sym as usize].name)));
            if r.addend > 0 {
                out.text.format_into("+{}", r.addend);
            } else if r.addend < 0 {
                out.text.format_into("{}", r.addend);
            }
            out.text.push_byte(b'\n');
            out.lines.push(0);
            off = (off + ptr_sz).min(total);
            continue;
        }
        let next_rel = if ri < rels.len() {
            (pkg.relocs[rels[ri] as usize].offset as usize).min(total)
        } else {
            total
        };
        if off >= bs.len() {
            let zend = next_rel;
            out.text.format_into("        .zero   {}\n", zend - off);
            out.lines.push(0);
            off = zend;
            continue;
        }
        let chunk_end = next_rel.min(bs.len());
        emit_asm_raw_chunk(out, bs, off, chunk_end, dd.align_log2);
        off = chunk_end;
    }
}

fn emit_asm_obj_data(obj: &ob::Obj, sym_idx: usize, out: &mut StageOutput, emitted_any: &mut bool) {
    let sy = obj.syms[sym_idx];
    let sec_i = sy.sec as usize;
    if sec_i >= obj.secs.len() {
        return;
    }
    let sec_bytes = obj.secs[sec_i].bytes.as_slice();
    let off0 = sy.off as usize;
    let sz = sy.size as usize;
    if sz == 0 || sy.sec != ob::S_BSS && off0 + sz > sec_bytes.len() {
        return;
    }
    let nm = obj.name_of(sym_idx as u32);
    if *emitted_any {
        out.text.push_byte(b'\n');
        out.lines.push(0);
    }
    *emitted_any = true;
    out.text.push_str(nm);
    out.text.push_str(":\n");
    out.lines.push(0);
    if sy.sec == ob::S_BSS {
        out.text.format_into("        .zero   {}\n", sz);
        out.lines.push(0);
        return;
    }
    let bs = sec_bytes[off0..off0 + sz];
    let align_log2: u8 = if sz >= 8 && (off0 & 7) == 0 {
        3
    } else if sz >= 4 && (off0 & 3) == 0 {
        2
    } else if sz >= 2 && (off0 & 1) == 0 {
        1
    } else {
        0
    };
    let str_kind = classify_ascii_data(bs, sz as u32, nm.starts_with(".str."));
    if str_kind == 2 {
        out.text.push_str("        .asciz  ");
        push_asm_escaped_str(&mut out.text, bs[0..bs.len() - 1]);
        out.text.push_byte(b'\n');
        out.lines.push(0);
        return;
    } else if str_kind == 1 {
        out.text.push_str("        .ascii  ");
        push_asm_escaped_str(&mut out.text, bs);
        out.text.push_byte(b'\n');
        out.lines.push(0);
        return;
    }
    emit_asm_raw_chunk(out, bs, 0, bs.len(), align_log2);
}

/// Render selected functions and referenced data of `pkg` using `lir::print` with parallel source line numbers.
pub(package) fn render_lir_stage(pkg: &lir_ir::Package, funcs: []u32, primary_file: u32) StageOutput {
    let mut out = StageOutput::empty();
    let mut emitted_any = false;
    for fi in 0..funcs.len() {
        let s = funcs[fi] as usize;
        let y = pkg.syms[s];
        if y.def == lir_ir::NONE {
            continue;
        }
        if emitted_any {
            out.text.push_byte(b'\n');
            out.lines.push(0);
        }
        emitted_any = true;
        let mut buf = String::new();
        let b = &pkg.bodies[y.def as usize];
        lir_print::print_body(pkg, display_fn_name(pkg.spell(y.name)), b, &mut buf);
        let bf = body_primary_file(b);
        let bs = buf.as_str();
        let mut ls: usize = 0;
        while ls < bs.len() {
            let mut le = ls;
            while le < bs.len() && bs[le] != b'\n' {
                le += 1;
            }
            let ln_str = bs.slice(ls, le);
            out.text.push_str(ln_str);
            out.text.push_byte(b'\n');
            out.lines.push(extract_lir_line(ln_str, bf, primary_file));
            ls = if le < bs.len() {
                le + 1
            } else {
                bs.len()
            };
        }
    }
    let datas = collect_referenced_datas(pkg, funcs);
    if datas.len() != 0 {
        if emitted_any {
            out.text.push_byte(b'\n');
            out.lines.push(0);
        }
        for di in 0..datas.len() {
            let y = pkg.syms[datas[di] as usize];
            let mut dbuf = String::new();
            lir_print::print_data(pkg, y, &mut dbuf);
            let ds = dbuf.as_str();
            let mut ls: usize = 0;
            while ls < ds.len() {
                let mut le = ls;
                while le < ds.len() && ds[le] != b'\n' {
                    le += 1;
                }
                out.text.push_str(ds.slice(ls, le));
                out.text.push_byte(b'\n');
                out.lines.push(0);
                ls = if le < ds.len() {
                    le + 1
                } else {
                    ds.len()
                };
            }
        }
    }
    return out;
}

fn push_hex4(out: &mut String, v: u32) {
    let hex = "0123456789abcdef";
    if v >= 0x10000 {
        out.push_hex(v, false);
        return;
    }
    out.push_byte(hex[(v >> 12 & 0xF) as usize]);
    out.push_byte(hex[(v >> 8 & 0xF) as usize]);
    out.push_byte(hex[(v >> 4 & 0xF) as usize]);
    out.push_byte(hex[(v & 0xF) as usize]);
}

fn append_reloc_comment(out: &mut String, name: str, addend: i64) {
    out.push_str("  ; ");
    out.push_str(name);
    if addend > 0 {
        out.format_into("+{}", addend);
    } else if addend < 0 {
        out.format_into("{}", addend);
    }
}

const fn line_at_off(lines: []ob::OLine, rel_pc: u32, primary_file: u32) u32 {
    if primary_file == lir_ir::NONE {
        return 0;
    }
    let mut cur: u32 = 0;
    for i in 0..lines.len() {
        let ol = lines[i];
        if ol.off > rel_pc {
            break;
        }
        if ol.file == primary_file && ol.line != 0 {
            cur = ol.line;
        }
    }
    return cur;
}

fn render_asm_native(pkg: &lir_ir::Package, os: i32, isa: i32, funcs: []u32, primary_file: u32, err: &mut String) (
    bool,
    StageOutput
) {
    let mut obj = ob::Obj::new();
    let empty_datas: [u32; 0] = [];
    if !nat::build_native_obj(pkg, os, isa, funcs, empty_datas[0..0], &mut obj, err) {
        return (false, StageOutput::empty());
    }
    let is_x64 = nat::is_x64(isa);
    let text = obj.secs[ob::S_TEXT as usize].bytes.as_slice();

    // Map selected LIR symbol names so we emit only the requested functions in order.
    let mut want_names = Vector::<String>::with_capacity(funcs.len());
    for i in 0..funcs.len() {
        let nm = pkg.spell(pkg.syms[funcs[i] as usize].name);
        want_names.push(String::from_str(nm));
        let base_nm = format("{}.base", nm);
        for si in 0..obj.syms.len() {
            let sy = obj.syms[si];
            if sy.sec == ob::S_TEXT && (sy.flags & ob::SF_FUNC) != 0 && obj.name_of(si as u32) == base_nm.as_str() {
                want_names.push(base_nm);
                break;
            }
        }
    }

    // Collect text relocations sorted by offset for fast range lookup.
    let mut text_rels = Vector::<u32>::new();
    for r in 0..obj.rels.len() {
        if obj.rels[r].sec == ob::S_TEXT {
            text_rels.push(r as u32);
        }
    }
    text_rels.sort_by(
        fn(a: &u32, b: &u32) i32 {
            return obj.rels[(*a) as usize].off.cmp(&obj.rels[(*b) as usize].off);
        },
    );

    let mut out = StageOutput::empty();
    let mut emitted_any = false;
    let mut obj_data_refs = Vector::<u32>::new();
    let mut obj_data_seen = Vector::<bool>::new();
    obj_data_seen.resize_default(obj.syms.len());
    for wi in 0..want_names.len() {
        let target_nm = want_names.at(wi).as_str();
        let mut sym_idx: i32 = -1;
        for si in 0..obj.syms.len() {
            let sy = obj.syms[si];
            if sy.sec == ob::S_TEXT && (sy.flags & ob::SF_FUNC) != 0 && obj.name_of(si as u32) == target_nm {
                sym_idx = si as i32;
                break;
            }
        }
        if sym_idx < 0 {
            continue;
        }
        let sy = obj.syms[sym_idx as usize];
        let fn_off = sy.off as usize;
        let fn_end = fn_off + sy.size as usize;
        if fn_end > text.len() {
            continue;
        }
        // Locate matching `OFunc` line slice.
        let mut lstart: usize = 0;
        let mut lcount: usize = 0;
        for fi in 0..obj.funcs.len() {
            if obj.funcs[fi].sym == sym_idx as u32 {
                lstart = obj.funcs[fi].start as usize;
                lcount = obj.funcs[fi].n as usize;
                break;
            }
        }
        let fn_lines = if lcount != 0 && lstart + lcount <= obj.lines.len() {
            obj.lines[lstart..lstart + lcount]
        } else {
            obj.lines[0..0]
        };

        if emitted_any {
            out.text.push_byte(b'\n');
            out.lines.push(0);
        }
        emitted_any = true;
        out.text.push_str(display_fn_name(target_nm));
        out.text.push_str(":\n");
        out.lines.push(0);

        let mut pc = fn_off;
        let mut ri: usize = 0;
        while ri < text_rels.len() && obj.rels[text_rels[ri] as usize].off as usize < fn_off {
            ri += 1;
        }
        while pc < fn_end {
            let rel_pc = (pc - fn_off) as u32;
            let mut ins = String::new();
            let step: usize = if is_x64 {
                let dlen = x64asm::disassemble(text, pc, &mut ins) as usize;
                if dlen == 0 || pc + dlen > fn_end {
                    ins.clear();
                    ins.push_str(".byte 0x");
                    ins.push_hex(text[pc], false);
                    1
                } else {
                    dlen
                }
            } else if pc + 4 <= fn_end {
                let w = text[pc] as u32 | text[pc + 1] as u32 << 8 | text[pc + 2] as u32 << 16 | text[pc + 3] as u32 << 24;
                let _ = a64asm::disassemble(w, &mut ins);
                4
            } else {
                ins.push_str(".byte 0x");
                ins.push_hex(text[pc], false);
                1
            };

            out.text.push_str("  ");
            push_hex4(&mut out.text, rel_pc);
            out.text.push_str(":  ");
            out.text.push_string(&ins);

            let next_pc = pc + step;
            while ri < text_rels.len() && obj.rels[text_rels[ri] as usize].off as usize < next_pc {
                let r = obj.rels[text_rels[ri] as usize];
                if r.off as usize >= pc && r.sym as usize < obj.syms.len() {
                    let eff_addend = if is_x64 && r.addend == -4 && (ins.as_str().starts_with("call") || ins.as_str().starts_with(
                        "jmp",
                    )) {
                        0i64
                    } else {
                        r.addend
                    };
                    append_reloc_comment(&mut out.text, obj.name_of(r.sym), eff_addend);
                    let rsy = obj.syms[r.sym as usize];
                    if (rsy.sec == ob::S_RODATA || rsy.sec == ob::S_DATA || rsy.sec == ob::S_BSS) && !obj_data_seen[r.sym as usize] {
                        obj_data_seen[r.sym as usize] = true;
                        obj_data_refs.push(r.sym);
                    }
                }
                ri += 1;
            }
            out.text.push_byte(b'\n');
            out.lines.push(line_at_off(fn_lines, rel_pc, primary_file));
            pc = next_pc;
        }
    }
    let datas = collect_referenced_datas(pkg, funcs);
    let mut emitted_data_names = Vector::<String>::with_capacity(datas.len());
    for di in 0..datas.len() {
        let ds = datas[di] as usize;
        emit_asm_pkg_data(pkg, ds, &mut out, &mut emitted_any);
        emitted_data_names.push(String::from_str(pkg.spell(pkg.syms[ds].name)));
    }
    for oi in 0..obj_data_refs.len() {
        let osym = obj_data_refs[oi] as usize;
        let onm = obj.name_of(osym as u32);
        let mut dup = false;
        for ei in 0..emitted_data_names.len() {
            if emitted_data_names.at(ei).as_str() == onm {
                dup = true;
                break;
            }
        }
        if !dup {
            emit_asm_obj_data(&obj, osym, &mut out, &mut emitted_any);
        }
    }
    return (true, out);
}

const fn wasm_op_opens_block(ins: str) bool {
    return ins.starts_with("block") || ins.starts_with("loop") || ins.starts_with("if") || ins.starts_with("try");
}

const fn wasm_op_closes_block(ins: str) bool {
    return ins == "end" || ins == "end_block" || ins == "else" || ins.starts_with("catch");
}

fn render_asm_wasm(pkg: &lir_ir::Package, funcs: []u32, primary_file: u32, err: &mut String) (bool, StageOutput) {
    let mut wobj = wobj::WObj::new();
    let empty_datas: [u32; 0] = [];
    if !nat::build_wasm_obj(pkg, funcs, empty_datas[0..0], &mut wobj, err) {
        return (false, StageOutput::empty());
    }
    let mut want_names = Vector::<String>::with_capacity(funcs.len());
    for i in 0..funcs.len() {
        want_names.push(String::from_str(pkg.spell(pkg.syms[funcs[i] as usize].name)));
    }

    let mut out = StageOutput::empty();
    let mut emitted_any = false;
    for wi in 0..want_names.len() {
        let target_nm = want_names.at(wi).as_str();
        let mut fidx: i32 = -1;
        for fi in 0..wobj.funcs.len() {
            if wobj.name_of(wobj.funcs[fi].sym) == target_nm {
                fidx = fi as i32;
                break;
            }
        }
        if fidx < 0 {
            continue;
        }
        let wf = &wobj.funcs[fidx as usize];
        let fn_lines = wf.lines.as_slice();
        if emitted_any {
            out.text.push_byte(b'\n');
            out.lines.push(0);
        }
        emitted_any = true;
        out.text.push_str(display_fn_name(target_nm));
        out.text.push_str(":\n");
        out.lines.push(0);

        let code = wf.code.as_slice();
        let mut at: usize = 0;
        let mut depth: u32 = 0;
        let mut ri: usize = 0;
        while at < code.len() {
            let mut ins = String::new();
            let dlen = wasmasm::disassemble(code, at, code.len(), &mut ins) as usize;
            let step = if dlen == 0 || at + dlen > code.len() {
                ins.clear();
                ins.push_str(".byte 0x");
                ins.push_hex(code[at], false);
                1
            } else {
                dlen
            };
            let is_str = ins.as_str();
            if wasm_op_closes_block(is_str) && depth > 0 {
                depth -= 1;
            }
            out.text.push_str("  ");
            push_hex4(&mut out.text, at as u32);
            out.text.push_str(":  ");
            for _d in 0..depth {
                out.text.push_str("  ");
            }
            out.text.push_string(&ins);

            let next_at = at + step;
            while ri < wf.rels.len() && wf.rels[ri].off as usize < next_at {
                let r = wf.rels[ri];
                if r.off as usize >= at && r.kind != w::R_TYPE_INDEX_LEB && r.sym as usize < wobj.syms.len() {
                    append_reloc_comment(&mut out.text, wobj.name_of(r.sym), r.addend);
                }
                ri += 1;
            }
            out.text.push_byte(b'\n');
            out.lines.push(line_at_off(fn_lines, at as u32, primary_file));
            if wasm_op_opens_block(is_str) || is_str == "else" {
                depth += 1;
            }
            at = next_at;
        }
    }
    let datas = collect_referenced_datas(pkg, funcs);
    for di in 0..datas.len() {
        emit_asm_pkg_data(pkg, datas[di] as usize, &mut out, &mut emitted_any);
    }
    return (true, out);
}

/// Disassemble selected functions of prepared `pkg` for `(os, isa)` into `StageOutput`.
pub(package) fn render_asm_stage(
    pkg: &lir_ir::Package,
    os: i32,
    isa: i32,
    funcs: []u32,
    primary_file: u32,
    err: &mut String,
) (bool, StageOutput) {
    if nat::wasm32(os, isa) {
        return render_asm_wasm(pkg, funcs, primary_file, err);
    }
    return render_asm_native(pkg, os, isa, funcs, primary_file, err);
}

/// Format `res` as plain text (with stage banners when multiple stages are selected).
pub(package) fn render_text(res: &InspectResult) String {
    let nstages = if res.has_lir {
        1
    } else {
        0
    } + if res.has_opt_lir {
        1
    } else {
        0
    } + if res.has_asm {
        1
    } else {
        0
    };
    let mut out = String::new();
    let mut wrote = false;
    if res.has_lir {
        if nstages > 1 {
            out.push_str("=== LIR ===\n");
        }
        out.push_string(&res.lir.text);
        wrote = true;
    }
    if res.has_opt_lir {
        if wrote {
            out.push_byte(b'\n');
        }
        if nstages > 1 {
            out.format_into("=== Optimized LIR (-O{}) ===\n", res.opt);
        }
        out.push_string(&res.opt_lir.text);
        wrote = true;
    }
    if res.has_asm {
        if wrote {
            out.push_byte(b'\n');
        }
        if nstages > 1 {
            out.format_into(
                "=== Assembly ({}/{}, -O{}) ===\n",
                res.target_name.as_str(),
                res.arch_name.as_str(),
                res.opt,
            );
        }
        out.push_string(&res.disasm.text);
    }
    return out;
}

fn push_json_str(out: &mut String, s: str) {
    out.push_byte(b'"');
    for i in 0..s.len() {
        let b = s[i];
        if b == b'"' {
            out.push_str("\\\"");
        } else if b == b'\\' {
            out.push_str("\\\\");
        } else if b == b'\n' {
            out.push_str("\\n");
        } else if b == b'\r' {
            out.push_str("\\r");
        } else if b == b'\t' {
            out.push_str("\\t");
        } else if b < 0x20 {
            out.push_str("\\u00");
            let hex = "0123456789abcdef";
            out.push_byte(hex[(b >> 4 & 0xF) as usize]);
            out.push_byte(hex[(b & 0xF) as usize]);
        } else {
            out.push_byte(b);
        }
    }
    out.push_byte(b'"');
}

fn push_stage_json(out: &mut String, key: str, st: &StageOutput) {
    out.push_byte(b',');
    push_json_str(out, key);
    out.push_str(":{\"text\":");
    push_json_str(out, &st.text);
    out.push_str(",\"lines\":[");
    for i in 0..st.lines.len() {
        if i != 0 {
            out.push_byte(b',');
        }
        out.push_u64(st.lines[i]);
    }
    out.push_str("]}");
}

/// Format `res` as structured JSON with per-line source-line mappings for playground / tooling use.
pub(package) fn render_json(res: &InspectResult) String {
    let mut out = String::with_capacity(res.lir.text.len() + res.opt_lir.text.len() + res.disasm.text.len() + 256);
    out.push_str("{\"target\":");
    push_json_str(&mut out, &res.target_name);
    out.push_str(",\"arch\":");
    push_json_str(&mut out, &res.arch_name);
    out.format_into(",\"opt\":{},\"sourceFile\":", res.opt);
    push_json_str(&mut out, &res.source_file);
    if res.has_lir {
        push_stage_json(&mut out, "lir", &res.lir);
    }
    if res.has_opt_lir {
        push_stage_json(&mut out, "optLir", &res.opt_lir);
    }
    if res.has_asm {
        push_stage_json(&mut out, "asm", &res.disasm);
    }
    out.push_str("}\n");
    return out;
}
