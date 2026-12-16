// Native `pahole`-style struct layout report (`--layout-report[=PATH]` / `SC_LAYOUT_REPORT`):
// emits one JSON object per concrete struct (JSONL) with size, alignment, padding/holes, 64 B and
// 128 B cache-line counts and field crossings, sorted deterministically by (module, name, file, line).
// Reads the checked AST and `ir::layout::Svc` alone and never mutates IR, LIR, or emitted bytes.
import ast::ast as *;
import ir::layout as lay;
import module::loader as loader;
import utils::opt_report as optr;
import std::platform::fs as fs;

struct FieldRec {
    name: String,
    offset: u64,
    size: u64,
    align: u64,
}

struct HoleRec {
    offset: u64,
    size: u64,
}

struct StructRec {
    module: String,
    name: String,
    file: String,
    line: u32,
    size: u64,
    align: u64,
    pad_bytes: u64,
    packed: bool,
    ordered: bool,
    is_union: bool,
    cache_lines_64: u64,
    cache_lines_128: u64,
    crosses_64: u32,
    crosses_128: u32,
    fields: Vector<FieldRec>,
    holes: Vector<HoleRec>,
}

fn push_json_str(out: &mut String, s: str) {
    out.push_byte(b'"');
    for i in 0..s.len() {
        let b = s.byte_at(i);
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
            out.format_into("\\u00{:02x}", b);
        } else {
            out.push_byte(b);
        }
    }
    out.push_byte(b'"');
}

fn rec_cmp(a: &StructRec, b: &StructRec) i32 {
    let cm = a.module.cmp(&b.module);
    if cm != 0 {
        return cm;
    }
    let cn = a.name.cmp(&b.name);
    if cn != 0 {
        return cn;
    }
    let cf = a.file.cmp(&b.file);
    if cf != 0 {
        return cf;
    }
    if a.line < b.line {
        return -1;
    }
    if a.line > b.line {
        return 1;
    }
    return 0;
}

fn sort_order(rs: &Vector<StructRec>, ord: &mut Vector<usize>, tmp: &mut Vector<usize>, lo: usize, hi: usize) {
    if hi - lo <= 1 {
        return;
    }
    let mid = lo + (hi - lo) / 2;
    sort_order(rs, ord, tmp, lo, mid);
    sort_order(rs, ord, tmp, mid, hi);
    let mut a = lo;
    let mut b = mid;
    let mut k = lo;
    while a < mid && b < hi {
        if rec_cmp(rs.at(ord[a]), rs.at(ord[b])) <= 0 {
            tmp[k] = ord[a];
            a += 1;
        } else {
            tmp[k] = ord[b];
            b += 1;
        }
        k += 1;
    }
    while a < mid {
        tmp[k] = ord[a];
        a += 1;
        k += 1;
    }
    while b < hi {
        tmp[k] = ord[b];
        b += 1;
        k += 1;
    }
    for i in lo..hi {
        ord[i] = tmp[i];
    }
}

/// Collect concrete non-std struct layouts in `p` via `ir::layout::Svc` and write them as JSONL to `path`
/// (`"-"` writes to stderr). Returns false on write error.
pub(package) fn write(p: &loader::Package, path: str) bool {
    let mut lsvc = lay::Svc::new(p);
    let mut recs = Vector::<StructRec>::new();
    let mut ms = Vector::<lay::MemberAt>::new();
    for mi in 0..p.modules.len() {
        let md = p.modules.at(mi);
        if md.pkg == loader::PKG_STD || !md.has_ast {
            continue;
        }
        let m = mi as ModuleId;
        let ast = unsafe &*p.module_ast_const(m);
        let n_nodes = ast.nodes.len();
        for di in 0..n_nodes {
            let dn = di as NodeId;
            let nd = ast.at_const(dn);
            if nd.kind != NodeKind::NODE_STRUCT {
                continue;
            }
            let agg = unsafe ast.ext(dn).aggregate;
            if agg.is_extern || agg.is_generative || agg.generics.len != 0 || agg.name == NODE_NONE {
                continue;
            }
            let tl = lsvc.decl_layout(m, dn);
            if !tl.ok {
                continue;
            }
            ms.truncate(0);
            if !lsvc.decl_members(m, dn, null, &mut ms) {
                continue;
            }
            let nsp = ast.at_const(agg.name).as_data.name.text;
            let sname = md.source.as_str().slice(nsp.start as usize, nsp.end as usize);
            let (line, _) = if mi < p.lines.len() {
                optr::span_line_col(p.lines.at(mi), nd.span.start)
            } else {
                (0u32, 0u32)
            };
            let packed = ast.attr_of(dn, AttrKind::ATTR_PACKED) != null;
            let ordered = ast.attr_of(dn, AttrKind::ATTR_ORDERED) != null || packed || agg.is_union;
            let mut fields = Vector::<FieldRec>::with_capacity(ms.len());
            let mut holes = Vector::<HoleRec>::new();
            let mut field_sum: u64 = 0;
            let mut cur_end: u64 = 0;
            let mut c64: u32 = 0;
            let mut c128: u32 = 0;
            for k in 0..ms.len() {
                let ma = ms[k];
                let fnode = unsafe ast.list(agg.members)[ma.pos as usize];
                let fdata = ast.at_const(fnode).as_data.field;
                let fname = if fdata.name != NODE_NONE {
                    let fsp = ast.at_const(fdata.name).as_data.name.text;
                    String::from_str(md.source.as_str().slice(fsp.start as usize, fsp.end as usize))
                } else {
                    format("_{}", ma.pos)
                };
                if !agg.is_union && ma.off > cur_end {
                    holes.push(HoleRec { offset: cur_end, size: ma.off - cur_end });
                }
                if ma.size > 0 {
                    if ma.off / 64 != (ma.off + ma.size - 1) / 64 {
                        c64 += 1;
                    }
                    if ma.off / 128 != (ma.off + ma.size - 1) / 128 {
                        c128 += 1;
                    }
                }
                field_sum += ma.size;
                if !agg.is_union && ma.off + ma.size > cur_end {
                    cur_end = ma.off + ma.size;
                }
                fields.push(FieldRec { name: fname, offset: ma.off, size: ma.size, align: ma.align });
            }
            if !agg.is_union && tl.size > cur_end {
                holes.push(HoleRec { offset: cur_end, size: tl.size - cur_end });
            }
            let pad_bytes = if agg.is_union || field_sum >= tl.size {
                0u64
            } else {
                tl.size - field_sum
            };
            let cl64 = if tl.size == 0 {
                0u64
            } else {
                (tl.size + 63) / 64
            };
            let cl128 = if tl.size == 0 {
                0u64
            } else {
                (tl.size + 127) / 128
            };
            recs.push(
                StructRec {
                    module: String::from_str(&md.path),
                    name: String::from_str(sname),
                    file: String::from_str(&md.file),
                    line: line,
                    size: tl.size,
                    align: tl.align,
                    pad_bytes: pad_bytes,
                    packed: packed,
                    ordered: ordered,
                    is_union: agg.is_union,
                    cache_lines_64: cl64,
                    cache_lines_128: cl128,
                    crosses_64: c64,
                    crosses_128: c128,
                    fields: fields,
                    holes: holes,
                },
            );
        }
    }
    let n = recs.len();
    let mut ord = Vector::<usize>::with_capacity(n);
    let mut tmp = Vector::<usize>::with_capacity(n);
    for i in 0..n {
        ord.push(i);
        tmp.push(0);
    }
    if n > 1 {
        sort_order(&recs, &mut ord, &mut tmp, 0, n);
    }
    let mut out = String::with_capacity(n * 192);
    for i in 0..n {
        let r = recs.at(ord[i]);
        out.push_str("{\"name\":");
        push_json_str(&mut out, &r.name);
        out.push_str(",\"module\":");
        push_json_str(&mut out, &r.module);
        out.push_str(",\"file\":");
        push_json_str(&mut out, &r.file);
        out.format_into(
            ",\"line\":{},\"size\":{},\"align\":{},\"pad_bytes\":{},\"packed\":{},\"ordered\":{},\"union\":{},\"cache_lines_64\":{},\"cache_lines_128\":{},\"crosses_64\":{},\"crosses_128\":{},\"holes\":[",
            r.line,
            r.size,
            r.align,
            r.pad_bytes,
            r.packed,
            r.ordered,
            r.is_union,
            r.cache_lines_64,
            r.cache_lines_128,
            r.crosses_64,
            r.crosses_128,
        );
        for h in 0..r.holes.len() {
            if h != 0 {
                out.push_byte(b',');
            }
            let hr = r.holes[h];
            out.format_into("{{\"offset\":{},\"size\":{}}}", hr.offset, hr.size);
        }
        out.push_str("],\"fields\":[");
        for f in 0..r.fields.len() {
            if f != 0 {
                out.push_byte(b',');
            }
            let fr = r.fields.at(f);
            out.push_str("{\"name\":");
            push_json_str(&mut out, &fr.name);
            out.format_into(",\"offset\":{},\"size\":{},\"align\":{}}}", fr.offset, fr.size, fr.align);
        }
        out.push_str("]}\n");
    }
    if path == "-" || path.len() == 0 {
        eprint("{}", out.as_str());
        return true;
    }
    let bytes = unsafe Slice::<u8> { ptr: out.as_str().ptr(), len: out.len() };
    let ok = switch fs::open(path, fs::OpenOptions { write: true, create: true, truncate: true, mode: 0o644 }) {
        Ok(mut f) => f.write_all(bytes).is_ok() && f.close().is_ok(),
        Err(_) => false,
    };
    if !ok {
        eprintln("error: cannot write layout report '{}'", path);
        return false;
    }
    return true;
}
