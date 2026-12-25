// Documentation comment lint pass over parsed modules (`super-c lint --docs`).
// Unconditionally flags `///` on private items (`DOC_PRIVATE_ITEM`) and unresolved
// intra-doc links (`DOC_BROKEN_LINK`); when `require_pub_docs` is set, also requires `///`
// on `pub` items (`DOC_MISSING_PUB`) and a leading `//` module header (`DOC_MISSING_MODULE_HEADER`).
// Delegates all comment, header, and link parsing to `doc::extract`.
import ast::ast as ast;
import doc::extract as dex;
import driver::lint_conc as lconc;
import module::loader as loader;
import utils::diag_codes as dc;
import utils::errors as diag;

fn seed_builtin_symbols(known: &mut Set<String>) {
    let builtins: [str<'static>; 99] = [
        "bool",
        "char",
        "str",
        "void",
        "i8",
        "i16",
        "i32",
        "i64",
        "isize",
        "u8",
        "u16",
        "u32",
        "u64",
        "usize",
        "f32",
        "f64",
        "Self",
        "self",
        "Unit",
        "Never",
        "Simd",
        "Mask",
        "f32x4",
        "f32x8",
        "f64x2",
        "f64x4",
        "i32x4",
        "i32x8",
        "u8x16",
        "u8x32",
        "u32x4",
        "u64x2",
        "u64x4",
        "String",
        "Vector",
        "Map",
        "Set",
        "Option",
        "Some",
        "None",
        "Result",
        "Ok",
        "Err",
        "Slice",
        "SliceMut",
        "Array",
        "Box",
        "Arc",
        "Weak",
        "Mutex",
        "RwLock",
        "Channel",
        "Sender",
        "Receiver",
        "Range",
        "Ordering",
        "IoError",
        "IoErrorKind",
        "IoOp",
        "File",
        "Path",
        "Cell",
        "UnsafeCell",
        "RefCell",
        "Atomic",
        "Free",
        "Copy",
        "Clone",
        "Eq",
        "Ord",
        "Hash",
        "Format",
        "Send",
        "Sync",
        "Iterator",
        "IntoIterator",
        "Default",
        "Allocator",
        "Global",
        "Reflect",
        "Platform",
        "SoA",
        "SoASlice",
        "SoASliceMut",
        "SoAArray",
        "AoSoA",
        "println",
        "eprintln",
        "print",
        "eprint",
        "format",
        "assert",
        "assert_eq",
        "panic",
        "abort",
        "replace",
        "swap",
        "min",
        "max",
    ];
    for i in 0..99usize {
        known.insert(String::from_str(builtins[i]));
    }
    let attrs: [str<'static>; 18] = [
        "@test",
        "@inline",
        "@always_inline",
        "@no_inline",
        "@cold",
        "@hot",
        "@packed",
        "@align",
        "@derive",
        "@platform",
        "@no_const",
        "@pure",
        "@trusted",
        "@intrinsic",
        "@link",
        "@import",
        "@export",
        "@tail_call",
    ];
    for i in 0..18usize {
        known.insert(String::from_str(attrs[i]));
    }
}

fn target_type_name<'a>(src: str<'a>, a: &ast::Ast, ty_id: ast::NodeId) str<'a> {
    if !lconc::id_valid(a, ty_id) {
        return "";
    }
    let n = *a.at_const(ty_id);
    if n.kind == ast::NodeKind::NODE_IDENTIFIER {
        return lconc::ident_name(src, a, ty_id);
    }
    if n.kind == ast::NodeKind::NODE_TYPE_PATH {
        let parts = n.as_data.type_path.parts;
        if parts.len > 0 {
            return lconc::ident_name(src, a, a.list(parts)[(parts.len - 1) as usize]);
        }
    }
    return "";
}

fn insert_with_prefix(known: &mut Set<String>, prefix: str, name: str, also_unqualified: bool) {
    if name.len() == 0 {
        return;
    }
    if also_unqualified {
        known.insert(String::from_str(name));
    }
    if prefix.len() != 0 {
        known.insert(format("{}::{}", prefix, name));
    }
}

fn collect_module_symbols(
    p: &loader::Package,
    mi: usize,
    prefix: str,
    also_unqualified: bool,
    only_exported: bool,
    known: &mut Set<String>,
) {
    if mi >= p.modules.len() || !p.modules[mi].has_ast {
        return;
    }
    let a = p.module_ast_const(mi as ast::ModuleId);
    let src = p.modules[mi].orig_source();
    if !lconc::id_valid(a, a.root) || a.at_const(a.root).kind != ast::NodeKind::NODE_PROGRAM {
        return;
    }
    let items = a.at_const(a.root).as_data.program.items;
    for i in 0..items.len {
        let id = a.list(items)[i as usize];
        if !lconc::id_valid(a, id) {
            continue;
        }
        let n = *a.at_const(id);
        switch n.kind {
            NODE_FUNCTION => {
                let fd = a.ext(id).function;
                if only_exported && !ast::vis_exported(fd.vis) {
                    continue;
                }
                insert_with_prefix(known, prefix, lconc::ident_name(src, a, fd.name), also_unqualified);
            },
            NODE_STRUCT => {
                let ag = a.ext_agg(id);
                if only_exported && !ast::vis_exported(ag.vis) {
                    continue;
                }
                let sname = lconc::ident_name(src, a, ag.name);
                insert_with_prefix(known, prefix, sname, also_unqualified);
                for j in 0..ag.members.len {
                    let fid = a.list(ag.members)[j as usize];
                    if !lconc::id_valid(a, fid) || a.at_const(fid).kind != ast::NodeKind::NODE_FIELD {
                        continue;
                    }
                    let fd = a.at_const(fid).as_data.field;
                    let fname = lconc::ident_name(src, a, fd.name);
                    if sname.len() != 0 && fname.len() != 0 {
                        let dot = format("{}.{}", sname, fname);
                        let col = format("{}::{}", sname, fname);
                        insert_with_prefix(known, prefix, &dot, also_unqualified);
                        insert_with_prefix(known, prefix, &col, also_unqualified);
                    }
                }
            },
            NODE_ENUM => {
                let ag = a.ext_agg(id);
                if only_exported && !ast::vis_exported(ag.vis) {
                    continue;
                }
                let ename = lconc::ident_name(src, a, ag.name);
                insert_with_prefix(known, prefix, ename, also_unqualified);
                for j in 0..ag.members.len {
                    let vid = a.list(ag.members)[j as usize];
                    if !lconc::id_valid(a, vid) || a.at_const(vid).kind != ast::NodeKind::NODE_VARIANT {
                        continue;
                    }
                    let vname = lconc::ident_name(src, a, a.at_const(vid).as_data.variant.name);
                    if vname.len() != 0 {
                        insert_with_prefix(known, prefix, vname, also_unqualified);
                        if ename.len() != 0 {
                            let qual = format("{}::{}", ename, vname);
                            insert_with_prefix(known, prefix, &qual, also_unqualified);
                        }
                    }
                }
            },
            NODE_INTERFACE => {
                let idata = a.ext(id).interface_def;
                if only_exported && !ast::vis_exported(idata.vis) {
                    continue;
                }
                let iname = lconc::ident_name(src, a, idata.name);
                insert_with_prefix(known, prefix, iname, also_unqualified);
                for j in 0..idata.items.len {
                    let mid = a.list(idata.items)[j as usize];
                    if !lconc::id_valid(a, mid) {
                        continue;
                    }
                    let mn = *a.at_const(mid);
                    let mname = if mn.kind == ast::NodeKind::NODE_FUNCTION {
                        lconc::ident_name(src, a, a.ext(mid).function.name)
                    } else if mn.kind == ast::NodeKind::NODE_TYPE_ALIAS {
                        lconc::ident_name(src, a, mn.as_data.type_alias.name)
                    } else {
                        ""
                    };
                    if iname.len() != 0 && mname.len() != 0 {
                        let qual = format("{}::{}", iname, mname);
                        insert_with_prefix(known, prefix, &qual, also_unqualified);
                    }
                }
            },
            NODE_EXTEND => {
                let ed = a.ext_extend(id);
                let tname = target_type_name(src, a, ed.target_type);
                for j in 0..ed.items.len {
                    let mid = a.list(ed.items)[j as usize];
                    if !lconc::id_valid(a, mid) || a.at_const(mid).kind != ast::NodeKind::NODE_FUNCTION {
                        continue;
                    }
                    let fd = a.ext(mid).function;
                    if only_exported && !ast::vis_exported(fd.vis) {
                        continue;
                    }
                    let mname = lconc::ident_name(src, a, fd.name);
                    if mname.len() != 0 {
                        if tname.len() != 0 {
                            let qual = format("{}::{}", tname, mname);
                            insert_with_prefix(known, prefix, &qual, also_unqualified);
                        }
                        if !only_exported {
                            insert_with_prefix(known, prefix, mname, also_unqualified);
                        }
                    }
                }
            },
            NODE_TYPE_ALIAS => {
                let td = n.as_data.type_alias;
                if only_exported && !ast::vis_exported(td.vis) {
                    continue;
                }
                insert_with_prefix(known, prefix, lconc::ident_name(src, a, td.name), also_unqualified);
            },
            NODE_CONST => {
                let cd = n.as_const_def();
                if only_exported && !ast::vis_exported(cd.vis) {
                    continue;
                }
                insert_with_prefix(known, prefix, lconc::ident_name(src, a, cd.name), also_unqualified);
            },
            NODE_EXTERN_BLOCK => {
                let eb = n.as_data.extern_block;
                for j in 0..eb.items.len {
                    let eid = a.list(eb.items)[j as usize];
                    if !lconc::id_valid(a, eid) {
                        continue;
                    }
                    let en = *a.at_const(eid);
                    let ename = switch en.kind {
                        NODE_FUNCTION => lconc::ident_name(src, a, a.ext(eid).function.name),
                        NODE_STRUCT | NODE_ENUM => lconc::ident_name(src, a, a.ext_agg(eid).name),
                        NODE_TYPE_ALIAS => lconc::ident_name(src, a, en.as_data.type_alias.name),
                        NODE_CONST => lconc::ident_name(src, a, en.as_const_def().name),
                        _ => "",
                    };
                    insert_with_prefix(known, prefix, ename, also_unqualified);
                }
            },
            _ => {},
        }
    }
}

fn build_known_symbols(p: &loader::Package, m: usize) Set<String> {
    let mut known = Set::<String>::new();
    seed_builtin_symbols(&mut known);

    for k in 0..p.modules.len() {
        let mp = p.modules[k].path.as_str();
        if mp.len() != 0 {
            known.insert(String::from_str(mp));
            let mut last = mp;
            let mut idx: usize = 0;
            while idx + 1 < mp.len() {
                if mp[idx] == b':' && mp[idx + 1] == b':' {
                    last = mp.slice(idx + 2, mp.len());
                    idx += 2;
                    continue;
                }
                idx += 1;
            }
            if last.len() != 0 {
                known.insert(String::from_str(last));
            }
        }
        if p.modules[k].prelude {
            collect_module_symbols(p, k, "", true, true, &mut known);
        }
    }

    collect_module_symbols(p, m, "", true, false, &mut known);

    let a = p.module_ast_const(m as ast::ModuleId);
    let src = p.modules[m].orig_source();
    let items = a.at_const(a.root).as_data.program.items;
    for i in 0..items.len {
        let id = a.list(items)[i as usize];
        if !lconc::id_valid(a, id) || a.at_const(id).kind != ast::NodeKind::NODE_IMPORT {
            continue;
        }
        let imp = a.at_const(id).as_import();
        let mut mod_path = String::new();
        let mut last_seg = "";
        for j in 0..imp.path.len {
            let seg = lconc::ident_name(src, a, a.list(imp.path)[j as usize]);
            if seg.len() == 0 {
                continue;
            }
            if mod_path.len() != 0 {
                mod_path.push_str("::");
            }
            mod_path.push_str(seg);
            last_seg = seg;
        }
        if mod_path.len() == 0 {
            continue;
        }
        let alias = if lconc::id_valid(a, imp.alias) {
            lconc::ident_name(src, a, imp.alias)
        } else {
            last_seg
        };
        if alias.len() != 0 {
            known.insert(String::from_str(alias));
        }
        known.insert(mod_path.clone());
        let found = p.find_in(m as ast::ModuleId, &mod_path);
        if found >= 0 {
            collect_module_symbols(p, found as usize, alias, imp.glob, true, &mut known);
            if alias != mod_path.as_str() {
                collect_module_symbols(p, found as usize, &mod_path, false, true, &mut known);
            }
        }
    }
    return known;
}

fn module_has_symbol(p: &loader::Package, mi: usize, sym: str) bool {
    let mut local = Set::<String>::new();
    collect_module_symbols(p, mi, "", true, false, &mut local);
    return local.contains_by(&sym);
}

const fn find_last_sep(s: str) i64 {
    if s.len() < 2 {
        return -1;
    }
    let mut i = s.len() - 2;
    loop {
        if s[i] == b':' && s[i + 1] == b':' {
            return i as i64;
        }
        if i == 0 {
            break;
        }
        i -= 1;
    }
    return -1;
}

fn link_resolves(
    p: &loader::Package,
    m: usize,
    known: &Set<String>,
    target: str,
    self_type: str,
    generics: &Vector<String>,
) bool {
    if target.len() == 0 {
        return true;
    }
    if known.contains_by(&target) {
        return true;
    }
    for i in 0..generics.len() {
        if generics.at(i).as_str() == target {
            return true;
        }
    }
    if self_type.len() != 0 {
        if target.starts_with("Self::") {
            let qual = format("{}::{}", self_type, target.slice(6, target.len()));
            if known.contains(&qual) {
                return true;
            }
        } else if target.starts_with("self.") {
            let qual = format("{}.{}", self_type, target.slice(5, target.len()));
            if known.contains(&qual) {
                return true;
            }
        } else {
            let qual = format("{}::{}", self_type, target);
            if known.contains(&qual) {
                return true;
            }
        }
    }
    let sep = find_last_sep(target);
    if sep > 0 {
        let lhs = target.slice(0, sep as usize);
        let rhs = target.slice(sep as usize + 2, target.len());
        let mod_idx = p.find_in(m as ast::ModuleId, lhs);
        if mod_idx >= 0 && module_has_symbol(p, mod_idx as usize, rhs) {
            return true;
        }
        let sep2 = find_last_sep(lhs);
        if sep2 > 0 {
            let mod_part = lhs.slice(0, sep2 as usize);
            let item_part = target.slice(sep2 as usize + 2, target.len());
            let mod_idx2 = p.find_in(m as ast::ModuleId, mod_part);
            if mod_idx2 >= 0 && module_has_symbol(p, mod_idx2 as usize, item_part) {
                return true;
            }
        }
    }
    return false;
}

fn link_source_span(src: str, doc: &dex::DocComment, link: &dex::DocLink) (u32, u32) {
    let mut s = doc.start as usize;
    let mut e = doc.end as usize;
    if s > src.len() {
        s = src.len();
    }
    if e > src.len() {
        e = src.len();
    }
    if e > s {
        let window = src.slice(s, e);
        let needle = format("`{}`", link.target.as_str());
        let pos = window.find(&needle);
        if pos >= 0 {
            return (s + pos as usize) as u32, needle.len() as u32;
        }
        let pos2 = window.find(&link.target);
        if pos2 >= 0 {
            return (s + pos2 as usize) as u32, link.target.len() as u32;
        }
        return s as u32, (e - s) as u32;
    }
    let len = if s < src.len() {
        1u32
    } else {
        0u32
    };
    return s as u32, len;
}

fn check_doc_links(
    p: &loader::Package,
    m: usize,
    src: str,
    known: &Set<String>,
    doc: &dex::DocComment,
    self_type: str,
    generics: &Vector<String>,
    errs: &mut diag::Errors,
) {
    if doc.kind != dex::DOC_TRIPLE && doc.kind != dex::DOC_MIXED {
        return;
    }
    for i in 0..doc.links.len() {
        let link = doc.links.at(i);
        if !link_resolves(p, m, known, &link.target, self_type, generics) {
            let (at, len) = link_source_span(src, doc, link);
            errs.warn(dc::DOC_BROKEN_LINK, at, len, format("unresolved intra-doc link '{}'", link.target.as_str()));
        }
    }
}

fn collect_generic_names(src: str, a: &ast::Ast, list: ast::NodeList, out: &mut Vector<String>) {
    for i in 0..list.len {
        let gid = a.list(list)[i as usize];
        if !lconc::id_valid(a, gid) {
            continue;
        }
        let gn = *a.at_const(gid);
        if gn.kind == ast::NodeKind::NODE_GENERIC_PARAM {
            let nm = lconc::ident_name(src, a, a.ext(gid).generic_param.name);
            if nm.len() != 0 {
                out.push(String::from_str(nm));
            }
        }
    }
}

// Keep `node_end` on single-line declarations so trailing docs after `;` are inspected;
// use `name_end` on multi-line declarations so comments on the closing `}` line are ignored.
const fn decl_doc_bounds(src: str, node_start: u32, node_end: u32, name_end: u32) (u32, u32) {
    let s = node_start as usize;
    let e = if node_end as usize > src.len() {
        src.len()
    } else {
        node_end as usize
    };
    let mut single_line = true;
    let mut i = s;
    while i < e {
        if src[i] == b'\n' {
            single_line = false;
            break;
        }
        i += 1;
    }
    if single_line {
        return node_start, node_end;
    }
    return node_start, name_end;
}

const fn doc_span_or_name(doc: &dex::DocComment, name_sp: (u32, u32)) (u32, u32) {
    if doc.end > doc.start {
        return doc.start, doc.end - doc.start;
    }
    return name_sp._0, name_sp._1;
}

const fn span_at_len(src: str, start: u32, end: u32) (u32, u32) {
    let s = if start as usize > src.len() {
        src.len() as u32
    } else {
        start
    };
    let l = if end > s && end as usize <= src.len() {
        end - s
    } else if s as usize < src.len() {
        1u32
    } else {
        0u32
    };
    return s, l;
}

fn check_decl_doc(
    p: &loader::Package,
    m: usize,
    src: str,
    known: &Set<String>,
    decl_start: u32,
    decl_end: u32,
    name_sp: (u32, u32),
    kind_label: str,
    name: str,
    vis: u8,
    check_missing_pub: bool,
    self_type: str,
    generics: &Vector<String>,
    errs: &mut diag::Errors,
) {
    if decl_start as usize >= src.len() {
        return;
    }
    let doc = dex::extract_decl_doc(src, decl_start, decl_end, true);
    let has_triple = doc.kind == dex::DOC_TRIPLE || doc.kind == dex::DOC_MIXED;

    if vis == ast::VIS_PRIVATE && has_triple {
        let (at, len) = doc_span_or_name(&doc, name_sp);
        errs.warn(
            dc::DOC_PRIVATE_ITEM,
            at,
            len,
            format("doc comment '///' on private {} '{}'; use '//' for internal notes", kind_label, name),
        );
    }

    if has_triple {
        check_doc_links(p, m, src, known, &doc, self_type, generics, errs);
    }

    let is_pub = vis == ast::VIS_PUB || vis == ast::VIS_PUB_READ;
    if check_missing_pub && is_pub && !has_triple {
        errs.warn(
            dc::DOC_MISSING_PUB,
            name_sp._0,
            name_sp._1,
            format("missing '///' doc comment on public {} '{}'", kind_label, name),
        );
    }
}

/// Run documentation lints on parsed module `m`, appending warnings into `errs`.
/// Enforces private-item `///` and intra-doc links unconditionally; enforces missing `///` on
/// `pub` items and missing module headers when `require_pub_docs` is true.
pub(package) fn check_module(p: &loader::Package, m: usize, errs: &mut diag::Errors, require_pub_docs: bool) {
    if m >= p.modules.len() || !p.modules[m].has_ast {
        return;
    }
    let a = p.module_ast_const(m as ast::ModuleId);
    let src = p.modules[m].orig_source();
    if !lconc::id_valid(a, a.root) || a.at_const(a.root).kind != ast::NodeKind::NODE_PROGRAM {
        return;
    }

    let known = build_known_symbols(p, m);
    let empty_generics = Vector::<String>::new();

    let hdr = dex::extract_module_header(src);
    if require_pub_docs && hdr.kind == dex::DOC_NONE {
        let len = if src.len() > 0 {
            1u32
        } else {
            0u32
        };
        errs.warn(
            dc::DOC_MISSING_MODULE_HEADER,
            0,
            len,
            String::from_str("missing module header comment at top of file"),
        );
    } else if hdr.kind == dex::DOC_TRIPLE || hdr.kind == dex::DOC_MIXED {
        check_doc_links(p, m, src, &known, &hdr, "", &empty_generics, errs);
    }

    let items = a.at_const(a.root).as_data.program.items;
    for i in 0..items.len {
        let id = a.list(items)[i as usize];
        if !lconc::id_valid(a, id) || p.is_gen_synth(m as ast::ModuleId, id) {
            continue;
        }
        let n = *a.at_const(id);
        if n.span.start as usize >= src.len() {
            continue;
        }

        switch n.kind {
            NODE_FUNCTION => {
                let fd = a.ext(id).function;
                if fd.is_extern() {
                    continue;
                }
                let name = lconc::ident_name(src, a, fd.name);
                let nsp = if lconc::id_valid(a, fd.name) {
                    a.at_const(fd.name).span
                } else {
                    n.span
                };
                let (ds, de) = decl_doc_bounds(src, n.span.start, n.span.end, nsp.end);
                let mut gens = Vector::<String>::new();
                collect_generic_names(src, a, fd.generics, &mut gens);
                let req = require_pub_docs && name != "main";
                check_decl_doc(
                    p,
                    m,
                    src,
                    &known,
                    ds,
                    de,
                    span_at_len(src, nsp.start, nsp.end),
                    "function",
                    name,
                    fd.vis,
                    req,
                    "",
                    &gens,
                    errs,
                );
            },
            NODE_STRUCT => {
                let ag = a.ext_agg(id);
                if ag.is_extern {
                    continue;
                }
                let name = lconc::ident_name(src, a, ag.name);
                let nsp = if lconc::id_valid(a, ag.name) {
                    a.at_const(ag.name).span
                } else {
                    n.span
                };
                let (ds, de) = decl_doc_bounds(src, n.span.start, n.span.end, nsp.end);
                let mut gens = Vector::<String>::new();
                collect_generic_names(src, a, ag.generics, &mut gens);
                let label = if ag.is_union {
                    "union"
                } else {
                    "struct"
                };
                check_decl_doc(
                    p,
                    m,
                    src,
                    &known,
                    ds,
                    de,
                    span_at_len(src, nsp.start, nsp.end),
                    label,
                    name,
                    ag.vis,
                    require_pub_docs,
                    name,
                    &gens,
                    errs,
                );
                for j in 0..ag.members.len {
                    let fid = a.list(ag.members)[j as usize];
                    if !lconc::id_valid(a, fid) || a.at_const(fid).kind != ast::NodeKind::NODE_FIELD {
                        continue;
                    }
                    let fn_node = *a.at_const(fid);
                    let fld = fn_node.as_data.field;
                    let fname = lconc::ident_name(src, a, fld.name);
                    if fname.len() == 0 {
                        continue;
                    }
                    let fsp = if lconc::id_valid(a, fld.name) {
                        a.at_const(fld.name).span
                    } else {
                        fn_node.span
                    };
                    let (fds, fde) = decl_doc_bounds(src, fn_node.span.start, fn_node.span.end, fsp.end);
                    let fvis = if ag.vis == ast::VIS_PUB {
                        fld.vis
                    } else if ag.vis == ast::VIS_PRIVATE {
                        ast::VIS_PRIVATE
                    } else if fld.vis == ast::VIS_PUB {
                        ag.vis
                    } else {
                        fld.vis
                    };
                    let freq = require_pub_docs && ag.vis == ast::VIS_PUB && fld.vis == ast::VIS_PUB;
                    check_decl_doc(
                        p,
                        m,
                        src,
                        &known,
                        fds,
                        fde,
                        span_at_len(src, fsp.start, fsp.end),
                        "field",
                        fname,
                        fvis,
                        freq,
                        name,
                        &gens,
                        errs,
                    );
                }
            },
            NODE_ENUM => {
                let ag = a.ext_agg(id);
                let name = lconc::ident_name(src, a, ag.name);
                let nsp = if lconc::id_valid(a, ag.name) {
                    a.at_const(ag.name).span
                } else {
                    n.span
                };
                let (ds, de) = decl_doc_bounds(src, n.span.start, n.span.end, nsp.end);
                let mut gens = Vector::<String>::new();
                collect_generic_names(src, a, ag.generics, &mut gens);
                check_decl_doc(
                    p,
                    m,
                    src,
                    &known,
                    ds,
                    de,
                    span_at_len(src, nsp.start, nsp.end),
                    "enum",
                    name,
                    ag.vis,
                    require_pub_docs,
                    name,
                    &gens,
                    errs,
                );
                for j in 0..ag.members.len {
                    let vid = a.list(ag.members)[j as usize];
                    if !lconc::id_valid(a, vid) || a.at_const(vid).kind != ast::NodeKind::NODE_VARIANT {
                        continue;
                    }
                    let vn_node = *a.at_const(vid);
                    let vd = vn_node.as_variant();
                    let vname = lconc::ident_name(src, a, vd.name);
                    if vname.len() == 0 {
                        continue;
                    }
                    let vsp = if lconc::id_valid(a, vd.name) {
                        a.at_const(vd.name).span
                    } else {
                        vn_node.span
                    };
                    let (vds, vde) = decl_doc_bounds(src, vn_node.span.start, vn_node.span.end, vsp.end);
                    let vreq = require_pub_docs && ag.vis == ast::VIS_PUB;
                    check_decl_doc(
                        p,
                        m,
                        src,
                        &known,
                        vds,
                        vde,
                        span_at_len(src, vsp.start, vsp.end),
                        "variant",
                        vname,
                        ag.vis,
                        vreq,
                        name,
                        &gens,
                        errs,
                    );
                }
            },
            NODE_INTERFACE => {
                let idata = a.ext(id).interface_def;
                let name = lconc::ident_name(src, a, idata.name);
                let nsp = if lconc::id_valid(a, idata.name) {
                    a.at_const(idata.name).span
                } else {
                    n.span
                };
                let (ds, de) = decl_doc_bounds(src, n.span.start, n.span.end, nsp.end);
                let mut gens = Vector::<String>::new();
                collect_generic_names(src, a, idata.generics, &mut gens);
                check_decl_doc(
                    p,
                    m,
                    src,
                    &known,
                    ds,
                    de,
                    span_at_len(src, nsp.start, nsp.end),
                    "interface",
                    name,
                    idata.vis,
                    require_pub_docs,
                    name,
                    &gens,
                    errs,
                );
                for j in 0..idata.items.len {
                    let mid = a.list(idata.items)[j as usize];
                    if !lconc::id_valid(a, mid) || a.at_const(mid).kind != ast::NodeKind::NODE_FUNCTION {
                        continue;
                    }
                    let mn = *a.at_const(mid);
                    let mfd = a.ext(mid).function;
                    if mfd.is_spec() && src.slice(mn.span.start as usize, src.len()).starts_with("invariant") {
                        continue;
                    }
                    let mname = lconc::ident_name(src, a, mfd.name);
                    let mnsp = if lconc::id_valid(a, mfd.name) {
                        a.at_const(mfd.name).span
                    } else {
                        mn.span
                    };
                    let (mds, mde) = decl_doc_bounds(src, mn.span.start, mn.span.end, mnsp.end);
                    let mut mgens = Vector::<String>::new();
                    collect_generic_names(src, a, idata.generics, &mut mgens);
                    collect_generic_names(src, a, mfd.generics, &mut mgens);
                    check_decl_doc(
                        p,
                        m,
                        src,
                        &known,
                        mds,
                        mde,
                        span_at_len(src, mnsp.start, mnsp.end),
                        "method",
                        mname,
                        idata.vis,
                        false,
                        name,
                        &mgens,
                        errs,
                    );
                }
            },
            NODE_TYPE_ALIAS => {
                let td = n.as_data.type_alias;
                let name = lconc::ident_name(src, a, td.name);
                let nsp = if lconc::id_valid(a, td.name) {
                    a.at_const(td.name).span
                } else {
                    n.span
                };
                let (ds, de) = decl_doc_bounds(src, n.span.start, n.span.end, nsp.end);
                let mut gens = Vector::<String>::new();
                collect_generic_names(src, a, td.generics, &mut gens);
                check_decl_doc(
                    p,
                    m,
                    src,
                    &known,
                    ds,
                    de,
                    span_at_len(src, nsp.start, nsp.end),
                    "type alias",
                    name,
                    td.vis,
                    require_pub_docs,
                    "",
                    &gens,
                    errs,
                );
            },
            NODE_CONST => {
                let cd = n.as_const_def();
                if cd.is_extern {
                    continue;
                }
                let name = lconc::ident_name(src, a, cd.name);
                let nsp = if lconc::id_valid(a, cd.name) {
                    a.at_const(cd.name).span
                } else {
                    n.span
                };
                let (ds, de) = decl_doc_bounds(src, n.span.start, n.span.end, nsp.end);
                check_decl_doc(
                    p,
                    m,
                    src,
                    &known,
                    ds,
                    de,
                    span_at_len(src, nsp.start, nsp.end),
                    "constant",
                    name,
                    cd.vis,
                    require_pub_docs,
                    "",
                    &empty_generics,
                    errs,
                );
            },
            NODE_EXTEND => {
                let ed = a.ext_extend(id);
                let is_trait_impl = ed.interface_type != ast::NODE_NONE;
                let tname = target_type_name(src, a, ed.target_type);
                for j in 0..ed.items.len {
                    let mid = a.list(ed.items)[j as usize];
                    if !lconc::id_valid(a, mid) || a.at_const(mid).kind != ast::NodeKind::NODE_FUNCTION || p.is_gen_synth(
                        m as ast::ModuleId,
                        mid,
                    ) {
                        continue;
                    }
                    let mn = *a.at_const(mid);
                    let mfd = a.ext(mid).function;
                    if mfd.is_spec() && src.slice(mn.span.start as usize, src.len()).starts_with("invariant") {
                        continue;
                    }
                    let mname = lconc::ident_name(src, a, mfd.name);
                    let mnsp = if lconc::id_valid(a, mfd.name) {
                        a.at_const(mfd.name).span
                    } else {
                        mn.span
                    };
                    let (mds, mde) = decl_doc_bounds(src, mn.span.start, mn.span.end, mnsp.end);
                    let mut mgens = Vector::<String>::new();
                    collect_generic_names(src, a, ed.generics, &mut mgens);
                    collect_generic_names(src, a, mfd.generics, &mut mgens);
                    let req = require_pub_docs && !is_trait_impl;
                    let mvis = if is_trait_impl {
                        ast::VIS_PUB
                    } else {
                        mfd.vis
                    };
                    check_decl_doc(
                        p,
                        m,
                        src,
                        &known,
                        mds,
                        mde,
                        span_at_len(src, mnsp.start, mnsp.end),
                        "method",
                        mname,
                        mvis,
                        req,
                        tname,
                        &mgens,
                        errs,
                    );
                }
            },
            _ => {},
        }
    }
}
