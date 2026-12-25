// Trusted-code-base (TCB) audit (`super-c audit`) and per-package trusted-code bans
// (`no-trusted-code` in build.toml / `--no-trusted-code=<pkg>`). Both walk the same active,
// platform-filtered AST so the audit report and the compiler gate agree on every site.
import ast::ast as ast;
import lexer::token as tok;
import lexer::token_type as tt;
import module::loader as loader;
import std::parallel::atomics as atm;
import std::parallel::runtime as prt;
import std::parallel::sync as psy;
import utils::errors as diag;
import utils::diag_codes as dc;

pub(package) const PKG_KIND_PROJECT: u8 = 0;
pub(package) const PKG_KIND_VENDOR: u8 = 1;
pub(package) const PKG_KIND_STD: u8 = 2;
pub(package) const PKG_KIND_FFI: u8 = 3;

/// One trusted-code site recorded from a module's active AST.
pub(package) struct AuditEntry {
    pub(package) file: String,
    pub(package) line: u32,
    pub(package) col: u32,
    pub(package) offset: u32,
    pub(package) len: u32,
    pub(package) kind: str<'static>,
    pub(package) pkg: String,
    pub(package) pkg_kind: u8,
    pub(package) detail: String,
    pub(package) module_idx: usize,
}

struct AuditWalker<'a> {
    a: &'a ast::Ast,
    src: str<'a>,
    file: str<'a>,
    pkg: String,
    pkg_kind: u8,
    module_idx: usize,
    line_starts: Vector<u32>,
    out: Vector<AuditEntry>,
}

const fn pkg_info(p: &loader::Package, pkg: u32) (String, u8) {
    if pkg == loader::PKG_STD {
        return (String::from_str("std"), PKG_KIND_STD);
    }
    if pkg == loader::PKG_FFI {
        return (String::from_str("ffi"), PKG_KIND_FFI);
    }
    if pkg >= loader::PKG_VENDOR {
        let vi = (pkg - loader::PKG_VENDOR) as usize;
        if vi < p.vendors.len() {
            return (p.vendors.at(vi).clone(), PKG_KIND_VENDOR);
        }
        return (String::from_str("vendor"), PKG_KIND_VENDOR);
    }
    return (String::from_str("project"), PKG_KIND_PROJECT);
}

fn node_name<'a>(a: &ast::Ast, src: str<'a>, id: ast::NodeId) str<'a> {
    if id == ast::NODE_NONE {
        return "";
    }
    let n = a.at_const(id);
    if n.kind == ast::NodeKind::NODE_IDENTIFIER {
        let sp = n.span;
        if sp.start as usize <= sp.end as usize && sp.end as usize <= src.len() {
            return src[sp.start as usize..sp.end as usize];
        }
    }
    return "";
}

fn unsafe_claims_text(claims: u32) String {
    let mut s = String::from_str("@unsafe(");
    let mut first = true;
    if (claims & ast::UNSAFE_SAFE) != 0 {
        s.push_str("safe");
        first = false;
    }
    if (claims & ast::UNSAFE_CONST) != 0 {
        if !first {
            s.push_str(", ");
        }
        s.push_str("const");
        first = false;
    }
    if (claims & ast::UNSAFE_NAKED) != 0 {
        if !first {
            s.push_str(", ");
        }
        s.push_str("naked");
        first = false;
    }
    if (claims & ast::UNSAFE_LINK_SECTION) != 0 {
        if !first {
            s.push_str(", ");
        }
        s.push_str("link_section");
    }
    s.push_byte(b')');
    return s;
}

extend AuditWalker<'_> {
    fn record(self: &mut Self, sp: tok::Span, kind: str<'static>, detail: String) {
        let off = if sp.start as usize <= self.src.len() {
            sp.start
        } else {
            self.src.len() as u32
        };
        let mut slen = if sp.end > sp.start {
            sp.end - sp.start
        } else {
            1u32
        };
        if off as usize + slen as usize > self.src.len() {
            slen = 1;
        }
        let line = diag::line_in(&self.line_starts, off);
        let lstart = self.line_starts[(line - 1) as usize];
        let col = off - lstart + 1;
        self.out.push(
            AuditEntry {
                file: String::from_str(self.file),
                line: line,
                col: col,
                offset: off,
                len: slen,
                kind: kind,
                pkg: self.pkg.clone(),
                pkg_kind: self.pkg_kind,
                detail: detail,
                module_idx: self.module_idx,
            },
        );
    }

    fn check_item_attrs(self: &mut Self, id: ast::NodeId, name: str) {
        let sp = self.a.at_const(id).span;
        let tr = self.a.attr_of(id, ast::AttrKind::ATTR_TRUSTED);
        if tr != null {
            let det = if name.len() != 0 {
                format("@trusted {}", name)
            } else {
                String::from_str("@trusted")
            };
            self.record(sp, "trusted-attr", det);
        }
        if let Some(ua) = self.a.attr_ref(id, ast::AttrKind::ATTR_UNSAFE) {
            let claims = ua.arg;
            let mut det = unsafe_claims_text(claims);
            if name.len() != 0 {
                det.push_byte(b' ');
                det.push_str(name);
            }
            self.record(sp, "unsafe-attr", det);
        }
    }

    fn check_export_requires(self: &mut Self, id: ast::NodeId, name: str) {
        let ex = self.a.attr_of(id, ast::AttrKind::ATTR_EXPORT);
        if ex == null {
            return;
        }
        let (cs, ce) = self.a.contracts_of(id);
        for k in cs..ce {
            let c = *self.a.contracts.at(k as usize);
            if c.kind == ast::CT_REQUIRES {
                let det = if name.len() != 0 {
                    format("@export fn {} has unchecked requires", name)
                } else {
                    String::from_str("@export fn has unchecked requires")
                };
                self.record(tok::Span::new(c.at, c.at + 8), "export-requires", det);
                break;
            }
        }
    }

    fn walk_list(self: &mut Self, list: ast::NodeList, ctx: str, in_extern: bool) {
        for i in 0..list.len {
            let cid = self.a.list(list)[i as usize];
            self.walk(cid, ctx, in_extern);
        }
    }

    fn walk(self: &mut Self, id: ast::NodeId, ctx: str, in_extern: bool) {
        if id == ast::NODE_NONE {
            return;
        }
        let raw = (id & ast::NODE_BODY_MASK) as usize;
        let limit = if (id & ast::NODE_BODY) != 0 {
            self.a.b.nodes.len()
        } else {
            self.a.nodes.len()
        };
        if raw >= limit {
            return;
        }
        let n = *self.a.at_const(id);
        switch n.kind {
            NODE_PROGRAM => {
                self.walk_list(n.as_data.program.items, "", false);
            },
            NODE_EXTERN_BLOCK => {
                self.walk_list(n.as_data.extern_block.items, ctx, true);
            },
            NODE_FUNCTION => {
                let fd = self.a.ext(id).function;
                let nm = node_name(self.a, self.src, fd.name);
                self.check_item_attrs(id, nm);
                self.check_export_requires(id, nm);
                if fd.is_extern() || in_extern {
                    let det = if nm.len() != 0 {
                        format("extern fn {}", nm)
                    } else {
                        String::from_str("extern fn")
                    };
                    self.record(n.span, "extern-fn", det);
                } else if fd.is_unsafe() {
                    let det = if nm.len() != 0 {
                        format("unsafe fn {}", nm)
                    } else {
                        String::from_str("unsafe fn")
                    };
                    self.record(n.span, "unsafe-fn", det);
                }
                let next_ctx = if nm.len() != 0 {
                    nm
                } else {
                    ctx
                };
                self.walk(fd.body, next_ctx, false);
            },
            NODE_EXTEND => {
                let ed = self.a.ext_extend(id);
                self.check_item_attrs(id, "");
                if ed.is_unsafe {
                    self.record(n.span, "unsafe-extend", String::from_str("unsafe extend"));
                }
                self.walk_list(ed.items, ctx, false);
            },
            NODE_STRUCT | NODE_ENUM => {
                let ag = self.a.ext_agg(id);
                let nm = node_name(self.a, self.src, ag.name);
                self.check_item_attrs(id, nm);
                if ag.is_extern || in_extern {
                    let det = if nm.len() != 0 {
                        format("extern type {}", nm)
                    } else {
                        String::from_str("extern type")
                    };
                    self.record(n.span, "extern-type", det);
                }
                self.walk_list(ag.members, nm, false);
            },
            NODE_FIELD => {
                let fd = n.as_data.field;
                self.walk(fd.value, ctx, false);
            },
            NODE_VARIANT => {
                let vd = n.as_variant();
                self.walk(vd.value, ctx, false);
            },
            NODE_INTERFACE => {
                let idata = self.a.ext(id).interface_def;
                let nm = node_name(self.a, self.src, idata.name);
                self.check_item_attrs(id, nm);
                self.walk_list(idata.items, nm, false);
            },
            NODE_CONST => {
                let cd = n.as_const_def();
                let nm = node_name(self.a, self.src, cd.name);
                self.check_item_attrs(id, nm);
                if cd.is_extern || in_extern {
                    let det = if nm.len() != 0 {
                        format("extern static {}", nm)
                    } else {
                        String::from_str("extern static")
                    };
                    self.record(n.span, "extern-static", det);
                } else if cd.is_static_mut {
                    let det = if nm.len() != 0 {
                        format("static mut {}", nm)
                    } else {
                        String::from_str("static mut")
                    };
                    self.record(n.span, "static-mut", det);
                }
                self.walk(cd.value, ctx, false);
            },
            NODE_ASM => {
                let det = if ctx.len() != 0 {
                    format("asm in {}", ctx)
                } else {
                    String::from_str("module asm")
                };
                self.record(n.span, "inline-asm", det);
                let ad = self.a.ext(id).asm_stmt;
                self.walk_list(ad.outputs, ctx, false);
                self.walk_list(ad.inputs, ctx, false);
            },
            NODE_UNARY => {
                let ud = n.as_unary();
                if ud.op == tt::TokenType::Unsafe {
                    let is_blk = ud.operand != ast::NODE_NONE && self.a.at_const(ud.operand).kind == ast::NodeKind::NODE_BLOCK;
                    let kind = if is_blk {
                        "unsafe-block"
                    } else {
                        "unsafe-expr"
                    };
                    let det = if ctx.len() != 0 {
                        format("in {}", ctx)
                    } else {
                        String::new()
                    };
                    self.record(n.span, kind, det);
                }
                self.walk(ud.operand, ctx, false);
            },
            NODE_BLOCK | NODE_SELECT | NODE_INTERP => {
                self.walk_list(n.as_data.block.statements, ctx, false);
            },
            NODE_LET => {
                self.walk(n.as_data.let_stmt.value, ctx, false);
            },
            NODE_EXPRESSION_STATEMENT | NODE_DEFER | NODE_STATIC_ASSERT | NODE_LAUNCH | NODE_OLD => {
                self.walk(n.as_data.single.value, ctx, false);
            },
            NODE_RETURN => {
                self.walk_list(n.as_data.return_stmt.values, ctx, false);
            },
            NODE_BREAK | NODE_CONTINUE => {
                self.walk(n.as_data.flow.value, ctx, false);
            },
            NODE_IF | NODE_FIELD_IF => {
                let idata = n.as_data.if_stmt;
                self.walk(idata.condition, ctx, false);
                self.walk(idata.then_branch, ctx, false);
                self.walk(idata.else_branch, ctx, false);
            },
            NODE_WHILE => {
                let wd = n.as_while();
                self.walk(wd.condition, ctx, false);
                self.walk(wd.body, ctx, false);
            },
            NODE_FOR | NODE_INLINE_FOR | NODE_PARALLEL_FOR | NODE_FORALL | NODE_EXISTS | NODE_FIELD_FOR => {
                let fd = self.a.ext_for(id);
                self.walk(fd.iterable, ctx, false);
                self.walk(fd.body, ctx, false);
            },
            NODE_BINARY | NODE_ASSIGNMENT => {
                let bd = n.as_binary();
                self.walk(bd.left, ctx, false);
                self.walk(bd.right, ctx, false);
            },
            NODE_RANGE => {
                let pr = n.as_pattern_range();
                self.walk(pr.start, ctx, false);
                self.walk(pr.end, ctx, false);
            },
            NODE_CALL => {
                let cd = n.as_data.call;
                self.walk(cd.callee, ctx, false);
                self.walk_list(cd.args, ctx, false);
            },
            NODE_CLOSURE => {
                let cl = self.a.ext_closure(id);
                self.walk(cl.body, ctx, false);
            },
            NODE_INDEX => {
                let ix = n.as_data.index;
                self.walk(ix.object, ctx, false);
                self.walk(ix.index, ctx, false);
            },
            NODE_MEMBER => {
                self.walk(n.as_data.member.object, ctx, false);
            },
            NODE_CAST => {
                self.walk(n.as_data.cast.expression, ctx, false);
            },
            NODE_GENERIC_SPECIALIZATION => {
                self.walk(n.as_data.specialization.expression, ctx, false);
            },
            NODE_MATCH => {
                let md = n.as_data.match_expr;
                self.walk(md.value, ctx, false);
                self.walk_list(md.arms, ctx, false);
            },
            NODE_MATCH_ARM => {
                let ma = n.as_data.match_arm;
                self.walk(ma.guard, ctx, false);
                self.walk(ma.body, ctx, false);
            },
            NODE_SELECT_ARM => {
                let sa = n.as_select_arm();
                self.walk(sa.op, ctx, false);
                self.walk(sa.value, ctx, false);
                self.walk(sa.body, ctx, false);
            },
            NODE_ARRAY_LITERAL | NODE_TUPLE => {
                self.walk_list(n.as_data.array_literal.elements, ctx, false);
            },
            NODE_STRUCT_INITIALIZER => {
                self.walk_list(n.as_data.struct_initializer.fields, ctx, false);
                if n.as_data.struct_initializer.base != ast::NODE_NONE {
                    self.walk(n.as_data.struct_initializer.base, ctx, false);
                }
            },
            NODE_FIELD_INITIALIZER => {
                self.walk(n.as_data.field_initializer.value, ctx, false);
            },
            NODE_VA_EXPR => {
                let va = n.as_data.va_op;
                self.walk(va.ap, ctx, false);
                self.walk(va.extra, ctx, false);
            },
            _ => {},
        }
    }
}

/// Collect all trusted-code sites in module `mi` of package `p`.
pub(package) fn collect_module(p: &loader::Package, mi: usize, out: &mut Vector<AuditEntry>) {
    let m = &p.modules[mi];
    if !m.has_ast || m.file.len() == 0 {
        return;
    }
    let a = m.ast.get_ref();
    let src = m.orig_source();
    let (pkg_name, pkg_kind) = pkg_info(p, m.pkg);
    let mut w = AuditWalker {
        a: a,
        src: src,
        file: m.file.as_str(),
        pkg: pkg_name,
        pkg_kind: pkg_kind,
        module_idx: mi,
        line_starts: diag::line_starts_of(src),
        out: replace(out, Vector::<AuditEntry>::new()),
    };
    w.walk(a.root, "", false);
    *out = replace(&mut w.out, Vector::<AuditEntry>::new());
}

const fn entry_cmp(a: &AuditEntry, b: &AuditEntry) i32 {
    let af = a.file.as_str();
    let bf = b.file.as_str();
    let fc = af.cmp(&bf);
    if fc != 0 {
        return fc;
    }
    if a.line != b.line {
        return a.line.cmp(&b.line);
    }
    if a.col != b.col {
        return a.col.cmp(&b.col);
    }
    let kc = a.kind.cmp(&b.kind);
    if kc != 0 {
        return kc;
    }
    let ad = a.detail.as_str();
    let bd = b.detail.as_str();
    return ad.cmp(&bd);
}

struct AuditParCtx {
    p: *const loader::Package,
    out: *mut Vector<AuditEntry>,
    next: atm::Atomic<usize>,
    n: usize,
}

fn audit_worker(ctx: *const AuditParCtx) {
    loop {
        let mi = unsafe (*ctx).next.fetch_add(1, atm::MemoryOrder::Relaxed);
        if mi >= unsafe (*ctx).n {
            return;
        }
        let p = unsafe &*(*ctx).p;
        let slot = unsafe &mut *((*ctx).out + mi);
        collect_module(p, mi, slot);
    }
}

/// Collect and deterministically sort every trusted-code site across all loaded modules of `p`.
pub(package) fn collect_package(p: &loader::Package) Vector<AuditEntry> {
    let n = p.modules.len();
    let mut out = Vector::<AuditEntry>::new();
    if p.jobs != 1 && n > 1 {
        let mut nw = if p.jobs == 0 {
            1usize
        } else {
            p.jobs as usize
        };
        if nw > n {
            nw = n;
        }
        if nw > 1 {
            let mut buckets = Vector::<Vector<AuditEntry>>::with_capacity(n);
            for _ in 0..n {
                buckets.push(Vector::<AuditEntry>::new());
            }
            let ctx = AuditParCtx { p: p, out: buckets.index_mut(0), next: atm::Atomic::<usize>::new(0), n: n };
            prt::set_stack_size(8usize << 20);
            prt::set_worker_count(nw);
            let wg = psy::WaitGroup::new();
            let ctx_addr = ((&ctx) as *const AuditParCtx) as usize;
            for _ in 1..nw {
                wg.add(1);
                let wgc = wg.clone();
                launch || {
                    audit_worker(ctx_addr as *const AuditParCtx);
                    wgc.done();
                };
            }
            audit_worker(&ctx);
            wg.wait_masked();
            let mut total: usize = 0;
            for mi in 0..n {
                total += buckets.at(mi).len();
            }
            out.reserve(total);
            for mi in 0..n {
                let b = buckets.index_mut(mi);
                let mut tmp = replace(b, Vector::<AuditEntry>::new());
                for k in 0..tmp.len() {
                    out.push(
                        replace(
                            tmp.index_mut(k),
                            AuditEntry {
                                file: String::new(),
                                line: 0,
                                col: 0,
                                offset: 0,
                                len: 0,
                                kind: "",
                                pkg: String::new(),
                                pkg_kind: 0,
                                detail: String::new(),
                                module_idx: 0,
                            },
                        ),
                    );
                }
            }
            out.sort_by(|a: &AuditEntry, b: &AuditEntry| entry_cmp(a, b));
            return out;
        }
    }
    for mi in 0..n {
        collect_module(p, mi, &mut out);
    }
    out.sort_by(|a: &AuditEntry, b: &AuditEntry| entry_cmp(a, b));
    return out;
}

fn push_json_escaped(out: &mut String, s: str) {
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
        } else if b < 0x20u8 {
            out.push_str("\\u00");
            const HEX: str = "0123456789abcdef";
            out.push_byte(HEX.byte_at((b >> 4) as usize));
            out.push_byte(HEX.byte_at((b & 0xfu8) as usize));
        } else {
            out.push_byte(b);
        }
    }
    out.push_byte(b'"');
}

/// Print the sorted audit report to stdout as text or JSON.
pub(package) fn print_report(entries: &Vector<AuditEntry>, include_std: bool, json: bool) {
    let mut n_proj: usize = 0;
    let mut n_vend: usize = 0;
    let mut n_std: usize = 0;
    let mut n_ffi: usize = 0;
    for i in 0..entries.len() {
        let e = entries.at(i);
        if e.pkg_kind == PKG_KIND_PROJECT {
            n_proj += 1;
        } else if e.pkg_kind == PKG_KIND_VENDOR {
            n_vend += 1;
        } else if e.pkg_kind == PKG_KIND_STD {
            n_std += 1;
        } else {
            n_ffi += 1;
        }
    }
    if json {
        let mut out = String::new();
        out.push_str("{\"schema_version\":1,\"include_std\":");
        out.push_str(
            if include_std {
                "true"
            } else {
                "false"
            },
        );
        out.push_str(",\"summary\":{\"project\":");
        out.push_u64(n_proj as u64);
        out.push_str(",\"vendor\":");
        out.push_u64(n_vend as u64);
        out.push_str(",\"std\":");
        out.push_u64(n_std as u64);
        out.push_str(",\"ffi\":");
        out.push_u64(n_ffi as u64);
        out.push_str("},\"entries\":[");
        let mut first = true;
        for i in 0..entries.len() {
            let e = entries.at(i);
            if !include_std && (e.pkg_kind == PKG_KIND_STD || e.pkg_kind == PKG_KIND_FFI) {
                continue;
            }
            if !first {
                out.push_byte(b',');
            }
            first = false;
            out.push_str("{\"file\":");
            push_json_escaped(&mut out, &e.file);
            out.push_str(",\"line\":");
            out.push_u64(e.line);
            out.push_str(",\"col\":");
            out.push_u64(e.col);
            out.push_str(",\"kind\":");
            push_json_escaped(&mut out, e.kind);
            out.push_str(",\"package\":");
            push_json_escaped(&mut out, &e.pkg);
            out.push_str(",\"detail\":");
            push_json_escaped(&mut out, &e.detail);
            out.push_byte(b'}');
        }
        out.push_str("]}\n");
        print("{}", out.as_str());
        return;
    }
    for i in 0..entries.len() {
        let e = entries.at(i);
        if !include_std && (e.pkg_kind == PKG_KIND_STD || e.pkg_kind == PKG_KIND_FFI) {
            continue;
        }
        if e.detail.len() != 0 {
            println("{}:{}:{} {} [{}] {}", e.file.as_str(), e.line, e.col, e.kind, e.pkg.as_str(), e.detail.as_str());
        } else {
            println("{}:{}:{} {} [{}]", e.file.as_str(), e.line, e.col, e.kind, e.pkg.as_str());
        }
    }
    if include_std {
        println("audit: {} project, {} vendor, {} std, {} ffi", n_proj, n_vend, n_std, n_ffi);
    } else {
        println(
            "audit: {} project, {} vendor ({} std, {} ffi omitted; pass --std to list)",
            n_proj,
            n_vend,
            n_std,
            n_ffi,
        );
    }
}

const fn list_has(v: &Vector<String>, s: str) bool {
    for i in 0..v.len() {
        if v.at(i).as_str() == s {
            return true;
        }
    }
    return false;
}

/// Enforce `no-trusted-code` package bans (`build.toml` + `--no-trusted-code=<pkg>`).
/// Returns true if no banned package contains trusted code; else emits diagnostics and marks `p.ok = false`.
pub(package) fn check_no_trusted_code(p: &mut loader::Package) bool {
    if p.no_trusted_code.len() == 0 {
        return true;
    }
    let ban_all_vendors = list_has(&p.no_trusted_code, "*");
    let ban_project = list_has(&p.no_trusted_code, "project");
    let mut ok = true;
    for mi in 0..p.modules.len() {
        let mpkg = p.modules[mi].pkg;
        let mut banned = false;
        let mut label = String::new();
        if mpkg >= loader::PKG_VENDOR {
            let vi = (mpkg - loader::PKG_VENDOR) as usize;
            if vi < p.vendors.len() {
                let vname = p.vendors.at(vi).as_str();
                if ban_all_vendors || list_has(&p.no_trusted_code, vname) {
                    banned = true;
                    label = String::from_str(vname);
                }
            }
        } else if mpkg == loader::PKG_PROJECT && ban_project {
            banned = true;
            label = String::from_str("project");
        }
        if !banned {
            continue;
        }
        let mut entries = Vector::<AuditEntry>::new();
        collect_module(p, mi, &mut entries);
        if entries.len() == 0 {
            continue;
        }
        ok = false;
        entries.sort_by(|a: &AuditEntry, b: &AuditEntry| entry_cmp(a, b));
        let mut errs = diag::Errors::new();
        for k in 0..entries.len() {
            let e = entries.at(k);
            let msg = if e.detail.len() != 0 {
                format(
                    "package '{}' forbids trusted code (`no-trusted-code`): {} ({})",
                    label.as_str(),
                    e.kind,
                    e.detail.as_str(),
                )
            } else {
                format("package '{}' forbids trusted code (`no-trusted-code`): {}", label.as_str(), e.kind)
            };
            errs.emit(dc::FORBIDDEN_TRUSTED_CODE, e.offset, e.len, msg);
        }
        errs.finalize(p.modules[mi].orig_source(), &p.modules[mi].file);
        errs.log();
    }
    if !ok {
        p.ok = false;
    }
    return ok;
}

const CAP_FS: u32 = 1u32 << 0;
const CAP_NET: u32 = 1u32 << 1;
const CAP_PROCESS: u32 = 1u32 << 2;
const CAP_ENV: u32 = 1u32 << 3;
const CAP_DYLIB: u32 = 1u32 << 4;
const CAP_VM: u32 = 1u32 << 5;
const CAP_SIGNAL: u32 = 1u32 << 6;
const CAP_NUMA: u32 = 1u32 << 7;
const CAP_PLATFORM: u32 = 1u32 << 8;
const CAP_FFI: u32 = 1u32 << 9;
const CAP_ALL: u32 = (1u32 << 10) - 1;

const fn cap_bit(name: str) u32 {
    if name == "fs" {
        return CAP_FS;
    }
    if name == "net" {
        return CAP_NET;
    }
    if name == "process" {
        return CAP_PROCESS;
    }
    if name == "env" {
        return CAP_ENV;
    }
    if name == "dylib" {
        return CAP_DYLIB;
    }
    if name == "vm" {
        return CAP_VM;
    }
    if name == "signal" {
        return CAP_SIGNAL;
    }
    if name == "numa" {
        return CAP_NUMA;
    }
    if name == "platform" {
        return CAP_PLATFORM;
    }
    if name == "ffi" {
        return CAP_FFI;
    }
    if name == "all" {
        return CAP_ALL;
    }
    return 0;
}

const fn cap_name(bit: u32) str<'static> {
    if bit == CAP_FS {
        return "fs";
    }
    if bit == CAP_NET {
        return "net";
    }
    if bit == CAP_PROCESS {
        return "process";
    }
    if bit == CAP_ENV {
        return "env";
    }
    if bit == CAP_DYLIB {
        return "dylib";
    }
    if bit == CAP_VM {
        return "vm";
    }
    if bit == CAP_SIGNAL {
        return "signal";
    }
    if bit == CAP_NUMA {
        return "numa";
    }
    if bit == CAP_PLATFORM {
        return "platform";
    }
    if bit == CAP_FFI {
        return "ffi";
    }
    return "unknown";
}

// Parse comma-separated capabilities from `list` into a `CAP_*` bitmask.
const fn parse_cap_list(list: str) u32 {
    let mut mask: u32 = 0;
    let mut start: usize = 0;
    for i in 0..list.len() + 1 {
        if i == list.len() || list.byte_at(i) == ',' as u8 {
            let mut a = start;
            let mut b = i;
            while a < b && list.byte_at(a) == ' ' as u8 {
                a = a + 1;
            }
            while b > a && list.byte_at(b - 1) == ' ' as u8 {
                b = b - 1;
            }
            if b > a {
                mask |= cap_bit(list.slice(a, b));
            }
            start = i + 1;
        }
    }
    return mask;
}

// Compute the forbidden capability mask for a module whose package label is `pkg_label` (`is_vendor`
// distinguishes vendor packages so `*` applies to all vendor packages without blocking the root project).
const fn forbid_mask_for(rules: &Vector<String>, pkg_label: str, is_vendor: bool) u32 {
    let mut mask: u32 = 0;
    for i in 0..rules.len() {
        let r = rules.at(i).as_str();
        let mut eq: usize = r.len();
        for k in 0..r.len() {
            if r.byte_at(k) == '=' as u8 {
                eq = k;
                break;
            }
        }
        if eq == 0 || eq >= r.len() {
            continue;
        }
        let target = r.slice(0, eq);
        let caps = r.slice(eq + 1, r.len());
        if target == pkg_label || is_vendor && target == "*" {
            mask |= parse_cap_list(caps);
        }
    }
    return mask;
}

fn import_path_string(a: &ast::Ast, src: str, id: ast::NodeId) String {
    let mut out = String::new();
    let imp = a.at_const(id).as_import();
    for i in 0..imp.path.len {
        let seg = a.list(imp.path)[i as usize];
        let sp = a.at_const(seg).span;
        if sp.end <= sp.start || sp.end as usize > src.len() {
            continue;
        }
        if i != 0 {
            out.push_str("::");
        }
        out.push_str(src.slice(sp.start as usize, sp.end as usize));
    }
    return out;
}

// Classify an import path into the capability bits it exercises.
const fn import_caps(p: &loader::Package, imp_path: str) u32 {
    let mut bits: u32 = 0;
    if imp_path == "std::fs" || imp_path.starts_with("std::fs::") || imp_path == "std::platform::fs" || imp_path == "std::platform::dircap" {
        bits |= CAP_FS;
    }
    if imp_path == "std::net" || imp_path.starts_with("std::net::") || imp_path == "std::platform::socket" {
        bits |= CAP_NET;
    }
    if imp_path == "std::platform::process" {
        bits |= CAP_PROCESS;
    }
    if imp_path == "std::platform::env" {
        bits |= CAP_ENV;
    }
    if imp_path == "std::platform::dylib" {
        bits |= CAP_DYLIB;
    }
    if imp_path == "std::platform::vm" {
        bits |= CAP_VM;
    }
    if imp_path == "std::platform::signal" {
        bits |= CAP_SIGNAL;
    }
    if imp_path == "std::numa" || imp_path.starts_with("std::numa::") || imp_path == "std::platform::numa" {
        bits |= CAP_NUMA;
    }
    if imp_path == "std::platform" || imp_path.starts_with("std::platform::") {
        bits |= CAP_PLATFORM;
    }
    // Check if the imported module lives in `PKG_FFI`.
    for mi in 0..p.modules.len() {
        if p.modules[mi].pkg == loader::PKG_FFI && p.modules[mi].path.as_str() == imp_path {
            bits |= CAP_FFI;
            break;
        }
    }
    return bits;
}

/// Enforce `forbid-capabilities` package rules (`build.toml` + `--forbid-capabilities=<pkg>=cap1,cap2`).
/// Returns true if no package imports or declares a forbidden capability; else emits diagnostics and marks `p.ok = false`.
pub(package) fn check_forbid_capabilities(p: &mut loader::Package) bool {
    if p.forbid_capabilities.len() == 0 {
        return true;
    }
    let mut ok = true;
    for mi in 0..p.modules.len() {
        let mpkg = p.modules[mi].pkg;
        let mut label = String::new();
        let mut is_vendor = false;
        if mpkg >= loader::PKG_VENDOR {
            let vi = (mpkg - loader::PKG_VENDOR) as usize;
            if vi < p.vendors.len() {
                label = p.vendors.at(vi).clone();
                is_vendor = true;
            }
        } else if mpkg == loader::PKG_PROJECT {
            label = String::from_str("project");
        } else {
            continue;
        }
        let mask = forbid_mask_for(&p.forbid_capabilities, &label, is_vendor);
        if mask == 0 {
            continue;
        }
        if !p.modules[mi].has_ast {
            continue;
        }
        let a = p.modules[mi].ast.get_ref();
        let src = p.modules[mi].orig_source();
        let mut errs = diag::Errors::new();
        let mut mod_bad = false;
        for ni in 0..a.nodes.len() {
            let id = ni as ast::NodeId;
            let n = a.at_const(id);
            if n.kind == ast::NodeKind::NODE_IMPORT {
                let ip = import_path_string(a, src, id);
                let hit = import_caps(p, &ip) & mask;
                if hit != 0 {
                    // Pick the most specific forbidden capability bit for the diagnostic message.
                    let mut chosen: u32 = 0;
                    for bi in 0..10u32 {
                        let b = 1u32 << bi;
                        if (hit & b) != 0 {
                            chosen = b;
                            break;
                        }
                    }
                    let slen = if n.span.end > n.span.start {
                        n.span.end - n.span.start
                    } else {
                        1
                    };
                    errs.emit(
                        dc::FORBIDDEN_CAPABILITY,
                        n.span.start,
                        slen,
                        format(
                            "package '{}' forbids capability '{}': import '{}'",
                            label.as_str(),
                            cap_name(chosen),
                            ip.as_str(),
                        ),
                    );
                    mod_bad = true;
                }
            } else if n.kind == ast::NodeKind::NODE_EXTERN_BLOCK && (mask & CAP_FFI) != 0 {
                let slen = if n.span.end > n.span.start {
                    n.span.end - n.span.start
                } else {
                    1
                };
                errs.emit(
                    dc::FORBIDDEN_CAPABILITY,
                    n.span.start,
                    slen,
                    format("package '{}' forbids capability 'ffi': extern block", label.as_str()),
                );
                mod_bad = true;
            }
        }
        if mod_bad {
            ok = false;
            errs.finalize(src, &p.modules[mi].file);
            errs.log();
        }
    }
    if !ok {
        p.ok = false;
    }
    return ok;
}
