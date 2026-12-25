// AST-driven TypeScript declaration emitter (`--emit-dts[=PATH]`) for Wasm exports.
// Reads typechecked user modules and `ir::layout::Svc` to emit exact wasm32 Basic C ABI TypeScript
// signatures (`number`, `bigint`, `void`, `sret: number`, plus JSDoc Super-C source signatures),
// sorted deterministically by export name. Never mutates IR, LIR, or emitted bytes.
import ast::ast as *;
import ir::layout as lay;
import module::loader as loader;
import std::platform::fs as fs;

// How one Super-C type crosses the wasm32 Basic C ABI boundary.
const PASS_SKIP: u8 = 0; // void or zero-sized aggregate
const PASS_NUMBER: u8 = 1; // i32, f32, f64, pointers, small integers/bool/char/C-enums
const PASS_BIGINT: u8 = 2; // i64, u64, 64-bit enums
const PASS_I128: u8 = 3; // i128/u128: two i64 params (`lo: bigint, hi: bigint`), sret return
const PASS_REF: u8 = 4; // aggregate passed by pointer (param) or prepended sret pointer (return)
const PASS_NEVER: u8 = 5; // `!` (never) return

struct DtsParam {
    name: String,
    pass: u8,
}

struct DtsFn {
    export_name: String,
    src_sig: String,
    params: Vector<DtsParam>,
    ret_pass: u8,
    variadic: bool,
}

/// Default `.d.ts` output path beside binary/module `bin` (replacing `.wasm` when present).
pub(package) fn default_path(bin: str) String {
    if bin.len() == 0 {
        return String::from_str("a.out.d.ts");
    }
    let stem = if bin.ends_with(".wasm") {
        bin.slice(0, bin.len() - 5)
    } else {
        bin
    };
    let mut out = String::from_str(stem);
    out.push_str(".d.ts");
    return out;
}

// Normalize source slice `src[start..end]` by collapsing runs of whitespace to single spaces.
fn norm_span(src: str, start: u32, end: u32) String {
    let mut out = String::new();
    let s = start as usize;
    let e = if end as usize > src.len() {
        src.len()
    } else {
        end as usize
    };
    if s >= e {
        return out;
    }
    let mut i = s;
    let mut prev_ws = true;
    while i < e {
        let b = src.byte_at(i);
        let ws = b == b' ' || b == b'\t' || b == b'\n' || b == b'\r';
        if ws {
            if !prev_ws {
                out.push_byte(b' ');
                prev_ws = true;
            }
        } else {
            out.push_byte(b);
            prev_ws = false;
        }
        i += 1;
    }
    while out.len() != 0 && out.as_str().byte_at(out.len() - 1) == b' ' {
        out.pop_byte();
    }
    return out;
}

fn node_text(a: &Ast, src: str, id: NodeId) String {
    if id == NODE_NONE {
        return String::new();
    }
    let sp = a.at_const(id).span;
    return norm_span(src, sp.start, sp.end);
}

// Escape TypeScript reserved parameter identifiers by appending `_`.
fn ts_ident(raw: str, idx: usize) String {
    if raw.len() == 0 || raw == "_" {
        return format("arg{}", idx);
    }
    let reserved: []str = [
        "break",
        "case",
        "catch",
        "class",
        "const",
        "continue",
        "debugger",
        "default",
        "delete",
        "do",
        "else",
        "enum",
        "export",
        "extends",
        "false",
        "finally",
        "for",
        "function",
        "if",
        "import",
        "in",
        "instanceof",
        "interface",
        "let",
        "new",
        "null",
        "package",
        "private",
        "protected",
        "public",
        "return",
        "static",
        "super",
        "switch",
        "this",
        "throw",
        "true",
        "try",
        "type",
        "typeof",
        "var",
        "void",
        "while",
        "with",
        "yield",
    ];
    let mut out = String::from_str(raw);
    for i in 0..reserved.len() {
        if raw == reserved[i] {
            out.push_byte(b'_');
            break;
        }
    }
    return out;
}

// Whether `name` is a valid JS/TS identifier that needs no quotes as a property name.
const fn is_js_ident(s: str) bool {
    if s.len() == 0 {
        return false;
    }
    for i in 0..s.len() {
        let c = s.byte_at(i);
        let alpha = c >= b'a' && c <= b'z' || c >= b'A' && c <= b'Z' || c == b'_' || c == b'$';
        let digit = c >= b'0' && c <= b'9';
        if i == 0 && !alpha || i > 0 && !alpha && !digit {
            return false;
        }
    }
    return true;
}

// Classify checked type `tid` in module `m` according to `target::wasmabi` Basic C ABI.
fn classify_ty(p: &loader::Package, lsvc: &mut lay::Svc, m: ModuleId, tid: TypeId, depth: i32) u8 {
    if tid == TYPE_NONE || tid == TYPE_ERROR || depth > 16 {
        return PASS_REF;
    }
    let a = p.module_ast_const(m);
    let ty = a.type_at(tid);
    if ty.kind == TypeKind::TYPE_BUILTIN {
        let bt = ty.builtin();
        return switch bt {
            BT_VOID => PASS_SKIP,
            BT_I64 | BT_U64 => PASS_BIGINT,
            BT_C32 | BT_C64 => PASS_REF,
            _ => PASS_NUMBER,
        };
    }
    if ty.kind == TypeKind::TYPE_POINTER || ty.kind == TypeKind::TYPE_REFERENCE || ty.kind == TypeKind::TYPE_FUNCTION {
        return PASS_NUMBER;
    }
    if ty.kind == TypeKind::TYPE_NEVER {
        return PASS_NEVER;
    }
    if ty.kind == TypeKind::TYPE_ENUM {
        let dm = ty.module;
        let dn = ty.as_data.decl;
        let bi = lay::bare_int(p, dm, dn);
        if bi != 0 {
            let bytes = bi & ~ENUM_INT_SIGNED;
            return if bytes == 8 {
                PASS_BIGINT
            } else {
                PASS_NUMBER
            };
        }
        let tl = lsvc.layout(m, tid);
        if tl.ok && tl.size == 0 {
            return PASS_SKIP;
        }
        return PASS_REF;
    }
    if ty.kind == TypeKind::TYPE_STRUCT {
        let dm = ty.module;
        let dn = ty.as_data.decl;
        let dmod = p.modules.at(dm as usize);
        let da = p.module_ast_const(dm);
        let agg = da.ext_agg(dn);
        if dmod.pkg == loader::PKG_STD && agg.name != NODE_NONE {
            let sp = da.at_const(agg.name).as_data.name.text;
            let nm = dmod.source.as_str().slice(sp.start as usize, sp.end as usize);
            if nm == "i128" || nm == "u128" {
                return PASS_I128;
            }
        }
        let tl = lsvc.layout(m, tid);
        if tl.ok && tl.size == 0 {
            return PASS_SKIP;
        }
        if !agg.is_union && tl.ok {
            let mut ms = Vector::<lay::MemberAt>::new();
            if lsvc.struct_members(m, tid, &mut ms) && ms.len() == 1 && ms[0].off == 0 && ms[0].size == tl.size {
                let fnode = da.list(agg.members)[ms[0].pos as usize];
                let fty = da.type_of(da.at_const(fnode).as_data.field.ty);
                let sub = classify_ty(p, lsvc, dm, fty, depth + 1);
                if sub == PASS_NUMBER || sub == PASS_BIGINT || sub == PASS_I128 {
                    return sub;
                }
            }
        }
        return PASS_REF;
    }
    let tl = lsvc.layout(m, tid);
    if tl.ok && tl.size == 0 {
        return PASS_SKIP;
    }
    return PASS_REF;
}

fn push_escaped_jsdoc(out: &mut String, s: str) {
    for i in 0..s.len() {
        let b = s.byte_at(i);
        if b == b'*' && i + 1 < s.len() && s.byte_at(i + 1) == b'/' {
            out.push_str("*\\");
        } else {
            out.push_byte(b);
        }
    }
}

/// Emit TypeScript `.d.ts` declarations for the Wasm exports of package `p` to `path` (`"-"` writes to
/// stdout). Returns false on write error.
pub(package) fn write(p: &loader::Package, path: str) bool {
    let mut lsvc = lay::Svc::new(p);
    let mut fns = Vector::<DtsFn>::new();
    let mut seen = Set::<String>::new();
    let mut has_main = false;
    let mut has_init_export = false;
    for mi in 0..p.modules.len() {
        let md = p.modules.at(mi);
        if !md.has_ast || md.prelude || md.pkg != loader::PKG_PROJECT {
            continue;
        }
        let m = mi as ModuleId;
        let a = p.module_ast_const(m);
        let src = md.source.as_str();
        let its = a.at_const(a.root).as_data.program.items;
        for ii in 0..its.len {
            let nid = a.list(its)[ii as usize];
            if a.at_const(nid).kind != NodeKind::NODE_FUNCTION {
                continue;
            }
            let fd = a.ext(nid).function;
            if fd.generics.len != 0 || fd.is_extern() || fd.is_ghost() || fd.body == NODE_NONE {
                continue;
            }
            if p.is_entry(m, nid) {
                has_main = true;
            }
            let mut ename = String::new();
            if let Some(at) = a.attr_ref(nid, AttrKind::ATTR_EXPORT) {
                if at.str_span.end > at.str_span.start {
                    ename.push_str(src.slice(at.str_span.start as usize, at.str_span.end as usize));
                }
            } else {
                if p.lib_build && !p.lib_exports_c && p.is_root_module(m) && vis_exported(fd.vis) && fd.name != NODE_NONE {
                    let nsp = a.at_const(fd.name).as_data.name.text;
                    ename.push_str(src.slice(nsp.start as usize, nsp.end as usize));
                }
            }
            if ename.len() == 0 || seen.contains(&ename) {
                continue;
            }
            if ename.as_str() == "_initialize" {
                has_init_export = true;
            }
            seen.insert(ename.clone());
            let mut params = Vector::<DtsParam>::with_capacity(fd.params.len as usize);
            let mut src_sig = String::from_str("fn ");
            src_sig.push_string(&ename);
            src_sig.push_byte(b'(');
            for pi in 0..fd.params.len {
                let pid = a.list(fd.params)[pi as usize];
                let pd = unsafe a.at_const(pid).as_data.parameter;
                let pname = if pd.name != NODE_NONE {
                    let psp = a.at_const(pd.name).as_data.name.text;
                    src.slice(psp.start as usize, psp.end as usize)
                } else {
                    ""
                };
                let sty = node_text(a, src, pd.ty);
                if pi != 0 {
                    src_sig.push_str(", ");
                }
                if pname.len() != 0 {
                    src_sig.push_str(pname);
                    src_sig.push_str(": ");
                }
                src_sig.push_string(&sty);
                let pass = classify_ty(p, &mut lsvc, m, a.type_of(pd.ty), 0);
                params.push(DtsParam { name: ts_ident(pname, pi as usize), pass: pass });
            }
            if fd.is_variadic() {
                if fd.params.len != 0 {
                    src_sig.push_str(", ");
                }
                src_sig.push_str("...");
            }
            src_sig.push_byte(b')');
            let mut ret_pass = PASS_SKIP;
            if fd.returns.len == 1 {
                let rid = a.list(fd.returns)[0];
                let ret_ty = node_text(a, src, rid);
                src_sig.push_byte(b' ');
                src_sig.push_string(&ret_ty);
                ret_pass = classify_ty(p, &mut lsvc, m, a.type_of(rid), 0);
            } else if fd.returns.len > 1 {
                src_sig.push_str(" (");
                for ri in 0..fd.returns.len {
                    if ri != 0 {
                        src_sig.push_str(", ");
                    }
                    let rt = node_text(a, src, a.list(fd.returns)[ri as usize]);
                    src_sig.push_string(&rt);
                }
                src_sig.push_byte(b')');
                ret_pass = PASS_REF;
            }
            fns.push(
                DtsFn {
                    export_name: ename,
                    src_sig: src_sig,
                    params: params,
                    ret_pass: ret_pass,
                    variadic: fd.is_variadic(),
                },
            );
        }
    }
    fns.sort_by(|a: &DtsFn, b: &DtsFn| a.export_name.cmp(&b.export_name));
    let mut out = String::from_str("// Generated by super-c (--emit-dts). Do not edit.\n\n");
    out.push_str("export interface WasmExports extends WebAssembly.Exports {\n");
    out.push_str("  readonly memory: WebAssembly.Memory;\n");
    if !p.lib_build && has_main {
        out.push_str("  _start(): void;\n");
    } else if p.lib_build && !has_init_export {
        out.push_str("  _initialize?(): void;\n");
    }
    for i in 0..fns.len() {
        let f = fns.at(i);
        out.push_str("  /** Super-C: `");
        push_escaped_jsdoc(&mut out, &f.src_sig);
        out.push_str("` */\n  ");
        if is_js_ident(&f.export_name) {
            out.push_string(&f.export_name);
        } else {
            out.push_byte(b'"');
            out.push_string(&f.export_name);
            out.push_byte(b'"');
        }
        out.push_byte(b'(');
        let mut first = true;
        if f.ret_pass == PASS_REF || f.ret_pass == PASS_I128 {
            out.push_str("sret: number");
            first = false;
        }
        for pi in 0..f.params.len() {
            let pr = f.params.at(pi);
            if pr.pass == PASS_SKIP {
                continue;
            }
            if !first {
                out.push_str(", ");
            }
            first = false;
            if pr.pass == PASS_I128 {
                out.format_into("{}_lo: bigint, {}_hi: bigint", pr.name.as_str(), pr.name.as_str());
            } else if pr.pass == PASS_BIGINT {
                out.format_into("{}: bigint", pr.name.as_str());
            } else {
                out.format_into("{}: number", pr.name.as_str());
            }
        }
        if f.variadic {
            if !first {
                out.push_str(", ");
            }
            out.push_str("varargs: number");
        }
        out.push_str("): ");
        if f.ret_pass == PASS_BIGINT {
            out.push_str("bigint;\n");
        } else if f.ret_pass == PASS_NUMBER {
            out.push_str("number;\n");
        } else if f.ret_pass == PASS_NEVER {
            out.push_str("never;\n");
        } else {
            out.push_str("void;\n");
        }
    }
    out.push_str("}\n\nexport type WasmInstance = WebAssembly.Instance & {\n  readonly exports: WasmExports;\n};\n");
    if path == "-" {
        print("{}", out.as_str());
        return true;
    }
    let bytes = unsafe Slice::<u8> { ptr: out.as_str().ptr(), len: out.len() };
    let ok = switch fs::open(path, fs::OpenOptions { write: true, create: true, truncate: true, mode: 0o644 }) {
        Ok(mut f) => f.write_all(bytes).is_ok() && f.close().is_ok(),
        Err(_) => false,
    };
    if !ok {
        eprintln("error: cannot write TypeScript declarations '{}'", path);
        return false;
    }
    return true;
}
