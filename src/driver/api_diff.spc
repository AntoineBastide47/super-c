// Contract-aware public API snapshot extractor (`super-c api dump`) and semantic version
// differ (`super-c api diff`). Captures functions, methods, structs (`pub(read)` and
// external literal constructibility), enums, interfaces (`sealed`), aliases, constants,
// conformances, and `requires`/`ensures`/`invariant` clauses in sorted deterministic order.
import ast::ast as ast;
import module::loader as loader;
import std::parallel::atomics as atm;
import std::parallel::runtime as prt;
import std::parallel::sync as psy;
import std::platform::fs as pfs;

pub(package) const BUMP_NONE: u8 = 0;
pub(package) const BUMP_PATCH: u8 = 1;
pub(package) const BUMP_MINOR: u8 = 2;
pub(package) const BUMP_MAJOR: u8 = 3;

/// Normalized public function signature and contract clauses captured in an `ApiSnapshot`.
pub(package) struct ApiFn {
    pub(package) key: String,
    pub(package) is_unsafe: bool,
    pub(package) is_const: bool,
    pub(package) is_variadic: bool,
    pub(package) generics: String,
    pub(package) params: String,
    pub(package) returns: String,
    pub(package) requires: Vector<String>,
    pub(package) ensures: Vector<String>,
}

/// Normalized field entry within an `ApiStruct` snapshot.
pub(package) struct ApiField {
    pub(package) name: String,
    pub(package) vis: String,
    pub(package) ty: String,
}

/// Normalized public struct, union, or custom attribute declaration in an `ApiSnapshot`.
pub(package) struct ApiStruct {
    pub(package) key: String,
    pub(package) is_union: bool,
    pub(package) generics: String,
    pub(package) has_non_pub_fields: bool, // true if any field blocks external literal construction
    pub(package) fields: Vector<ApiField>,
    pub(package) invariants: Vector<String>,
    pub(package) is_attribute: bool,
    pub(package) attr_targets: u32,
    pub(package) attr_repeatable: bool,
}

/// Normalized enum variant name and canonical payload string in an `ApiEnum`.
pub(package) struct ApiVariant {
    pub(package) name: String,
    pub(package) payload: String,
}

/// Normalized public enum declaration in an `ApiSnapshot`.
pub(package) struct ApiEnum {
    pub(package) key: String,
    pub(package) generics: String,
    pub(package) variants: Vector<ApiVariant>,
}

/// Normalized interface method signature and default-implementation flag in an `ApiInterface`.
pub(package) struct ApiIfaceMethod {
    pub(package) name: String,
    pub(package) has_default: bool,
    pub(package) sig: String,
}

/// Normalized public interface declaration (bounds, sealed status, and methods) in an `ApiSnapshot`.
pub(package) struct ApiInterface {
    pub(package) key: String,
    pub(package) is_sealed: bool,
    pub(package) generics: String,
    pub(package) bounds: String,
    pub(package) methods: Vector<ApiIfaceMethod>,
}

/// Key-body pair used for public type aliases, constants, and interface conformances in an `ApiSnapshot`.
pub(package) struct ApiSimple {
    pub(package) key: String,
    pub(package) body: String,
}

/// Canonical public API inventory extracted from a project package for semver diffing and JSON serialization.
/// Vectors are sorted by `key` before serialization so snapshots are byte-deterministic.
pub(package) struct ApiSnapshot {
    pub(package) fns: Vector<ApiFn>,
    pub(package) structs: Vector<ApiStruct>,
    pub(package) enums: Vector<ApiEnum>,
    pub(package) ifaces: Vector<ApiInterface>,
    pub(package) aliases: Vector<ApiSimple>,
    pub(package) consts: Vector<ApiSimple>,
    pub(package) conformances: Vector<ApiSimple>,
}

/// Single API compatibility delta between two snapshots classified by `severity` (`BUMP_MINOR`/`BUMP_MAJOR`).
pub(package) struct ApiChange {
    pub(package) severity: u8,
    pub(package) category: String,
    pub(package) item: String,
    pub(package) detail: String,
}

/// Aggregated semver diff report produced by `diff_snapshots`.
pub(package) struct ApiDiffReport {
    pub(package) bump: u8, // maximum severity across all `changes`
    pub(package) major_count: usize,
    pub(package) minor_count: usize,
    pub(package) changes: Vector<ApiChange>,
}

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
        let b = src[i];
        let is_ws = b == b' ' || b == b'\t' || b == b'\n' || b == b'\r';
        if is_ws {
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
    while out.len() != 0 && out.as_str()[out.len() - 1] == b' ' {
        out.pop_byte();
    }
    return out;
}

fn node_text(a: &ast::Ast, src: str, id: ast::NodeId) String {
    if id == ast::NODE_NONE {
        return String::new();
    }
    let sp = a.at_const(id).span;
    return norm_span(src, sp.start, sp.end);
}

fn list_text(a: &ast::Ast, src: str, nl: ast::NodeList) String {
    let mut out = String::new();
    for i in 0..nl.len {
        if i != 0 {
            out.push_str(", ");
        }
        let nid = a.list(nl)[i as usize];
        let nt = node_text(a, src, nid);
        out.push_string(&nt);
    }
    return out;
}

fn qual_name(mod_path: str, name: str) String {
    if mod_path.len() == 0 {
        return String::from_str(name);
    }
    let mut out = String::from_str(mod_path);
    out.push_str("::");
    out.push_str(name);
    return out;
}

fn extract_contracts(a: &ast::Ast, src: str, owner: ast::NodeId, kind: u32) Vector<String> {
    let mut out = Vector::<String>::new();
    let (cs, ce) = a.contracts_of(owner);
    for ci in cs..ce {
        let c = a.contracts.at(ci as usize);
        if c.kind == kind && c.expr != ast::NODE_NONE {
            out.push(node_text(a, src, c.expr));
        }
    }
    return out;
}

fn extract_fn(a: &ast::Ast, src: str, id: ast::NodeId, key: String) ApiFn {
    let fd = a.ext(id).function;
    let mut params_str = String::new();
    for i in 0..fd.params.len {
        if i != 0 {
            params_str.push_str(", ");
        }
        let pid = a.list(fd.params)[i as usize];
        let pty = a.at_const(pid).as_data.parameter.ty;
        let pt = node_text(a, src, pty);
        params_str.push_string(&pt);
    }
    return ApiFn {
        key: key,
        is_unsafe: fd.is_unsafe(),
        is_const: fd.is_const(),
        is_variadic: fd.is_variadic(),
        generics: list_text(a, src, fd.generics),
        params: params_str,
        returns: list_text(a, src, fd.returns),
        requires: extract_contracts(a, src, id, ast::CT_REQUIRES),
        ensures: extract_contracts(a, src, id, ast::CT_ENSURES),
    };
}

fn fn_cmp(a: &ApiFn, b: &ApiFn) i32 {
    return a.key.cmp(&b.key);
}

fn struct_cmp(a: &ApiStruct, b: &ApiStruct) i32 {
    return a.key.cmp(&b.key);
}

fn enum_cmp(a: &ApiEnum, b: &ApiEnum) i32 {
    return a.key.cmp(&b.key);
}

fn iface_cmp(a: &ApiInterface, b: &ApiInterface) i32 {
    return a.key.cmp(&b.key);
}

fn simple_cmp(a: &ApiSimple, b: &ApiSimple) i32 {
    return a.key.cmp(&b.key);
}

fn empty_snapshot() ApiSnapshot {
    return ApiSnapshot {
        fns: Vector::<ApiFn>::new(),
        structs: Vector::<ApiStruct>::new(),
        enums: Vector::<ApiEnum>::new(),
        ifaces: Vector::<ApiInterface>::new(),
        aliases: Vector::<ApiSimple>::new(),
        consts: Vector::<ApiSimple>::new(),
        conformances: Vector::<ApiSimple>::new(),
    };
}

// Extract all `VIS_PUB` non-ghost declarations and public extend-block methods/conformances from
// project module `mi` into `snap`, qualifying names with the module path when `proj_mods > 1`.
fn extract_module(p: &loader::Package, mi: usize, proj_mods: usize, snap: &mut ApiSnapshot) {
    let m = p.modules.at(mi);
    if m.pkg != loader::PKG_PROJECT {
        return;
    }
    let a = m.ast.get_ref();
    let src = m.source.as_str();
    let mp = if proj_mods == 1 {
        ""
    } else {
        m.path.as_str()
    };
    if a.root == ast::NODE_NONE {
        return;
    }
    let decls = a.at_const(a.root).as_data.program.items;
    for di in 0..decls.len {
        let id = a.list(decls)[di as usize];
        let n = a.at_const(id);
        switch n.kind {
            ast::NodeKind::NODE_FUNCTION => {
                let fd = a.ext(id).function;
                if fd.vis == ast::VIS_PUB && !fd.is_ghost() {
                    let nm = node_text(a, src, fd.name);
                    snap.fns.push(extract_fn(a, src, id, qual_name(mp, &nm)));
                }
            },
            ast::NodeKind::NODE_STRUCT => {
                let agg = a.ext_agg(id);
                if agg.vis == ast::VIS_PUB {
                    let nm = node_text(a, src, agg.name);
                    let mut fields = Vector::<ApiField>::new();
                    let mut non_pub = false;
                    for fi in 0..agg.members.len {
                        let fid = a.list(agg.members)[fi as usize];
                        let fn2 = a.at_const(fid);
                        if fn2.kind != ast::NodeKind::NODE_FIELD {
                            continue;
                        }
                        let fd = fn2.as_data.field;
                        if fd.vis != ast::VIS_PUB {
                            non_pub = true;
                        }
                        if fd.vis == ast::VIS_PUB || fd.vis == ast::VIS_PUB_READ {
                            let vtxt = if fd.vis == ast::VIS_PUB {
                                "pub"
                            } else {
                                "pub(read)"
                            };
                            fields.push(
                                ApiField {
                                    name: node_text(a, src, fd.name),
                                    vis: String::from_str(vtxt),
                                    ty: node_text(a, src, fd.ty),
                                },
                            );
                        }
                    }
                    let attr_m = a.attr_of(id, ast::AttrKind::ATTR_ATTRIBUTE);
                    let is_attr = attr_m != null;
                    let attr_arg = if attr_m != null {
                        unsafe (*attr_m).arg
                    } else {
                        0u32
                    };
                    snap.structs.push(
                        ApiStruct {
                            key: qual_name(mp, &nm),
                            is_union: agg.is_union,
                            generics: list_text(a, src, agg.generics),
                            has_non_pub_fields: non_pub,
                            fields: fields,
                            invariants: extract_contracts(a, src, id, ast::CT_INVARIANT),
                            is_attribute: is_attr,
                            attr_targets: attr_arg & ast::ATTR_TGT_ALL,
                            attr_repeatable: (attr_arg & ast::ATTR_FLAG_REPEATABLE) != 0,
                        },
                    );
                }
            },
            ast::NodeKind::NODE_ENUM => {
                let agg = a.ext_agg(id);
                if agg.vis == ast::VIS_PUB {
                    let nm = node_text(a, src, agg.name);
                    let mut vars = Vector::<ApiVariant>::new();
                    for vi in 0..agg.members.len {
                        let vid = a.list(agg.members)[vi as usize];
                        let vn = a.at_const(vid);
                        if vn.kind != ast::NodeKind::NODE_VARIANT {
                            continue;
                        }
                        let vd = vn.as_variant();
                        vars.push(
                            ApiVariant { name: node_text(a, src, vd.name), payload: list_text(a, src, vd.payload) },
                        );
                    }
                    snap.enums.push(
                        ApiEnum { key: qual_name(mp, &nm), generics: list_text(a, src, agg.generics), variants: vars },
                    );
                }
            },
            ast::NodeKind::NODE_INTERFACE => {
                let itf = a.ext(id).interface_def;
                if itf.vis == ast::VIS_PUB {
                    let nm = node_text(a, src, itf.name);
                    let mut meths = Vector::<ApiIfaceMethod>::new();
                    for ii in 0..itf.items.len {
                        let iid = a.list(itf.items)[ii as usize];
                        let in2 = a.at_const(iid);
                        if in2.kind == ast::NodeKind::NODE_FUNCTION {
                            let fd = a.ext(iid).function;
                            let mn = node_text(a, src, fd.name);
                            let mut sig = String::new();
                            if fd.is_unsafe() {
                                sig.push_str("unsafe ");
                            }
                            sig.push_str("fn(");
                            for pi in 0..fd.params.len {
                                if pi != 0 {
                                    sig.push_str(", ");
                                }
                                let pid = a.list(fd.params)[pi as usize];
                                let pt = node_text(a, src, a.at_const(pid).as_data.parameter.ty);
                                sig.push_string(&pt);
                            }
                            sig.push_str(") ");
                            let rt = list_text(a, src, fd.returns);
                            sig.push_string(&rt);
                            meths.push(ApiIfaceMethod { name: mn, has_default: fd.body != ast::NODE_NONE, sig: sig });
                        }
                    }
                    snap.ifaces.push(
                        ApiInterface {
                            key: qual_name(mp, &nm),
                            is_sealed: itf.is_sealed != 0,
                            generics: list_text(a, src, itf.generics),
                            bounds: list_text(a, src, itf.bounds),
                            methods: meths,
                        },
                    );
                }
            },
            ast::NodeKind::NODE_TYPE_ALIAS => {
                let td = n.as_data.type_alias;
                if td.vis == ast::VIS_PUB {
                    let nm = node_text(a, src, td.name);
                    snap.aliases.push(ApiSimple { key: qual_name(mp, &nm), body: node_text(a, src, td.ty) });
                }
            },
            ast::NodeKind::NODE_CONST => {
                let cd = n.as_const_def();
                if cd.vis == ast::VIS_PUB {
                    let nm = node_text(a, src, cd.name);
                    let mut b = node_text(a, src, cd.ty);
                    if b.len() == 0 {
                        b = node_text(a, src, cd.value);
                    }
                    snap.consts.push(ApiSimple { key: qual_name(mp, &nm), body: b });
                }
            },
            ast::NodeKind::NODE_EXTEND => {
                let ed = a.ext_extend(id);
                let tgt = node_text(a, src, ed.target_type);
                if ed.interface_type != ast::NODE_NONE {
                    let it = node_text(a, src, ed.interface_type);
                    let mut ckey = qual_name(mp, &tgt);
                    ckey.push_str(" as ");
                    ckey.push_string(&it);
                    snap.conformances.push(
                        ApiSimple {
                            key: ckey,
                            body: String::from_str(
                                if ed.is_unsafe {
                                    "unsafe"
                                } else {
                                    "safe"
                                },
                            ),
                        },
                    );
                } else {
                    for ii in 0..ed.items.len {
                        let iid = a.list(ed.items)[ii as usize];
                        if a.at_const(iid).kind == ast::NodeKind::NODE_FUNCTION {
                            let fd = a.ext(iid).function;
                            if fd.vis == ast::VIS_PUB && !fd.is_ghost() {
                                let mn = node_text(a, src, fd.name);
                                let mut mk = qual_name(mp, &tgt);
                                mk.push_str("::");
                                mk.push_string(&mn);
                                snap.fns.push(extract_fn(a, src, iid, mk));
                            }
                        }
                    }
                }
            },
            _ => {},
        }
    }
}

// Parallel worker context for extracting per-module `ApiSnapshot` shards before deterministic merge.
struct ApiParCtx {
    p: *const loader::Package,
    mods: *const usize,
    n: usize,
    out: *mut ApiSnapshot,
    next: atm::Atomic<usize>,
}

fn api_extract_worker(ctx: *const ApiParCtx) {
    loop {
        let k = unsafe (*ctx).next.fetch_add(1, atm::MemoryOrder::Relaxed);
        if k >= unsafe (*ctx).n {
            return;
        }
        let p = unsafe &*(*ctx).p;
        let mi = unsafe *((*ctx).mods + k);
        let slot = unsafe &mut *((*ctx).out + k);
        extract_module(p, mi, unsafe (*ctx).n, slot);
    }
}

fn merge_snapshot(dst: &mut ApiSnapshot, src: &mut ApiSnapshot) {
    while let Some(x) = src.fns.pop() {
        dst.fns.push(x);
    }
    while let Some(x) = src.structs.pop() {
        dst.structs.push(x);
    }
    while let Some(x) = src.enums.pop() {
        dst.enums.push(x);
    }
    while let Some(x) = src.ifaces.pop() {
        dst.ifaces.push(x);
    }
    while let Some(x) = src.aliases.pop() {
        dst.aliases.push(x);
    }
    while let Some(x) = src.consts.pop() {
        dst.consts.push(x);
    }
    while let Some(x) = src.conformances.pop() {
        dst.conformances.push(x);
    }
}

/// Extract a deterministic sorted public API snapshot across all project modules in `p`.
pub(package) fn extract_package(p: &loader::Package) ApiSnapshot {
    let mut snap = empty_snapshot();
    let mut pmods = Vector::<usize>::new();
    for mi in 0..p.modules.len() {
        if p.modules.at(mi).pkg == loader::PKG_PROJECT {
            pmods.push(mi);
        }
    }
    let proj_mods = pmods.len();
    if p.jobs != 1 && proj_mods > 1 {
        let mut nw = if p.jobs == 0 {
            1usize
        } else {
            p.jobs as usize
        };
        if nw > proj_mods {
            nw = proj_mods;
        }
        if nw > 1 {
            let mut slots = Vector::<ApiSnapshot>::with_capacity(proj_mods);
            for _ in 0..proj_mods {
                slots.push(empty_snapshot());
            }
            let ctx = ApiParCtx {
                p: p,
                mods: pmods.as_ptr(),
                n: proj_mods,
                out: slots.index_mut(0),
                next: atm::Atomic::<usize>::new(0),
            };
            prt::set_stack_size(8usize << 20);
            prt::set_worker_count(nw);
            let wg = psy::WaitGroup::new();
            let ctx_addr = ((&ctx) as *const ApiParCtx) as usize;
            for _ in 1..nw {
                wg.add(1);
                let wgc = wg.clone();
                launch || {
                    api_extract_worker(ctx_addr as *const ApiParCtx);
                    wgc.done();
                };
            }
            api_extract_worker(&ctx);
            wg.wait_masked();
            for k in 0..proj_mods {
                merge_snapshot(&mut snap, slots.index_mut(k));
            }
            snap.fns.sort_by(fn_cmp);
            snap.structs.sort_by(struct_cmp);
            snap.enums.sort_by(enum_cmp);
            snap.ifaces.sort_by(iface_cmp);
            snap.aliases.sort_by(simple_cmp);
            snap.consts.sort_by(simple_cmp);
            snap.conformances.sort_by(simple_cmp);
            return snap;
        }
    }
    for k in 0..proj_mods {
        extract_module(p, pmods[k], proj_mods, &mut snap);
    }
    snap.fns.sort_by(fn_cmp);
    snap.structs.sort_by(struct_cmp);
    snap.enums.sort_by(enum_cmp);
    snap.ifaces.sort_by(iface_cmp);
    snap.aliases.sort_by(simple_cmp);
    snap.consts.sort_by(simple_cmp);
    snap.conformances.sort_by(simple_cmp);
    return snap;
}

fn push_jstr(out: &mut String, s: str) {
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
        } else {
            out.push_byte(b);
        }
    }
    out.push_byte(b'"');
}

fn push_str_vec(out: &mut String, v: &Vector<String>) {
    out.push_byte(b'[');
    for i in 0..v.len() {
        if i != 0 {
            out.push_byte(b',');
        }
        push_jstr(out, v.at(i).as_str());
    }
    out.push_byte(b']');
}

/// Serialize `snap` to a canonical JSON snapshot document.
pub(package) fn snapshot_to_json(snap: &ApiSnapshot) String {
    let mut out = String::new();
    out.push_str("{\"schema_version\":1,\"fns\":[");
    for i in 0..snap.fns.len() {
        if i != 0 {
            out.push_byte(b',');
        }
        let f = snap.fns.at(i);
        out.push_str("{\"key\":");
        push_jstr(&mut out, &f.key);
        out.push_str(",\"is_unsafe\":");
        out.push_str(
            if f.is_unsafe {
                "true"
            } else {
                "false"
            },
        );
        out.push_str(",\"is_const\":");
        out.push_str(
            if f.is_const {
                "true"
            } else {
                "false"
            },
        );
        out.push_str(",\"is_variadic\":");
        out.push_str(
            if f.is_variadic {
                "true"
            } else {
                "false"
            },
        );
        out.push_str(",\"generics\":");
        push_jstr(&mut out, &f.generics);
        out.push_str(",\"params\":");
        push_jstr(&mut out, &f.params);
        out.push_str(",\"returns\":");
        push_jstr(&mut out, &f.returns);
        out.push_str(",\"requires\":");
        push_str_vec(&mut out, &f.requires);
        out.push_str(",\"ensures\":");
        push_str_vec(&mut out, &f.ensures);
        out.push_byte(b'}');
    }
    out.push_str("],\"structs\":[");
    for i in 0..snap.structs.len() {
        if i != 0 {
            out.push_byte(b',');
        }
        let s = snap.structs.at(i);
        out.push_str("{\"key\":");
        push_jstr(&mut out, &s.key);
        out.push_str(",\"is_union\":");
        out.push_str(
            if s.is_union {
                "true"
            } else {
                "false"
            },
        );
        out.push_str(",\"generics\":");
        push_jstr(&mut out, &s.generics);
        out.push_str(",\"has_non_pub_fields\":");
        out.push_str(
            if s.has_non_pub_fields {
                "true"
            } else {
                "false"
            },
        );
        out.push_str(",\"fields\":[");
        for j in 0..s.fields.len() {
            if j != 0 {
                out.push_byte(b',');
            }
            let fl = s.fields.at(j);
            out.push_str("{\"name\":");
            push_jstr(&mut out, &fl.name);
            out.push_str(",\"vis\":");
            push_jstr(&mut out, &fl.vis);
            out.push_str(",\"ty\":");
            push_jstr(&mut out, &fl.ty);
            out.push_byte(b'}');
        }
        out.push_str("],\"invariants\":");
        push_str_vec(&mut out, &s.invariants);
        if s.is_attribute {
            out.push_str(",\"is_attribute\":true,\"attr_targets\":");
            out.push_u64(s.attr_targets);
            out.push_str(",\"attr_repeatable\":");
            out.push_str(
                if s.attr_repeatable {
                    "true"
                } else {
                    "false"
                },
            );
        }
        out.push_byte(b'}');
    }
    out.push_str("],\"enums\":[");
    for i in 0..snap.enums.len() {
        if i != 0 {
            out.push_byte(b',');
        }
        let e = snap.enums.at(i);
        out.push_str("{\"key\":");
        push_jstr(&mut out, &e.key);
        out.push_str(",\"generics\":");
        push_jstr(&mut out, &e.generics);
        out.push_str(",\"variants\":[");
        for j in 0..e.variants.len() {
            if j != 0 {
                out.push_byte(b',');
            }
            let v = e.variants.at(j);
            out.push_str("{\"name\":");
            push_jstr(&mut out, &v.name);
            out.push_str(",\"payload\":");
            push_jstr(&mut out, &v.payload);
            out.push_byte(b'}');
        }
        out.push_str("]}");
    }
    out.push_str("],\"ifaces\":[");
    for i in 0..snap.ifaces.len() {
        if i != 0 {
            out.push_byte(b',');
        }
        let it = snap.ifaces.at(i);
        out.push_str("{\"key\":");
        push_jstr(&mut out, &it.key);
        out.push_str(",\"is_sealed\":");
        out.push_str(
            if it.is_sealed {
                "true"
            } else {
                "false"
            },
        );
        out.push_str(",\"generics\":");
        push_jstr(&mut out, &it.generics);
        out.push_str(",\"bounds\":");
        push_jstr(&mut out, &it.bounds);
        out.push_str(",\"methods\":[");
        for j in 0..it.methods.len() {
            if j != 0 {
                out.push_byte(b',');
            }
            let m = it.methods.at(j);
            out.push_str("{\"name\":");
            push_jstr(&mut out, &m.name);
            out.push_str(",\"has_default\":");
            out.push_str(
                if m.has_default {
                    "true"
                } else {
                    "false"
                },
            );
            out.push_str(",\"sig\":");
            push_jstr(&mut out, &m.sig);
            out.push_byte(b'}');
        }
        out.push_str("]}");
    }
    out.push_str("],\"aliases\":[");
    push_simple_vec(&mut out, &snap.aliases);
    out.push_str("],\"consts\":[");
    push_simple_vec(&mut out, &snap.consts);
    out.push_str("],\"conformances\":[");
    push_simple_vec(&mut out, &snap.conformances);
    out.push_str("]}\n");
    return out;
}

fn push_simple_vec(out: &mut String, items: &Vector<ApiSimple>) {
    for i in 0..items.len() {
        if i != 0 {
            out.push_byte(b',');
        }
        out.push_str("{\"key\":");
        push_jstr(out, &items.at(i).key);
        out.push_str(",\"body\":");
        push_jstr(out, &items.at(i).body);
        out.push_byte(b'}');
    }
}

// Minimal recursive-descent JSON reader for deserializing saved `ApiSnapshot` files; sets `err` on syntax failure.
struct JParser<'a> {
    s: str<'a>,
    pos: usize,
    err: bool,
}

extend<'a> JParser<'a> {
    const fn skip_ws(self: &mut Self) {
        while self.pos < self.s.len() {
            let b = self.s[self.pos];
            if b == b' ' || b == b'\t' || b == b'\n' || b == b'\r' {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    const fn eat(self: &mut Self, ch: u8) bool {
        self.skip_ws();
        if self.pos < self.s.len() && self.s[self.pos] == ch {
            self.pos += 1;
            return true;
        }
        self.err = true;
        return false;
    }

    const fn peek(self: &mut Self) u8 {
        self.skip_ws();
        if self.pos < self.s.len() {
            return self.s[self.pos];
        }
        return 0;
    }

    fn parse_str(self: &mut Self) String {
        let mut out = String::new();
        if !self.eat(b'"') {
            return out;
        }
        while self.pos < self.s.len() {
            let b = self.s[self.pos];
            self.pos += 1;
            if b == b'"' {
                return out;
            }
            if b == b'\\' && self.pos < self.s.len() {
                let e = self.s[self.pos];
                self.pos += 1;
                if e == b'n' {
                    out.push_byte(b'\n');
                } else if e == b'r' {
                    out.push_byte(b'\r');
                } else if e == b't' {
                    out.push_byte(b'\t');
                } else {
                    out.push_byte(e);
                }
            } else {
                out.push_byte(b);
            }
        }
        self.err = true;
        return out;
    }

    const fn parse_bool(self: &mut Self) bool {
        self.skip_ws();
        if self.s[self.pos..].starts_with("true") {
            self.pos += 4;
            return true;
        }
        if self.s[self.pos..].starts_with("false") {
            self.pos += 5;
            return false;
        }
        self.err = true;
        return false;
    }

    const fn skip_num(self: &mut Self) {
        self.skip_ws();
        while self.pos < self.s.len() {
            let b = self.s[self.pos];
            if b >= b'0' && b <= b'9' || b == b'-' || b == b'.' {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    fn parse_str_vec(self: &mut Self) Vector<String> {
        let mut out = Vector::<String>::new();
        if !self.eat(b'[') {
            return out;
        }
        if self.peek() == b']' {
            self.pos += 1;
            return out;
        }
        loop {
            out.push(self.parse_str());
            if self.peek() == b',' {
                self.pos += 1;
            } else {
                let _ = self.eat(b']');
                break;
            }
        }
        return out;
    }

    fn expect_key(self: &mut Self, want: str) bool {
        let k = self.parse_str();
        if k.as_str() != want {
            self.err = true;
            return false;
        }
        return self.eat(b':');
    }

    fn parse_simple_vec(self: &mut Self) Vector<ApiSimple> {
        let mut out = Vector::<ApiSimple>::new();
        if !self.eat(b'[') {
            return out;
        }
        if self.peek() == b']' {
            self.pos += 1;
            return out;
        }
        loop {
            let _ = self.eat(b'{');
            let _ = self.expect_key("key");
            let k = self.parse_str();
            let _ = self.eat(b',');
            let _ = self.expect_key("body");
            let b = self.parse_str();
            let _ = self.eat(b'}');
            out.push(ApiSimple { key: k, body: b });
            if self.peek() == b',' {
                self.pos += 1;
            } else {
                let _ = self.eat(b']');
                break;
            }
        }
        return out;
    }
}

/// Parse a JSON API snapshot produced by `snapshot_to_json`; returns `None` on malformed input.
pub(package) fn snapshot_from_json(text: str) Option<ApiSnapshot> {
    let mut jp = JParser { s: text, pos: 0, err: false };
    let mut snap = ApiSnapshot {
        fns: Vector::<ApiFn>::new(),
        structs: Vector::<ApiStruct>::new(),
        enums: Vector::<ApiEnum>::new(),
        ifaces: Vector::<ApiInterface>::new(),
        aliases: Vector::<ApiSimple>::new(),
        consts: Vector::<ApiSimple>::new(),
        conformances: Vector::<ApiSimple>::new(),
    };
    let _ = jp.eat(b'{');
    let _ = jp.expect_key("schema_version");
    jp.skip_num();
    let _ = jp.eat(b',');
    let _ = jp.expect_key("fns");
    if jp.eat(b'[') && jp.peek() != b']' {
        loop {
            let _ = jp.eat(b'{');
            let _ = jp.expect_key("key");
            let key = jp.parse_str();
            let _ = jp.eat(b',');
            let _ = jp.expect_key("is_unsafe");
            let is_unsafe = jp.parse_bool();
            let _ = jp.eat(b',');
            let _ = jp.expect_key("is_const");
            let is_const = jp.parse_bool();
            let _ = jp.eat(b',');
            let _ = jp.expect_key("is_variadic");
            let is_variadic = jp.parse_bool();
            let _ = jp.eat(b',');
            let _ = jp.expect_key("generics");
            let generics = jp.parse_str();
            let _ = jp.eat(b',');
            let _ = jp.expect_key("params");
            let params = jp.parse_str();
            let _ = jp.eat(b',');
            let _ = jp.expect_key("returns");
            let returns = jp.parse_str();
            let _ = jp.eat(b',');
            let _ = jp.expect_key("requires");
            let requires = jp.parse_str_vec();
            let _ = jp.eat(b',');
            let _ = jp.expect_key("ensures");
            let ensures = jp.parse_str_vec();
            let _ = jp.eat(b'}');
            snap.fns.push(
                ApiFn {
                    key: key,
                    is_unsafe: is_unsafe,
                    is_const: is_const,
                    is_variadic: is_variadic,
                    generics: generics,
                    params: params,
                    returns: returns,
                    requires: requires,
                    ensures: ensures,
                },
            );
            if jp.peek() == b',' {
                jp.pos += 1;
            } else {
                let _ = jp.eat(b']');
                break;
            }
        }
    } else if !jp.err {
        jp.pos += 1;
    }
    let _ = jp.eat(b',');
    let _ = jp.expect_key("structs");
    if jp.eat(b'[') && jp.peek() != b']' {
        loop {
            let _ = jp.eat(b'{');
            let _ = jp.expect_key("key");
            let key = jp.parse_str();
            let _ = jp.eat(b',');
            let _ = jp.expect_key("is_union");
            let is_union = jp.parse_bool();
            let _ = jp.eat(b',');
            let _ = jp.expect_key("generics");
            let generics = jp.parse_str();
            let _ = jp.eat(b',');
            let _ = jp.expect_key("has_non_pub_fields");
            let non_pub = jp.parse_bool();
            let _ = jp.eat(b',');
            let _ = jp.expect_key("fields");
            let mut fields = Vector::<ApiField>::new();
            if jp.eat(b'[') && jp.peek() != b']' {
                loop {
                    let _ = jp.eat(b'{');
                    let _ = jp.expect_key("name");
                    let fnm = jp.parse_str();
                    let _ = jp.eat(b',');
                    let _ = jp.expect_key("vis");
                    let fvis = jp.parse_str();
                    let _ = jp.eat(b',');
                    let _ = jp.expect_key("ty");
                    let fty = jp.parse_str();
                    let _ = jp.eat(b'}');
                    fields.push(ApiField { name: fnm, vis: fvis, ty: fty });
                    if jp.peek() == b',' {
                        jp.pos += 1;
                    } else {
                        let _ = jp.eat(b']');
                        break;
                    }
                }
            } else if !jp.err {
                jp.pos += 1;
            }
            let _ = jp.eat(b',');
            let _ = jp.expect_key("invariants");
            let invs = jp.parse_str_vec();
            let mut is_attr = false;
            let mut attr_targets: u32 = 0;
            let mut attr_rep = false;
            if jp.peek() == b',' {
                jp.pos += 1;
                let _ = jp.expect_key("is_attribute");
                is_attr = jp.parse_bool();
                if jp.peek() == b',' {
                    jp.pos += 1;
                    let _ = jp.expect_key("attr_targets");
                    jp.skip_ws();
                    while jp.pos < jp.s.len() && jp.s[jp.pos] >= b'0' && jp.s[jp.pos] <= b'9' {
                        attr_targets = attr_targets * 10 + (jp.s[jp.pos] - b'0') as u32;
                        jp.pos += 1;
                    }
                }
                if jp.peek() == b',' {
                    jp.pos += 1;
                    let _ = jp.expect_key("attr_repeatable");
                    attr_rep = jp.parse_bool();
                }
            }
            let _ = jp.eat(b'}');
            snap.structs.push(
                ApiStruct {
                    key: key,
                    is_union: is_union,
                    generics: generics,
                    has_non_pub_fields: non_pub,
                    fields: fields,
                    invariants: invs,
                    is_attribute: is_attr,
                    attr_targets: attr_targets,
                    attr_repeatable: attr_rep,
                },
            );
            if jp.peek() == b',' {
                jp.pos += 1;
            } else {
                let _ = jp.eat(b']');
                break;
            }
        }
    } else if !jp.err {
        jp.pos += 1;
    }
    let _ = jp.eat(b',');
    let _ = jp.expect_key("enums");
    if jp.eat(b'[') && jp.peek() != b']' {
        loop {
            let _ = jp.eat(b'{');
            let _ = jp.expect_key("key");
            let key = jp.parse_str();
            let _ = jp.eat(b',');
            let _ = jp.expect_key("generics");
            let generics = jp.parse_str();
            let _ = jp.eat(b',');
            let _ = jp.expect_key("variants");
            let mut vars = Vector::<ApiVariant>::new();
            if jp.eat(b'[') && jp.peek() != b']' {
                loop {
                    let _ = jp.eat(b'{');
                    let _ = jp.expect_key("name");
                    let vn = jp.parse_str();
                    let _ = jp.eat(b',');
                    let _ = jp.expect_key("payload");
                    let vp = jp.parse_str();
                    let _ = jp.eat(b'}');
                    vars.push(ApiVariant { name: vn, payload: vp });
                    if jp.peek() == b',' {
                        jp.pos += 1;
                    } else {
                        let _ = jp.eat(b']');
                        break;
                    }
                }
            } else if !jp.err {
                jp.pos += 1;
            }
            let _ = jp.eat(b'}');
            snap.enums.push(ApiEnum { key: key, generics: generics, variants: vars });
            if jp.peek() == b',' {
                jp.pos += 1;
            } else {
                let _ = jp.eat(b']');
                break;
            }
        }
    } else if !jp.err {
        jp.pos += 1;
    }
    let _ = jp.eat(b',');
    let _ = jp.expect_key("ifaces");
    if jp.eat(b'[') && jp.peek() != b']' {
        loop {
            let _ = jp.eat(b'{');
            let _ = jp.expect_key("key");
            let key = jp.parse_str();
            let _ = jp.eat(b',');
            let _ = jp.expect_key("is_sealed");
            let is_sealed = jp.parse_bool();
            let _ = jp.eat(b',');
            let _ = jp.expect_key("generics");
            let generics = jp.parse_str();
            let _ = jp.eat(b',');
            let _ = jp.expect_key("bounds");
            let bounds = jp.parse_str();
            let _ = jp.eat(b',');
            let _ = jp.expect_key("methods");
            let mut meths = Vector::<ApiIfaceMethod>::new();
            if jp.eat(b'[') && jp.peek() != b']' {
                loop {
                    let _ = jp.eat(b'{');
                    let _ = jp.expect_key("name");
                    let mn = jp.parse_str();
                    let _ = jp.eat(b',');
                    let _ = jp.expect_key("has_default");
                    let hd = jp.parse_bool();
                    let _ = jp.eat(b',');
                    let _ = jp.expect_key("sig");
                    let sg = jp.parse_str();
                    let _ = jp.eat(b'}');
                    meths.push(ApiIfaceMethod { name: mn, has_default: hd, sig: sg });
                    if jp.peek() == b',' {
                        jp.pos += 1;
                    } else {
                        let _ = jp.eat(b']');
                        break;
                    }
                }
            } else if !jp.err {
                jp.pos += 1;
            }
            let _ = jp.eat(b'}');
            snap.ifaces.push(
                ApiInterface { key: key, is_sealed: is_sealed, generics: generics, bounds: bounds, methods: meths },
            );
            if jp.peek() == b',' {
                jp.pos += 1;
            } else {
                let _ = jp.eat(b']');
                break;
            }
        }
    } else if !jp.err {
        jp.pos += 1;
    }
    let _ = jp.eat(b',');
    let _ = jp.expect_key("aliases");
    snap.aliases = jp.parse_simple_vec();
    let _ = jp.eat(b',');
    let _ = jp.expect_key("consts");
    snap.consts = jp.parse_simple_vec();
    let _ = jp.eat(b',');
    let _ = jp.expect_key("conformances");
    snap.conformances = jp.parse_simple_vec();
    let _ = jp.eat(b'}');
    if jp.err {
        return None;
    }
    return Some(snap);
}

fn add_change(rep: &mut ApiDiffReport, sev: u8, cat: str, item: str, detail: String) {
    if sev > rep.bump {
        rep.bump = sev;
    }
    if sev == BUMP_MAJOR {
        rep.major_count += 1;
    } else if sev == BUMP_MINOR {
        rep.minor_count += 1;
    }
    rep.changes.push(
        ApiChange { severity: sev, category: String::from_str(cat), item: String::from_str(item), detail: detail },
    );
}

const fn str_vec_contains(v: &Vector<String>, needle: str) bool {
    for i in 0..v.len() {
        if v.at(i).as_str() == needle {
            return true;
        }
    }
    return false;
}

/// Diff `old` against `new` and compute the required semver bump (`BUMP_NONE`..`BUMP_MAJOR`).
/// Adding `requires` or removing `ensures` is `BUMP_MAJOR`; weakening `requires` or adding `ensures` is `BUMP_MINOR`.
pub(package) fn diff_snapshots(old: &ApiSnapshot, new: &ApiSnapshot) ApiDiffReport {
    let mut rep = ApiDiffReport { bump: BUMP_NONE, major_count: 0, minor_count: 0, changes: Vector::<ApiChange>::new() };

    // Compare public functions (signatures, unsafe/const qualifiers, and requires/ensures contracts).
    for i in 0..old.fns.len() {
        let of = old.fns.at(i);
        let mut found: i64 = -1;
        for j in 0..new.fns.len() {
            if new.fns.at(j).key.as_str() == of.key.as_str() {
                found = j as i64;
                break;
            }
        }
        if found < 0 {
            add_change(&mut rep, BUMP_MAJOR, "fn", &of.key, String::from_str("public function removed"));
            continue;
        }
        let nf = new.fns.at(found as usize);
        if of.generics.as_str() != nf.generics.as_str() || of.params.as_str() != nf.params.as_str() || of.returns.as_str() != nf.returns.as_str() || of.is_variadic != nf.is_variadic {
            add_change(
                &mut rep,
                BUMP_MAJOR,
                "fn",
                &of.key,
                format(
                    "signature changed: ({}) -> {} became ({}) -> {}",
                    &of.params,
                    &of.returns,
                    &nf.params,
                    &nf.returns,
                ),
            );
        }
        if !of.is_unsafe && nf.is_unsafe {
            add_change(&mut rep, BUMP_MAJOR, "fn", &of.key, String::from_str("function became unsafe"));
        } else if of.is_unsafe && !nf.is_unsafe {
            add_change(&mut rep, BUMP_MINOR, "fn", &of.key, String::from_str("function is no longer unsafe"));
        }
        if of.is_const && !nf.is_const {
            add_change(&mut rep, BUMP_MAJOR, "fn", &of.key, String::from_str("const qualifier removed"));
        } else if !of.is_const && nf.is_const {
            add_change(&mut rep, BUMP_MINOR, "fn", &of.key, String::from_str("function became const"));
        }
        for r in 0..nf.requires.len() {
            let clause = nf.requires.at(r).as_str();
            if !str_vec_contains(&of.requires, clause) {
                add_change(
                    &mut rep,
                    BUMP_MAJOR,
                    "contract",
                    &of.key,
                    format("precondition added or strengthened: requires {}", clause),
                );
            }
        }
        for r in 0..of.requires.len() {
            let clause = of.requires.at(r).as_str();
            if !str_vec_contains(&nf.requires, clause) {
                add_change(
                    &mut rep,
                    BUMP_MINOR,
                    "contract",
                    &of.key,
                    format("precondition removed: requires {}", clause),
                );
            }
        }
        for e in 0..of.ensures.len() {
            let clause = of.ensures.at(e).as_str();
            if !str_vec_contains(&nf.ensures, clause) {
                add_change(
                    &mut rep,
                    BUMP_MAJOR,
                    "contract",
                    &of.key,
                    format("postcondition removed or weakened: ensures {}", clause),
                );
            }
        }
        for e in 0..nf.ensures.len() {
            let clause = nf.ensures.at(e).as_str();
            if !str_vec_contains(&of.ensures, clause) {
                add_change(&mut rep, BUMP_MINOR, "contract", &of.key, format("postcondition added: ensures {}", clause));
            }
        }
    }
    for j in 0..new.fns.len() {
        let nf = new.fns.at(j);
        let mut existed = false;
        for i in 0..old.fns.len() {
            if old.fns.at(i).key.as_str() == nf.key.as_str() {
                existed = true;
                break;
            }
        }
        if !existed {
            add_change(&mut rep, BUMP_MINOR, "fn", &nf.key, String::from_str("public function added"));
        }
    }

    for i in 0..old.structs.len() {
        let os = old.structs.at(i);
        let mut found: i64 = -1;
        for j in 0..new.structs.len() {
            if new.structs.at(j).key.as_str() == os.key.as_str() {
                found = j as i64;
                break;
            }
        }
        if found < 0 {
            add_change(&mut rep, BUMP_MAJOR, "struct", &os.key, String::from_str("public struct removed"));
            continue;
        }
        let ns = new.structs.at(found as usize);
        if os.is_union != ns.is_union || os.generics.as_str() != ns.generics.as_str() {
            add_change(&mut rep, BUMP_MAJOR, "struct", &os.key, String::from_str("struct kind or generics changed"));
        }
        if !os.has_non_pub_fields && ns.has_non_pub_fields {
            add_change(
                &mut rep,
                BUMP_MAJOR,
                "struct",
                &os.key,
                String::from_str("struct gained a non-pub or pub(read) field (breaks external literal construction)"),
            );
        }
        if os.is_attribute && !ns.is_attribute {
            add_change(&mut rep, BUMP_MAJOR, "attribute", &os.key, String::from_str("@attribute marker removed"));
        } else if !os.is_attribute && ns.is_attribute {
            add_change(&mut rep, BUMP_MINOR, "attribute", &os.key, String::from_str("@attribute marker added"));
        } else if os.is_attribute && ns.is_attribute {
            if (os.attr_targets & ~ns.attr_targets) != 0 {
                add_change(&mut rep, BUMP_MAJOR, "attribute", &os.key, String::from_str("@attribute targets narrowed"));
            } else if (ns.attr_targets & ~os.attr_targets) != 0 {
                add_change(&mut rep, BUMP_MINOR, "attribute", &os.key, String::from_str("@attribute targets widened"));
            }
            if os.attr_repeatable && !ns.attr_repeatable {
                add_change(
                    &mut rep,
                    BUMP_MAJOR,
                    "attribute",
                    &os.key,
                    String::from_str("@attribute repeatable narrowed from true to false"),
                );
            } else if !os.attr_repeatable && ns.attr_repeatable {
                add_change(
                    &mut rep,
                    BUMP_MINOR,
                    "attribute",
                    &os.key,
                    String::from_str("@attribute repeatable widened from false to true"),
                );
            }
        }
        for fi in 0..os.fields.len() {
            let ofl = os.fields.at(fi);
            let mut ffound: i64 = -1;
            for fj in 0..ns.fields.len() {
                if ns.fields.at(fj).name.as_str() == ofl.name.as_str() {
                    ffound = fj as i64;
                    break;
                }
            }
            if ffound < 0 {
                add_change(
                    &mut rep,
                    BUMP_MAJOR,
                    "field",
                    &os.key,
                    format("field '{}' removed or made private", &ofl.name),
                );
                continue;
            }
            let nfl = ns.fields.at(ffound as usize);
            if ofl.ty.as_str() != nfl.ty.as_str() {
                add_change(
                    &mut rep,
                    BUMP_MAJOR,
                    "field",
                    &os.key,
                    format("field '{}' type changed from '{}' to '{}'", &ofl.name, &ofl.ty, &nfl.ty),
                );
            }
            if ofl.vis.as_str() == "pub" && nfl.vis.as_str() == "pub(read)" {
                add_change(
                    &mut rep,
                    BUMP_MAJOR,
                    "field",
                    &os.key,
                    format("field '{}' narrowed from pub to pub(read)", &ofl.name),
                );
            } else if ofl.vis.as_str() == "pub(read)" && nfl.vis.as_str() == "pub" {
                add_change(
                    &mut rep,
                    BUMP_MINOR,
                    "field",
                    &os.key,
                    format("field '{}' widened from pub(read) to pub", &ofl.name),
                );
            }
        }
        for fj in 0..ns.fields.len() {
            let nfl = ns.fields.at(fj);
            let mut existed = false;
            for fi in 0..os.fields.len() {
                if os.fields.at(fi).name.as_str() == nfl.name.as_str() {
                    existed = true;
                    break;
                }
            }
            if !existed {
                let sev = if !os.has_non_pub_fields {
                    BUMP_MAJOR
                } else {
                    BUMP_MINOR
                };
                add_change(&mut rep, sev, "field", &os.key, format("field '{}' ({}) added", &nfl.name, &nfl.vis));
            }
        }
        for inv in 0..ns.invariants.len() {
            let c = ns.invariants.at(inv).as_str();
            if !str_vec_contains(&os.invariants, c) {
                add_change(
                    &mut rep,
                    BUMP_MAJOR,
                    "contract",
                    &os.key,
                    format("struct invariant added or changed: {}", c),
                );
            }
        }
    }
    for j in 0..new.structs.len() {
        let ns = new.structs.at(j);
        let mut existed = false;
        for i in 0..old.structs.len() {
            if old.structs.at(i).key.as_str() == ns.key.as_str() {
                existed = true;
                break;
            }
        }
        if !existed {
            add_change(&mut rep, BUMP_MINOR, "struct", &ns.key, String::from_str("public struct added"));
        }
    }

    for i in 0..old.enums.len() {
        let oe = old.enums.at(i);
        let mut found: i64 = -1;
        for j in 0..new.enums.len() {
            if new.enums.at(j).key.as_str() == oe.key.as_str() {
                found = j as i64;
                break;
            }
        }
        if found < 0 {
            add_change(&mut rep, BUMP_MAJOR, "enum", &oe.key, String::from_str("public enum removed"));
            continue;
        }
        let ne = new.enums.at(found as usize);
        if oe.generics.as_str() != ne.generics.as_str() {
            add_change(&mut rep, BUMP_MAJOR, "enum", &oe.key, String::from_str("enum generics changed"));
        }
        for vi in 0..oe.variants.len() {
            let ov = oe.variants.at(vi);
            let mut vf: i64 = -1;
            for vj in 0..ne.variants.len() {
                if ne.variants.at(vj).name.as_str() == ov.name.as_str() {
                    vf = vj as i64;
                    break;
                }
            }
            if vf < 0 {
                add_change(&mut rep, BUMP_MAJOR, "variant", &oe.key, format("variant '{}' removed", &ov.name));
            } else if ne.variants.at(vf as usize).payload.as_str() != ov.payload.as_str() {
                add_change(&mut rep, BUMP_MAJOR, "variant", &oe.key, format("variant '{}' payload changed", &ov.name));
            }
        }
        for vj in 0..ne.variants.len() {
            let nv = ne.variants.at(vj);
            let mut existed = false;
            for vi in 0..oe.variants.len() {
                if oe.variants.at(vi).name.as_str() == nv.name.as_str() {
                    existed = true;
                    break;
                }
            }
            if !existed {
                add_change(
                    &mut rep,
                    BUMP_MAJOR,
                    "variant",
                    &oe.key,
                    format("variant '{}' added (breaks exhaustive switch)", &nv.name),
                );
            }
        }
    }
    for j in 0..new.enums.len() {
        let ne = new.enums.at(j);
        let mut existed = false;
        for i in 0..old.enums.len() {
            if old.enums.at(i).key.as_str() == ne.key.as_str() {
                existed = true;
                break;
            }
        }
        if !existed {
            add_change(&mut rep, BUMP_MINOR, "enum", &ne.key, String::from_str("public enum added"));
        }
    }

    for i in 0..old.ifaces.len() {
        let oi = old.ifaces.at(i);
        let mut found: i64 = -1;
        for j in 0..new.ifaces.len() {
            if new.ifaces.at(j).key.as_str() == oi.key.as_str() {
                found = j as i64;
                break;
            }
        }
        if found < 0 {
            add_change(&mut rep, BUMP_MAJOR, "interface", &oi.key, String::from_str("public interface removed"));
            continue;
        }
        let ni = new.ifaces.at(found as usize);
        if !oi.is_sealed && ni.is_sealed {
            add_change(&mut rep, BUMP_MAJOR, "interface", &oi.key, String::from_str("interface became sealed"));
        } else if oi.is_sealed && !ni.is_sealed {
            add_change(&mut rep, BUMP_MINOR, "interface", &oi.key, String::from_str("interface is no longer sealed"));
        }
        if oi.generics.as_str() != ni.generics.as_str() || oi.bounds.as_str() != ni.bounds.as_str() {
            add_change(
                &mut rep,
                BUMP_MAJOR,
                "interface",
                &oi.key,
                String::from_str("interface generics or bounds changed"),
            );
        }
        for mi in 0..oi.methods.len() {
            let om = oi.methods.at(mi);
            let mut mf: i64 = -1;
            for mj in 0..ni.methods.len() {
                if ni.methods.at(mj).name.as_str() == om.name.as_str() {
                    mf = mj as i64;
                    break;
                }
            }
            if mf < 0 {
                add_change(&mut rep, BUMP_MAJOR, "interface", &oi.key, format("method '{}' removed", &om.name));
            } else {
                let nm = ni.methods.at(mf as usize);
                if om.sig.as_str() != nm.sig.as_str() {
                    add_change(
                        &mut rep,
                        BUMP_MAJOR,
                        "interface",
                        &oi.key,
                        format("method '{}' signature changed", &om.name),
                    );
                }
                if om.has_default && !nm.has_default && !oi.is_sealed {
                    add_change(
                        &mut rep,
                        BUMP_MAJOR,
                        "interface",
                        &oi.key,
                        format("method '{}' default body removed", &om.name),
                    );
                }
            }
        }
        for mj in 0..ni.methods.len() {
            let nm = ni.methods.at(mj);
            let mut existed = false;
            for mi in 0..oi.methods.len() {
                if oi.methods.at(mi).name.as_str() == nm.name.as_str() {
                    existed = true;
                    break;
                }
            }
            if !existed {
                let sev = if !nm.has_default && !oi.is_sealed {
                    BUMP_MAJOR
                } else {
                    BUMP_MINOR
                };
                add_change(&mut rep, sev, "interface", &oi.key, format("method '{}' added", &nm.name));
            }
        }
    }
    for j in 0..new.ifaces.len() {
        let ni = new.ifaces.at(j);
        let mut existed = false;
        for i in 0..old.ifaces.len() {
            if old.ifaces.at(i).key.as_str() == ni.key.as_str() {
                existed = true;
                break;
            }
        }
        if !existed {
            add_change(&mut rep, BUMP_MINOR, "interface", &ni.key, String::from_str("public interface added"));
        }
    }

    diff_simple_list(&mut rep, &old.aliases, &new.aliases, "type");
    diff_simple_list(&mut rep, &old.consts, &new.consts, "const");
    diff_simple_list(&mut rep, &old.conformances, &new.conformances, "conformance");

    return rep;
}

fn diff_simple_list(rep: &mut ApiDiffReport, old: &Vector<ApiSimple>, new: &Vector<ApiSimple>, cat: str) {
    for i in 0..old.len() {
        let o = old.at(i);
        let mut found: i64 = -1;
        for j in 0..new.len() {
            if new.at(j).key.as_str() == o.key.as_str() {
                found = j as i64;
                break;
            }
        }
        if found < 0 {
            add_change(rep, BUMP_MAJOR, cat, &o.key, format("public {} removed", cat));
        } else if new.at(found as usize).body.as_str() != o.body.as_str() {
            add_change(rep, BUMP_MAJOR, cat, &o.key, format("public {} changed", cat));
        }
    }
    for j in 0..new.len() {
        let n = new.at(j);
        let mut existed = false;
        for i in 0..old.len() {
            if old.at(i).key.as_str() == n.key.as_str() {
                existed = true;
                break;
            }
        }
        if !existed {
            add_change(rep, BUMP_MINOR, cat, &n.key, format("public {} added", cat));
        }
    }
}

pub(package) const fn bump_name(b: u8) str<'static> {
    return if b == BUMP_MAJOR {
        "major"
    } else if b == BUMP_MINOR {
        "minor"
    } else if b == BUMP_PATCH {
        "patch"
    } else {
        "none"
    };
}

pub(package) fn print_diff(rep: &ApiDiffReport, json: bool) {
    if json {
        let mut out = String::new();
        out.push_str("{\"schema_version\":1,\"required_bump\":");
        push_jstr(&mut out, bump_name(rep.bump));
        out.push_str(",\"major_count\":");
        out.push_u64(rep.major_count as u64);
        out.push_str(",\"minor_count\":");
        out.push_u64(rep.minor_count as u64);
        out.push_str(",\"changes\":[");
        for i in 0..rep.changes.len() {
            if i != 0 {
                out.push_byte(b',');
            }
            let c = rep.changes.at(i);
            out.push_str("{\"severity\":");
            push_jstr(&mut out, bump_name(c.severity));
            out.push_str(",\"category\":");
            push_jstr(&mut out, &c.category);
            out.push_str(",\"item\":");
            push_jstr(&mut out, &c.item);
            out.push_str(",\"detail\":");
            push_jstr(&mut out, &c.detail);
            out.push_byte(b'}');
        }
        out.push_str("]}");
        println("{}", out.as_str());
        return;
    }
    println("api diff: required bump = {} ({} major, {} minor)", bump_name(rep.bump), rep.major_count, rep.minor_count);
    for i in 0..rep.changes.len() {
        let c = rep.changes.at(i);
        let tag = if c.severity == BUMP_MAJOR {
            "MAJOR"
        } else {
            "MINOR"
        };
        println("  [{}] {} {}: {}", tag, c.category.as_str(), c.item.as_str(), c.detail.as_str());
    }
}

pub(package) fn read_text_file(path: str) Option<String> {
    let opts = pfs::OpenOptions {
        read: true,
        write: false,
        append: false,
        truncate: false,
        create: false,
        create_new: false,
        mode: 0,
    };
    return switch pfs::open(path, opts) {
        Ok(mut f) => {
            let mut txt = String::new();
            let mut buf = Vector::<u8>::with_capacity(4096);
            buf.resize_default(4096);
            loop {
                switch f.read(&mut buf) {
                    Ok(n) => {
                        if n == 0 {
                            break;
                        }
                        txt.push_bytes(buf.as_slice()[0..n]);
                    },
                    Err(_) => {
                        return None;
                    },
                }
            }
            Some(txt)
        },
        Err(_) => None,
    };
}

pub(package) fn write_text_file(path: str, content: str) bool {
    let opts = pfs::OpenOptions {
        read: false,
        write: true,
        append: false,
        truncate: true,
        create: true,
        create_new: false,
        mode: 0o644,
    };
    return switch pfs::open(path, opts) {
        Ok(mut f) => f.write_all(ast::str_bytes(content)).is_ok() && f.close().is_ok(),
        Err(_) => false,
    };
}
