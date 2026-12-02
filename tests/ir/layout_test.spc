// Layout-service cases: C data-model sizes, alignments, field offsets, and enum
// shapes computed from the target record: including the 4-byte-pointer target; with results read
// off probe-function parameter types.
import driver_shim as shim;
import module::loader as loader;
import ast::ast as *;
import resolver::resolver as res;
import typechecker::typechecker as tc;
import ir::interp as iri;
import ir::layout as lay;

fn t_resolve(p: &mut loader::Package, i: usize) bool {
    let pkg = p as *const loader::Package;
    let m = &mut p.modules[i];
    let src = m.source.as_str().ptr() as *const char;
    let len = m.source.len();
    let mut r = res::Resolver::new(
        unsafe &mut *(m.ast.get_mut() as *mut Ast),
        unsafe str::from_raw(src as *const u8, len),
        pkg,
    );
    r.resolve();
    let had = r.has_errors();
    if had {
        r.log_errors();
    }
    return !had;
}

fn t_typecheck(p: &mut loader::Package, i: usize) bool {
    let pkg = p as *mut loader::Package;
    let m = &mut p.modules[i];
    let src = m.source.as_str().ptr() as *const char;
    let len = m.source.len();
    let mut t = tc::TypeChecker::new(m.ast.get_mut(), unsafe str::from_raw(src as *const u8, len), pkg);
    t.check();
    let had = t.has_errors();
    if had {
        t.log_errors();
    }
    return !had;
}

fn typed_package(src: str) loader::Package {
    let mut p = loader::package_from_source(src, "std", unsafe shim::sc_host_platform());
    assert(p.ok, "snippet parses");
    let pkg = (&mut p) as *mut loader::Package;
    let mut cirv = iri::interp_new(pkg);
    p.cir = &mut cirv;
    let n = p.modules.len();
    let mut ok = true;
    for i in 0..n {
        ok = t_resolve(&mut p, i) && ok;
    }
    assert(ok, "snippet resolves");
    for i in 0..n {
        ok = t_typecheck(&mut p, i) && ok;
    }
    assert(ok, "snippet typechecks");
    p.cir = null;
    return p;
}

// The type of probe function `name`'s single parameter (the snippet is the last module).
fn probe_ty(p: &loader::Package, name: str, m_out: &mut ModuleId) TypeId {
    let u = p.modules.len() - 1;
    let a = unsafe &*p.module_ast_const(u as ModuleId);
    let src = p.modules.at(u).source.as_str();
    let items = a.at_const(a.root).as_data.program.items;
    for i in 0..items.len {
        let nid = unsafe a.list(items)[i as usize];
        if a.at_const(nid).kind != NodeKind::NODE_FUNCTION {
            continue;
        }
        let sp = a.at_const(a.ext(nid).function.name).as_data.name.text;
        if src.slice(sp.start as usize, sp.end as usize) != name {
            continue;
        }
        let ps = a.ext(nid).function.params;
        assert(ps.len == 1, "one probe parameter");
        *m_out = u as ModuleId;
        return a.type_of(unsafe a.list(ps)[0]);
    }
    assert(false, "probe found");
    return TYPE_NONE;
}

// The field decl named `fname` on the struct behind `(m, t)`.
fn field_decl(p: &loader::Package, m: ModuleId, t: TypeId, fname: str) NodeId {
    let a = unsafe &*p.module_ast_const(m);
    let y = *a.type_at(t);
    let mut dm = y.module;
    let mut dn = y.as_data.decl;
    if y.kind == TypeKind::TYPE_INSTANCE {
        let it = *a.instance(y.as_data.inst);
        dm = it.module;
        dn = it.decl;
    }
    let da = unsafe &*p.module_ast_const(dm);
    let src = p.modules.at(dm as usize).source.as_str();
    let ms = da.ext(dn).aggregate.members;
    for i in 0..ms.len {
        let fid = unsafe da.list(ms)[i as usize];
        if da.at_const(fid).kind != NodeKind::NODE_FIELD {
            continue;
        }
        let sp = da.at_const(da.at_const(fid).as_data.field.name).as_data.name.text;
        if src.slice(sp.start as usize, sp.end as usize) == fname {
            return fid;
        }
    }
    return NODE_NONE;
}

const PROBES: str = M"(struct S { pub a: i32, pub b: i64, pub c: u8 }
struct Nested { pub s: S, pub t: u16 }
union U { pub x: i64, pub y: [u8; 3] }
enum Plain { A, B, C }
enum Signed { Sm = -200, Sn }
enum Pay { N, W(i64, i32) }
struct Gen<T> { pub v: T, pub k: u8 }
@packed
struct Packed { pub a: u8, pub b: i64, pub c: u16 }
@align(32)
struct Over { pub a: i32 }
struct Z {}
@align(16)
struct Z16 {}
struct WithZ16 { pub z: Z16, pub x: u8 }
fn p_s(x: S) { let _ = x; }
fn p_n(x: Nested) { let _ = x; }
fn p_u(x: U) { let _ = x; }
fn p_plain(x: Plain) { let _ = x; }
fn p_signed(x: Signed) { let _ = x; }
fn p_pay(x: Pay) { let _ = x; }
fn p_gen(x: Gen<i64>) { let _ = x; }
fn p_arr(x: [i32; 3]) { let _ = x; }
fn p_iz(x: isize) { let _ = x; }
fn p_ref(x: &i64) { let _ = x; }
fn p_packed(x: Packed) { let _ = x; }
fn p_over(x: Over) { let _ = x; }
fn p_z(x: Z) { let _ = x; }
fn p_z16(x: Z16) { let _ = x; }
fn p_withz16(x: WithZ16) { let _ = x; }
fn p_opt_ref(x: Option<&i64>) { let _ = x; }
fn p_opt_bool(x: Option<bool>) { let _ = x; }
fn p_tup(x: (u8, i64, u16)) { let _ = x; }
fn p_i128(x: i128) { let _ = x; }
fn p_u128(x: u128) { let _ = x; }
fn p_slice(x: []i64) { let _ = x; }
fn main() i32 { return 0; }
)";

@test
fn target_layouts() {
    let mut p = typed_package(PROBES);
    let mut m: ModuleId = 0;
    {
        let mut svc = lay::Svc::new(&p);
        // S: the fields by alignment, largest first: i64 @0, i32 @8, u8 @12 -> 16/8.
        let ts = probe_ty(&p, "p_s", &mut m);
        let l = svc.layout(m, ts);
        assert(l.ok && l.size == 16 && l.align == 8, "struct orders by alignment and pads to the C rules");
        assert(svc.field_offset(m, ts, field_decl(&p, m, ts, "b")) == 0, "widest alignment first");
        assert(svc.field_offset(m, ts, field_decl(&p, m, ts, "a")) == 8, "next alignment after it");
        assert(svc.field_offset(m, ts, field_decl(&p, m, ts, "c")) == 12, "byte field last");
        // Nested: S @0 (16/8), u16 @16 -> 24/8.
        let tn = probe_ty(&p, "p_n", &mut m);
        let ln = svc.layout(m, tn);
        assert(ln.ok && ln.size == 24 && ln.align == 8, "nested aggregate accumulates");
        assert(svc.field_offset(m, tn, field_decl(&p, m, tn, "t")) == 16, "after the nested struct");
        // U: max(8, 3) -> 8/8.
        let tu = probe_ty(&p, "p_u", &mut m);
        let lu = svc.layout(m, tu);
        assert(lu.ok && lu.size == 8 && lu.align == 8, "union takes the widest member");
        assert(svc.field_offset(m, tu, field_decl(&p, m, tu, "y")) == 0, "union members at zero");
        // [i32; 3] -> 12/4.
        let ta = probe_ty(&p, "p_arr", &mut m);
        let la = svc.layout(m, ta);
        assert(la.ok && la.size == 12 && la.align == 4, "array multiplies the element");
        // &i64 -> pointer-sized.
        let tr = probe_ty(&p, "p_ref", &mut m);
        let lr = svc.layout(m, tr);
        assert(lr.ok && lr.size == 8 && lr.align == 8, "reference is a pointer");
        // Gen<i64>: v @0 (8), k @8.
        let tg = probe_ty(&p, "p_gen", &mut m);
        let lg = svc.layout(m, tg);
        assert(lg.ok && lg.size == 16 && lg.align == 8, "instance substitutes the argument");
        assert(svc.field_offset(m, tg, field_decl(&p, m, tg, "k")) == 8, "offset under substitution");

        // @packed keeps declared order with alignment 1: u8 @0, i64 @1, u16 @9 -> 11/1.
        let tpk = probe_ty(&p, "p_packed", &mut m);
        let lpk = svc.layout(m, tpk);
        assert(lpk.ok && lpk.size == 11 && lpk.align == 1, "@packed removes padding and aligns to 1");
        assert(svc.field_offset(m, tpk, field_decl(&p, m, tpk, "a")) == 0, "@packed field a at 0");
        assert(svc.field_offset(m, tpk, field_decl(&p, m, tpk, "b")) == 1, "@packed field b at 1");
        assert(svc.field_offset(m, tpk, field_decl(&p, m, tpk, "c")) == 9, "@packed field c at 9");

        // @align(32) rounds size and alignment up to 32.
        let tov = probe_ty(&p, "p_over", &mut m);
        let lov = svc.layout(m, tov);
        assert(lov.ok && lov.size == 32 && lov.align == 32, "@align(32) over-aligns and pads");

        // ZST and over-aligned ZST.
        let tz0 = probe_ty(&p, "p_z", &mut m);
        let lz0 = svc.layout(m, tz0);
        assert(lz0.ok && lz0.size == 0 && lz0.align == 1, "empty struct is 0/1");
        let tz16 = probe_ty(&p, "p_z16", &mut m);
        let lz16 = svc.layout(m, tz16);
        assert(lz16.ok && lz16.size == 0 && lz16.align == 16, "@align(16) ZST is 0/16");
        let twz = probe_ty(&p, "p_withz16", &mut m);
        let lwz = svc.layout(m, twz);
        assert(lwz.ok && lwz.size == 16 && lwz.align == 16, "over-aligned ZST field pads enclosing struct to 16/16");

        // Tuples and 128-bit integers.
        let ttup = probe_ty(&p, "p_tup", &mut m);
        let ltup = svc.layout(m, ttup);
        assert(ltup.ok && ltup.size == 16 && ltup.align == 8, "tuple (u8, i64, u16) packs by alignment to 16/8");
        let ti128 = probe_ty(&p, "p_i128", &mut m);
        let li128 = svc.layout(m, ti128);
        assert(li128.ok && li128.size == 16 && li128.align == 8, "i128 is 16/8");
        let tu128 = probe_ty(&p, "p_u128", &mut m);
        let lu128 = svc.layout(m, tu128);
        assert(lu128.ok && lu128.size == 16 && lu128.align == 8, "u128 is 16/8");
        let tsl = probe_ty(&p, "p_slice", &mut m);
        let lsl = svc.layout(m, tsl);
        assert(lsl.ok && lsl.size == 16 && lsl.align == 8, "slice is 2 pointers on 64-bit");

        // Enum shapes: plain, signed, tagged union, and niche-optimized Option.
        let tp = probe_ty(&p, "p_plain", &mut m);
        let lp = svc.layout(m, tp);
        assert(lp.ok && lp.size == 1 && lp.align == 1, "payload-less enum is the smallest integer of its discriminants");
        let tsg = probe_ty(&p, "p_signed", &mut m);
        let lsg = svc.layout(m, tsg);
        assert(
            lsg.ok && lsg.size == 2 && lsg.align == 2,
            "explicit negative discriminants: the signed integer that holds them",
        );
        // Pay: tag u32 @0, payload union {i64, i32} at 8 -> 24/8 with the variant struct padded.
        let ty = probe_ty(&p, "p_pay", &mut m);
        let el = svc.enum_layout(m, ty);
        assert(el.ok && !el.niche && el.payload_off == 8, "payload after the aligned tag");
        let ll = svc.layout(m, ty);
        assert(ll.ok && ll.size == 24 && ll.align == 8, "tagged union size");
        assert(ll.size == el.size && ll.align == el.align, "both views agree");

        let tor = probe_ty(&p, "p_opt_ref", &mut m);
        let eor = svc.enum_layout(m, tor);
        assert(
            eor.ok && eor.niche && eor.payload_off == 0 && eor.size == 8 && eor.align == 8,
            "Option<&i64> uses null niche",
        );
        let tob = probe_ty(&p, "p_opt_bool", &mut m);
        let eob = svc.enum_layout(m, tob);
        assert(
            eob.ok && eob.niche && eob.payload_off == 0 && eob.size == 1 && eob.align == 1,
            "Option<bool> uses bool niche",
        );
    }

    // 4-byte-pointer target (arch = 2): pointers, isize, slices, and Option<&i64> follow 4-byte pointers.
    p.arch = 2;
    let mut svc32 = lay::Svc::new(&p);
    let tz = probe_ty(&p, "p_iz", &mut m);
    let lz = svc32.layout(m, tz);
    assert(lz.ok && lz.size == 4 && lz.align == 4, "isize follows the target pointer");
    let tr32 = probe_ty(&p, "p_ref", &mut m);
    let lr32 = svc32.layout(m, tr32);
    assert(lr32.ok && lr32.size == 4 && lr32.align == 4, "references follow the target pointer");
    let tsl32 = probe_ty(&p, "p_slice", &mut m);
    let lsl32 = svc32.layout(m, tsl32);
    assert(lsl32.ok && lsl32.size == 8 && lsl32.align == 4, "slice is 2 4-byte words on 32-bit");
    let tor32 = probe_ty(&p, "p_opt_ref", &mut m);
    let eor32 = svc32.enum_layout(m, tor32);
    assert(eor32.ok && eor32.niche && eor32.size == 4 && eor32.align == 4, "Option<&i64> is 4/4 on 32-bit");
    assert(lay::target_for(2).ptr == 4 && lay::target_for(0).ptr == 8, "target records");
}
