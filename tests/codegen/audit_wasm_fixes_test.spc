// Targeted regression tests for Wasm32 codegen, wasmobj target_features/exports, and Wasm linker fixes.
import lir::ir as *;
import lir::parse as lparse;
import lir::verify as verify;
import target::native as nat;
import target::table as tgt;
import target::wasm as tw;
import target::wasmobj as wo;
import codegen::obj as ob;
import link::wasm as lwasm;
import link::util as lu;
import module::loader;
import std::platform::fs;
import std::platform::process;
import tests::cli_harness as cli;

fn wasm_object_of(text: str, relaxed: bool, obj: &mut Vector<u8>, err: &mut String) bool {
    let q = lparse::parse(text, err);
    if q.is_none() {
        return false;
    }
    let mut p = q.unwrap();
    let os = tgt::axis_index("wasm", false);
    let isa = tgt::axis_index("wasm32", true);
    p.tail = true;
    p.cpu.vec_bits = tgt::isa(isa).vector_bits;
    p.cpu.relaxed = relaxed;
    p.arg_copy = if tgt::callconv_of(os, isa).arg_copy != 0 {
        tgt::callconv_of(os, isa).arg_copy
    } else {
        tgt::isa(isa).arg_copy
    };
    let mut v = verify::Verifier::new();
    for i in 0..p.syms.len() {
        let s = p.syms[i];
        if s.def != NONE && s.kind == SK_FUNC && !v.check(&p, p.spell(s.name), &p.bodies[s.def as usize]) {
            err.push_string(&v.err);
            return false;
        }
    }
    if !nat::prepare(&mut p, os, isa, err) {
        return false;
    }
    let mut fs_ = Vector::<u32>::new();
    let mut ds = Vector::<u32>::new();
    for i in 0..p.syms.len() {
        let s = p.syms[i];
        if s.def != NONE {
            if s.kind == SK_FUNC {
                fs_.push(i as u32);
            } else {
                ds.push(i as u32);
            }
        }
    }
    return nat::object(&p, os, isa, fs_[0..fs_.len()], ds[0..ds.len()], "", obj, err);
}

const fn contains_bytes(hay: Slice<u8>, needle: Slice<u8>) bool {
    if needle.len() == 0 {
        return true;
    }
    if hay.len() < needle.len() {
        return false;
    }
    for i in 0..=hay.len() - needle.len() {
        let mut ok = true;
        for j in 0..needle.len() {
            if hay[i + j] != needle[j] {
                ok = false;
                break;
            }
        }
        if ok {
            return true;
        }
    }
    return false;
}

const fn contains_str(hay: Slice<u8>, needle: str) bool {
    if needle.len() == 0 {
        return true;
    }
    if hay.len() < needle.len() {
        return false;
    }
    for i in 0..=hay.len() - needle.len() {
        let mut ok = true;
        for j in 0..needle.len() {
            if hay[i + j] != needle.byte_at(j) {
                ok = false;
                break;
            }
        }
        if ok {
            return true;
        }
    }
    return false;
}

const fn find_section(wasm: Slice<u8>, want_id: u8) Option<(usize, usize)> {
    if wasm.len() < 8 {
        return None;
    }
    let mut i: usize = 8;
    while i < wasm.len() {
        let id = wasm[i];
        i += 1;
        let mut sz: usize = 0;
        let mut sh: usize = 0;
        while i < wasm.len() {
            let b = wasm[i];
            i += 1;
            sz |= (b & 0x7F) as usize << sh;
            if (b & 0x80) == 0 {
                break;
            }
            sh += 7;
        }
        if i + sz > wasm.len() {
            return None;
        }
        if id == want_id {
            return Some((i, i + sz));
        }
        i += sz;
    }
    return None;
}

@test
fn wasm_bswap_ptr_uses_i32_ops() {
    let lir = M"(lir ptr 4
sym @f fn global used
fn @f
  sig (ptr) -> ptr
b0(v0: ptr):
  v1 = bswap.ptr v0
  ret v1
)";
    let mut obj = Vector::<u8>::new();
    let mut err = String::new();
    assert(wasm_object_of(lir, false, &mut obj, &mut err), err.as_str());
    let sec = find_section(&obj, 10).unwrap();
    let code = &obj[sec.0..sec.1];
    let i32_rotr: [u8; 1] = [tw::I32_ROTR];
    let i64_rotl: [u8; 1] = [tw::I64_ROTL];
    let i64_rotr: [u8; 1] = [0x8Au8];
    assert(contains_bytes(code, i32_rotr[0..1]), "bswap.ptr emits 32-bit i32.rotr");
    assert(!contains_bytes(code, i64_rotl[0..1]), "bswap.ptr must not emit i64.rotl");
    assert(!contains_bytes(code, i64_rotr[0..1]), "bswap.ptr must not emit i64.rotr");
}

@test
fn wasm_aload_uses_natural_alignment_not_memory_order() {
    let lir = M"(lir ptr 4
sym @al32 fn global used
sym @al64 fn global used
fn @al32
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = aload.i32 v0 acquire
  ret v1
fn @al64
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = aload.i64 v0 relaxed
  ret v1
)";
    let mut obj = Vector::<u8>::new();
    let mut err = String::new();
    assert(wasm_object_of(lir, false, &mut obj, &mut err), err.as_str());
    let sec = find_section(&obj, 10).unwrap();
    let code = &obj[sec.0..sec.1];
    let load32_align2: [u8; 3] = [tw::I32_LOAD, 2, 0];
    let load64_align3: [u8; 3] = [tw::I64_LOAD, 3, 0];
    assert(contains_bytes(code, load32_align2[0..3]), "aload.i32 emits p2align=2");
    assert(contains_bytes(code, load64_align3[0..3]), "aload.i64 emits p2align=3");
}

@test
fn wasm_early_moves_respects_folded_edge_arg_read() {
    let lir = M"(lir ptr 4
sym @repro_early fn global used
fn @repro_early
  sig (i32, i32) -> i32
b0(v0: i32, v1: i32):
  v2 = iconst.i8 90
  v3 = trunc.i8 v1
  v4 = xor.i8 v3, v2
  v5 = zext.i32 v4
  v6 = iconst.i32 100
  v7 = iconst.i32 101
  v8 = icmp.eq v0, v6
  br v8, b3(v6), b1
b1:
  v9 = iconst.i32 99
  v10 = icmp.ne v0, v7
  br v10, b3(v9), b2(v5)
b2(v11: i32): unlikely
  v12 = add.i32 v11, v0
  ret v12
b3(v13: i32):
  ret v13
)";
    let mut obj = Vector::<u8>::new();
    let mut err = String::new();
    assert(wasm_object_of(lir, false, &mut obj, &mut err), err.as_str());
    let sec = find_section(&obj, 10).unwrap();
    let code = &obj[sec.0..sec.1];
    // Before the fix, `local.set 1` for the constant 99 clobbered `v1` (local 1) before `v4 = xor(v1, 90)`.
    // Check that `i32.const 99; local.set 1` does not appear before `i32.const 90; i32.xor`.
    let set_99_l1: [u8; 4] = [tw::I32_CONST, 0xE3, 0x00, tw::LOCAL_SET];
    let xor_90: [u8; 3] = [tw::I32_CONST, 0xDA, 0x00];
    let mut pos_99: usize = code.len();
    let mut pos_90: usize = code.len();
    for i in 0..code.len() {
        if pos_99 == code.len() && i + 5 <= code.len() && contains_bytes(code[i..i + 4], set_99_l1[0..4]) && code[i + 4] == 1 {
            pos_99 = i;
        }
        if pos_90 == code.len() && i + 3 <= code.len() && contains_bytes(code[i..i + 3], xor_90[0..3]) {
            pos_90 = i;
        }
    }
    assert(pos_90 < code.len(), "xor 90 present");
    assert(pos_99 > pos_90, "edge move to local 1 must not clobber folded xor(local 1, 90)");
}

@test
fn wasm_target_features_include_nontrapping_and_relaxed_simd() {
    let lir_sat = M"(lir ptr 4
sym @sat fn global used
fn @sat
  sig (f32) -> i32
b0(v0: f32):
  v1 = fptosi.i32 v0
  ret v1
)";
    let mut obj = Vector::<u8>::new();
    let mut err = String::new();
    assert(wasm_object_of(lir_sat, false, &mut obj, &mut err), err.as_str());
    assert(contains_str(&obj, "nontrapping-fptoint"), "trunc_sat emits +nontrapping-fptoint");
    assert(!contains_str(&obj, "relaxed-simd"), "plain trunc_sat does not emit +relaxed-simd");

    let lir_fma = M"(lir ptr 4
sym @rfma fn global used
fn @rfma
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v4f32 v0 align 2
  v4 = load.v4f32 v1 align 2
  v5 = vop.fma.v4f32 (v3, v4, v3)
  store v5, v2 align 2
  ret
)";
    obj.truncate(0);
    err.truncate(0);
    assert(wasm_object_of(lir_fma, true, &mut obj, &mut err), err.as_str());
    assert(contains_str(&obj, "relaxed-simd"), "relaxed_madd emits +relaxed-simd");
}

@test
fn wasm_mulo64_lp_eq_dst_and_i128_tail_call() {
    let lir_mulo = M"(lir ptr 4
sym @mulo_lpdst fn global used
fn @mulo_lpdst
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2, v3 = mulo.s.i64 v0, v1
  v4 = zext.i64 v3
  v5 = add.i64 v2, v4
  v6 = add.i64 v5, v0
  v7 = add.i64 v6, v1
  ret v7
)";
    let mut obj = Vector::<u8>::new();
    let mut err = String::new();
    assert(wasm_object_of(lir_mulo, false, &mut obj, &mut err), err.as_str());
    let sec = find_section(&obj, 10).unwrap();
    let code = &obj[sec.0..sec.1];
    let i64_mul: [u8; 1] = [tw::I64_MUL];
    let i64_div_s: [u8; 1] = [tw::I64_DIV_S];
    assert(contains_bytes(code, i64_mul[0..1]), "mulo64 emits i64.mul");
    assert(contains_bytes(code, i64_div_s[0..1]), "mulo64 emits i64.div_s");

    let lir_tc = M"(lir ptr 4
sym @leaf fn global
sym @tail fn global
fn @leaf
  sig (i128) -> i128
b0(v0: i128):
  ret v0
fn @tail
  sig (i128) -> i128
  tail_call
b0(v0: i128):
  v1 = call.i128 @leaf(v0) : (i128) -> i128
  ret v1
)";
    obj.truncate(0);
    err.truncate(0);
    assert(wasm_object_of(lir_tc, false, &mut obj, &mut err), err.as_str());
    let sec_tc = find_section(&obj, 10).unwrap();
    let code_tc = &obj[sec_tc.0..sec_tc.1];
    let ret_call: [u8; 1] = [tw::RETURN_CALL];
    assert(contains_bytes(code_tc, ret_call[0..1]), "i128 @tail_call emits return_call");

    // Escaping frame slot in a `@tail_call` function must refuse instead of silently emitting non-tail `call`.
    let lir_bad = M"(lir ptr 4
sym @sink fn global
sym @bad_tail fn global
fn @sink
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.i32 v0 align 2
  ret v1
fn @bad_tail
  sig (i32) -> i32
  tail_call
  slot s0 size 4 align 2
b0(v0: i32):
  v1 = slotaddr s0
  store v0, v1 align 2
  v2 = call.i32 @sink(v1) : (ptr) -> i32
  ret v2
)";
    obj.truncate(0);
    err.truncate(0);
    assert(!wasm_object_of(lir_bad, false, &mut obj, &mut err), "non-lowerable tail call in @tail_call refuses");
    assert(err.as_str().contains("return_call"), "refusal names return_call");
}

@test
fn wasm_linker_emits_section7_exports_and_null_weak_fn_ptr() {
    let lir = M"(lir ptr 4
sym @_start fn global used
sym @user_export fn global used
sym @__sc_internal fn global used
fn @_start
  sig () -> void
b0:
  ret
fn @user_export
  sig (i32) -> i32
b0(v0: i32):
  ret v0
fn @__sc_internal
  sig () -> void
b0:
  ret
)";
    let mut main_o = Vector::<u8>::new();
    let mut err = String::new();
    assert(wasm_object_of(lir, false, &mut main_o, &mut err), err.as_str());

    // Build a companion object taking the address of an undefined weak function pointer.
    let mut w = wo::WObj::new();
    let mut ty_v_i32 = Vector::<u8>::new();
    ty_v_i32.push(0); // 0 params
    ty_v_i32.push(1); // 1 result
    ty_v_i32.push(tw::I32);
    let ty_i = w.type_index(&ty_v_i32);
    let s_missing = w.sym("weak_missing_fn", wo::K_FUNC);
    w.import_type(s_missing, ty_i);
    w.syms[s_missing as usize].flags = wo::F_WEAK | wo::F_UNDEFINED;
    let s_get = w.sym("get_weak_ptr", wo::K_FUNC);
    let mut code = Vector::<u8>::new();
    code.push(tw::I32_CONST);
    let rel_off = code.len() as u32;
    for _ in 0..5 {
        code.push(0);
    }
    code.push(tw::END);
    let mut rels = Vector::<wo::WRel>::new();
    rels.push(wo::WRel { kind: tw::R_TABLE_INDEX_SLEB, off: rel_off, sym: s_missing, addend: 0 });
    w.define_func(
        s_get,
        ty_i,
        wo::F_EXPORTED | wo::F_NO_STRIP,
        wo::WFunc {
            sym: s_get,
            locals: Vector::<u8>::new(),
            code: code,
            rels: rels,
            lines: Vector::<ob::OLine>::new(),
            body: 0,
        },
    );
    let mut weak_o = Vector::<u8>::new();
    wo::write(&w, &mut weak_o);

    let mut mem = lu::Mem::new();
    mem.objs.insert(String::from_str("main.o"), main_o);
    mem.objs.insert(String::from_str("weak.o"), weak_o);
    let out = format("{}/wasm_audit_fixes_{}.wasm", cli::tmp_dir().as_str(), process::pid().unwrap_or(1));
    let mut objs = Vector::<String>::new();
    objs.push(String::from_str("main.o"));
    objs.push(String::from_str("weak.o"));
    let opts = lwasm::Opts {
        out: out.clone(),
        objs: objs,
        libs: Vector::<String>::new(),
        stack: 0,
        stack_first: false,
        shared_memory: false,
        import_memory: false,
        max_memory: 0,
        shared: false,
        no_entry: false,
        strip: false,
        gc: true,
        fold: false,
        exports: None,
        mem: &mut mem,
    };
    err.truncate(0);
    assert(lwasm::link(&opts, &mut err), err.as_str());
    let linked_s = loader::read_file(&out).unwrap();
    let _ = fs::remove_all(&out);
    let mut linked = Vector::<u8>::with_capacity(linked_s.len());
    for i in 0..linked_s.len() {
        linked.push(linked_s.as_str().byte_at(i));
    }

    // Export section (id 7) must export memory, _start, user_export, get_weak_ptr, and NOT __sc_internal.
    let exp = find_section(&linked, 7).unwrap();
    let exp_bytes = &linked[exp.0..exp.1];
    assert(contains_str(exp_bytes, "memory"), "exports memory");
    assert(contains_str(exp_bytes, "_start"), "exports _start");
    assert(contains_str(exp_bytes, "user_export"), "exports @export function");
    assert(contains_str(exp_bytes, "get_weak_ptr"), "exports get_weak_ptr");
    assert(!contains_str(exp_bytes, "__sc_internal"), "does not export __sc_* helper");

    // Undefined weak function pointer must not produce a table element section with 0xFFFFFFFF.
    assert(find_section(&linked, 9).is_none(), "undef weak fn ptr emits no bogus elem entry");
}

@test
fn wasm_non_inbounds_ptradd_offset_wraps_with_i32_add() {
    // Non-inbounds ptradd may wrap mod 2^32 (e.g. distributing `(os - 0xFE000000) * 36` into
    // `os * 36 + 0x48000000`). Wasm `i32.load offset` adds in 33-bit unsigned arithmetic and traps
    // if the wrapping offset is placed in memarg.offset instead of wrapping `i32.add`.
    let lir = M"(lir ptr 4
sym @wrapped_load fn global used
fn @wrapped_load
  sig (ptr, i32) -> i32
b0(v0: ptr, v1: i32):
  v2 = ptradd v0, v1 * 36
  v3 = load.i32 v2+1207959564 align 0
  ret v3
)";
    let mut obj = Vector::<u8>::new();
    let mut err = String::new();
    assert(wasm_object_of(lir, false, &mut obj, &mut err), err.as_str());
    let sec = find_section(&obj, 10).unwrap();
    let code = &obj[sec.0..sec.1];
    // Expect `i32.add; i32.load align=0 offset=0`, never `i32.load align=0 offset=1207959564`.
    let add_then_load0: [u8; 4] = [tw::I32_ADD, tw::I32_LOAD, 0, 0];
    let bad_load_big: [u8; 7] = [tw::I32_LOAD, 0, 0x8C, 0x80, 0x80, 0xC0, 0x04];
    assert(contains_bytes(code, add_then_load0[0..4]), "wrapped ptradd load emits i32.add + i32.load offset=0");
    assert(!contains_bytes(code, bad_load_big[0..7]), "wrapped ptradd load must not fold offset into memarg");
}

@test
fn wasm_wide_literal_shift_uses_target_usize_param_type() {
    // Wide-literal arguments lowered through `AM_WIDE` (such as `u128 >> 64u128` calling
    // `UInt<128>::shr(self, amount: usize)`) must use the target parameter type (`i32` on wasm32),
    // never hardcoded `i64`, or Wasm linking rejects the call-site/definition signature mismatch.
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        "fn shr_u128(a: u64, b: u64) u64 {\n    let p: u128 = a as u128 * b;\n    return (p >> 64u128) as u64;\n}\nfn main() i32 { return shr_u128(3, 5) as i32; }\n",
    );
    let r = cli::superc_in(
        p.dir(),
        format("inspect --lir --target=wasm --arch=wasm32 --fn=shr_u128 {}/main.spc", p.dir()).as_str(),
    );
    assert(r.ok(), r.text());
    let out = r.text();
    assert(out.contains("@UInt__128__shr") && out.contains(": (ptr, i32) ->"), out);
    assert(!out.contains(": (ptr, i64) ->"), out);
}
