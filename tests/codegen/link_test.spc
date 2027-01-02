// The link step: the link record's name, a C static library the own linker links, the import
// libraries a Windows link takes for their DLLs, the garbage collection of `-ffunction-sections`, and the
// folding of identical functions.
import stdlib;
import build_system::build as bsys;
import driver::util as dutil;
import tests::cli_harness as cli;
import codegen::obj as ob;
import target::assembler as asmr;
import target::a64 as a64;
import target::coff as coff;
import target::elf as telf;
import link::elf as lelf;
import link::ar;
import link::pe;
import link::link as lk;
import link::wasm as lwasm;
import target::wasm as tw;
import target::wasmobj as wo;
import link::util as lu;
import std::platform::fs;
import module::loader as loader;
import std::platform::dylib;
import target::table as tgt;
import bindgen::ctarget as ct;

@test
fn link_record_names_fit_and_differ() {
    let mut deep = String::new();
    for _ in 0..100 {
        deep.push_str("dir/");
    }
    deep.push_str("app");
    let rec = bsys::link_record("out", &deep);
    assert(rec.as_str().starts_with("out/__link-"), "the record lies in the out-dir");
    assert(rec.len() - 4 < 255, "a 400-byte path gives a name under NAME_MAX");
    let a = bsys::link_record("out", "a/b_c");
    let b = bsys::link_record("out", "a_b/c");
    assert(a.as_str() != b.as_str(), "paths that flatten alike have their own records");
    assert(a.as_str() == bsys::link_record("out", "a/b_c").as_str(), "one path has one record");
}

// A C static library of two members (the program needs one): functions, data, a function-pointer table,
// a thread-local, a constructor, a weak definition, a switch table, a float constant and C library calls.
const AR_LIB_A: str = M"(#include <stdlib.h>
#include <string.h>
long long lib_counter = 5;
static int ctor_ran;
__attribute__((constructor)) static void init(void) { ctor_ran = 42; }
int lib_ctor_ran(void) { return ctor_ran; }
static int sq(int x) { return x * x; }
static int tw(int x) { return 2 * x; }
static int (*const table[])(int) = { sq, tw, sq };
int lib_sum_table(int n) { int s = 0; for (int i = 0; i < 3; i++) s += table[i](n); return s; }
const char *lib_name(void) { return "archive member"; }
_Thread_local int tls_v = 10;
int lib_tls_bump(void) { return ++tls_v; }
__attribute__((weak)) int lib_weak(void) { return 7; }
int lib_switch(int k) {
    switch (k) { case 0: return 11; case 1: return 22; case 2: return 33; case 3: return 44; case 4: return 55; case 5: return 66; default: return -1; }
}
double lib_scale(double x) { return x * 2.5 + 0.125; }
int lib_heap(int n) { char *p = malloc(n + 1); memset(p, 'x', n); p[n] = 0; int r = (int)strlen(p); free(p); return r; }
)";

const AR_LIB_B: str = M"(int lib_add(int a, int b) { return a + b; }
int unused_member_fn(void) { return 1; }
)";

// The program: each check that fails sets its bit of the exit code.
const AR_MAIN: str = M"(extern "C" {
    fn lib_add(a: i32, b: i32) i32;
    fn lib_sum_table(n: i32) i32;
    fn lib_name() *const char;
    fn lib_tls_bump() i32;
    fn lib_ctor_ran() i32;
    fn lib_weak() i32;
    fn lib_switch(k: i32) i32;
    fn lib_scale(x: f64) f64;
    fn lib_heap(n: i32) i32;
    static mut lib_counter: i64;
}

fn main() i32 {
    let mut bad = 0;
    if unsafe lib_add(2, 3) != 5 { bad += 1; }
    if unsafe lib_sum_table(3) != 24 { bad += 2; }
    if unsafe str::from_cstr(lib_name()) != "archive member" { bad += 4; }
    if unsafe lib_tls_bump() != 11 || unsafe lib_tls_bump() != 12 { bad += 8; }
    if unsafe lib_ctor_ran() != 42 { bad += 16; }
    if unsafe lib_weak() != 7 { bad += 32; }
    if unsafe lib_switch(3) != 44 || unsafe lib_switch(9) != -1 { bad += 64; }
    if unsafe lib_scale(2.0) != 5.125 { bad += 128; }
    if unsafe lib_heap(17) != 17 || unsafe lib_counter != 5 { bad += 256; }
    return bad;
}
)";

// The C compiler builds the library and its archiver archives it, for the host and, with a wasi-sdk, for
// wasm32 (run by wasmtime); the own linker links the program, taking only the member the program needs.
@test
fn a_c_static_library_links_with_the_own_linker() {
    if !cli::has_cc() {
        return; // the C compiler builds the library
    }
    let p = cli::proj_new();
    p.mkfile("a.c", AR_LIB_A);
    p.mkfile("b.c", AR_LIB_B);
    assert(p.c_lib("demo", "a.c b.c"), "the C compiler builds the library");
    let mut m = format("@link(\"-L{} -ldemo\")\n", p.dir());
    m.push_str(AR_MAIN);
    p.mkfile("main.spc", &m);
    let r = cli::superc_in(p.dir(), "build main.spc -o bin");
    assert(r.ok(), "the own linker links the library");
    assert_eq(p.run_bin(), 0);
    // Garbage collection keeps the constructor, the table's functions and the thread-local the program
    // reaches through the library.
    let rg = cli::superc_in(p.dir(), "build main.spc -ffunction-sections -fdata-sections -o bin");
    assert(rg.ok(), "the own linker collects the library's unused parts");
    assert_eq(p.run_bin(), 0);
    let sdk = stdlib::get_env("WASI_SDK_PATH").unwrap_or(String::new());
    if sdk.len() == 0 || cli::on_wasm() {
        return;
    }
    let w = format("{}/wasm", p.dir());
    for c in ["a", "b"] {
        let mut cmd = format(
            "\"{}/bin/clang\" --target=wasm32-wasip1 -O2 -c \"{}/{}.c\" -o \"{}/{}.o\"",
            sdk.as_str(),
            p.dir(),
            c,
            p.dir(),
            c,
        );
        assert(cli::run_with(cmd.cstr(), null, null, null, "") == 0, "clang compiles the member for wasm32");
    }
    dutil::mkdir_p(&w);
    let mut arc = format(
        "\"{}/bin/llvm-ar\" rcs \"{}/libdemo.a\" \"{}/a.o\" \"{}/b.o\"",
        sdk.as_str(),
        w.as_str(),
        p.dir(),
        p.dir(),
    );
    assert(cli::run_with(arc.cstr(), null, null, null, "") == 0, "llvm-ar archives them");
    let mut wm = format("@link(\"-L{} -ldemo\")\n", w.as_str());
    wm.push_str(AR_MAIN);
    p.mkfile("main.spc", &wm);
    let rw = cli::superc_in(p.dir(), "build main.spc --target=wasm -o bin.wasm");
    assert(rw.ok(), "the own linker links the wasm32 library");
    let comp = if ARCH == Arch::X86_64 {
        "-C compiler=winch "
    } else {
        ""
    };
    let mut run = format("wasmtime run {}\"{}/bin.wasm\"", comp, p.dir());
    assert_eq(cli::run_with(run.cstr(), null, null, null, ""), 0);
    let rwg = cli::superc_in(p.dir(), "build main.spc --target=wasm -ffunction-sections -fdata-sections -o bin.wasm");
    assert(rwg.ok(), "the own linker collects the wasm32 library's unused parts");
    assert_eq(cli::run_with(run.cstr(), null, null, null, ""), 0);
}

// An archive of `members` (name, bytes) in the System V layout.
fn ar_of(members: [](str, Vector<u8>)) Vector<u8> {
    let mut out = Vector::<u8>::new();
    for c in "!<arch>\n".bytes() {
        out.push(c);
    }
    for i in 0..members.len() {
        let name = members[i].0;
        let bytes = &members[i].1;
        let head = format("{}/", name);
        let mut h = format("{:<16}{:<12}{:<6}{:<6}{:<8}{:<10}`\n", head.as_str(), 0, 0, 0, 644, bytes.len());
        for c in h.as_str().bytes() {
            out.push(c);
        }
        for k in 0..bytes.len() {
            out.push(bytes[k]);
        }
        if bytes.len() % 2 != 0 {
            out.push(b'\n');
        }
        h.clear();
    }
    return out;
}

// mingw-w64's import libraries (`libws2_32.a`) hold objects beside their imports (short import objects, or
// GNU dlltool's objects of `.idata$` sections): `-l` takes such a library for its DLL, not as a static one.
@test
fn an_archive_with_imports_stands_for_its_dll() {
    let mut o = ob::Obj::new();
    let mut a = asmr::Asm::new(asmr::ISA_X64, asmr::FMT_COFF);
    assert(a.module(&mut o, ".globl helper\nhelper:\nret\n"), "the object assembles");
    let mut obj = Vector::<u8>::new();
    coff::write(&o, 0, &mut obj);
    // A short import object of `f` from `x.dll`: signatures 0 and 0xFFFF, version 0, machine x86-64, time,
    // the size of the names, ordinal or hint, type code by name, then the names.
    let names = "f\0x.dll\0";
    let mut imp: Vector<u8> = Vector::<u8>::new();
    for v in [0u16, 0xFFFF, 0, 0x8664] {
        imp.push(v as u8);
        imp.push((v >> 8) as u8);
    }
    for _ in 0..4 {
        imp.push(0);
    }
    imp.push(names.len() as u8);
    for _ in 0..3 {
        imp.push(0);
    }
    for v in [0u16, 0x4] {
        imp.push(v as u8);
        imp.push((v >> 8) as u8);
    }
    for c in names.bytes() {
        imp.push(c);
    }
    let p = cli::proj_new();
    let dir = p.dir();
    let lib_a = ar_of([("helper.o", obj.clone()), ("f.o", imp.clone())]);
    let lib_b = ar_of([("helper.o", obj)]);
    assert(fs::publish(format("{}/libx.a", dir).as_str(), &lib_a).is_ok(), "the import library");
    assert(fs::publish(format("{}/liby.a", dir).as_str(), &lib_b).is_ok(), "the static library");
    let mut dirs = Vector::<String>::new();
    dirs.push(String::from_str(dir));
    let opts = pe::Opts {
        out: String::new(),
        shared: false,
        objs: Vector::<String>::new(),
        libs: Vector::<String>::new(),
        dirs: dirs,
        strip: false,
        stack: 0,
        exports: None,
    };
    let mut path = String::new();
    assert(!pe::static_lib(&opts, "x", &mut path), "an archive with an import is an import library");
    assert(pe::static_lib(&opts, "y", &mut path), "an archive of objects alone is a static library");
    // Cross-linking finds the import library when `<name>.dll` is absent and extracts both short
    // COFF import objects and GNU dlltool `.idata$6` members.
    path.clear();
    assert(pe::find_dll(&opts, "x.dll", &mut path), "find_dll falls back to libx.a");
    assert(path.as_str().ends_with("/libx.a"), "find_dll resolves libx.a");
    // Build a minimal GNU dlltool member with a `.idata$6` section holding `[hint=7, "g\0"]`.
    let mut id6 = Vector::<u8>::new();
    for v in [0x8664u16, 1u16] {
        id6.push(v as u8);
        id6.push((v >> 8) as u8);
    }
    for _ in 0..16 {
        id6.push(0);
    }
    for c in ".idata$6".bytes() {
        id6.push(c);
    }
    for _ in 0..8 {
        id6.push(0);
    }
    // SizeOfRawData = 4, PointerToRawData = 60
    for v in [4u32, 60u32] {
        id6.push(v as u8);
        id6.push((v >> 8) as u8);
        id6.push((v >> 16) as u8);
        id6.push((v >> 24) as u8);
    }
    for _ in 0..16 {
        id6.push(0);
    }
    for c in [7u8, 0u8, b'g', 0u8] {
        id6.push(c);
    }
    let both = ar_of([("f.o", imp), ("d0.o", id6)]);
    let mut imps = Vector::<(str, u32)>::new();
    let mut err = String::new();
    assert(ar::read_coff_imports(&both, &mut imps, &mut err), err.as_str());
    assert(imps.len() == 2 && imps[0].0 == "f" && imps[1].0 == "g" && imps[1].1 == 7, "reads short and dlltool imports");
}

// Combined `-O2` linker test program:
// 1. Section GC: `gc_inlined_marker` inlines everywhere (its body drops under `-O2`), while
//    `gc_exported_marker`, `@used gc_used_marker`, and `gc_through_table` (via `GC_TABLE`) stay.
// 2. ICF (`-ffold-functions`): `icf_twin_a`/`icf_twin_b` fold to one address; `icf_taken_a`/`icf_taken_b`
//    (addresses taken in `TAKEN`) keep distinct addresses.
// 3. Call-graph layout (`lu::order`): `ord_driver` calls `ord_spin` in a loop and `ord_once` once after,
//    placing `ord_driver`, `ord_spin`, `ord_once` in order.
const OPT_LINK_MAIN: str = M"(pub fn gc_inlined_marker(x: i64) i64 {
    return x * 977 + 3;
}

@export("gc_exported_marker")
fn gc_exported_marker(x: i32) i32 {
    return x + 1;
}

@used
static mut gc_used_marker: [u8; 24] = [5; 24];

@noinline
fn gc_through_table(x: i64) i64 {
    return x * 2;
}

static mut GC_TABLE: [fn(i64) i64; 1] = [gc_through_table];

@noinline
fn icf_twin_a(x: i64) i64 {
    return x * 977 + 31;
}

@noinline
fn icf_twin_b(x: i64) i64 {
    return x * 977 + 31;
}

@noinline
fn icf_taken_a(x: i64) i64 {
    return x * 613 - 5;
}

@noinline
fn icf_taken_b(x: i64) i64 {
    return x * 613 - 5;
}

static mut TAKEN: [fn(i64) i64; 2] = [icf_taken_a, icf_taken_b];
static mut ARGS: [i64; 4] = [2, 3, 1, 2];

@noinline
fn ord_spin(x: i64) i64 {
    return x * 3 + 1;
}

@noinline
fn ord_once(x: i64) i64 {
    return x * 7 - 2;
}

static mut ORD_N: i64 = 1000;

@noinline
fn ord_driver() i64 {
    let n = unsafe ORD_N;
    let mut s: i64 = 0;
    for i in 0..n {
        s += ord_spin(i);
    }
    s += ord_once(s);
    return s;
}

fn main() i32 {
    let f = unsafe GC_TABLE[0];
    if f(21) - 42 + gc_inlined_marker(2) - 1957 != 0 {
        return 1;
    }
    let a = unsafe TAKEN[0];
    let b = unsafe TAKEN[1];
    if a == b {
        return 2;
    }
    let v = unsafe ARGS;
    if icf_twin_a(v[0]) + icf_twin_b(v[1]) + a(v[2]) + b(v[3]) - 6776 != 0 {
        return 3;
    }
    return (ord_driver() & 1) as i32;
}
)";

// One `-O2` build (paired with `-fno-function-sections -fno-data-sections` for the GC baseline) verifies
// section GC, identical-function folding, and caller-callee code layout together.
@test
fn optimized_link_collects_folds_and_orders_code() {
    let p = cli::proj_new();
    p.mkfile("main.spc", OPT_LINK_MAIN);
    let full = format("{}/full{}", p.dir(), unsafe str::from_cstr(cli::binext()));
    let gc = format("{}/gc{}", p.dir(), unsafe str::from_cstr(cli::binext()));
    let a = format("build main.spc -O2 -fno-function-sections -fno-data-sections -o \"{}\"", full.as_str());
    assert(cli::superc_in(p.dir(), &a).ok(), "the plain build");
    let b = format("build main.spc -O2 -o \"{}\"", gc.as_str());
    assert(cli::superc_in(p.dir(), &b).ok(), "the collected build");
    let fb = loader::read_file(&full).unwrap();
    let gb = loader::read_file(&gc).unwrap();
    // Section GC.
    assert(has(&fb, "gc_inlined_marker"), "the plain build keeps the inlined function's body");
    assert(!has(&gb, "gc_inlined_marker"), "the collected build drops it");
    assert(has(&gb, "gc_exported_marker"), "an exported function stays");
    assert(has(&gb, "gc_used_marker"), "an '@used' variable stays");
    assert(has(&gb, "gc_through_table"), "a function a kept table points to stays");
    assert(gb.len() < fb.len(), "the collected build is smaller");
    // Identical function folding.
    let (mut ta, mut tb, mut ka, mut kb) = (
        Vector::<u64>::new(),
        Vector::<u64>::new(),
        Vector::<u64>::new(),
        Vector::<u64>::new()
    );
    assert(symbol_addrs(&gb, "icf_twin_a", &mut ta), "the image has a symbol table");
    symbol_addrs(&gb, "icf_twin_b", &mut tb);
    symbol_addrs(&gb, "icf_taken_a", &mut ka);
    symbol_addrs(&gb, "icf_taken_b", &mut kb);
    assert(ta.len() == 1 && tb.len() == 1 && ka.len() == 1 && kb.len() == 1, "the image names each function once");
    assert_eq(ta[0], tb[0]);
    assert(ka[0] != kb[0], "functions whose addresses are taken keep their own");
    // Caller-callee code layout.
    let (mut dr, mut sp, mut on) = (Vector::<u64>::new(), Vector::<u64>::new(), Vector::<u64>::new());
    symbol_addrs(&gb, "ord_driver", &mut dr);
    symbol_addrs(&gb, "ord_spin", &mut sp);
    symbol_addrs(&gb, "ord_once", &mut on);
    assert(dr.len() == 1 && sp.len() == 1 && on.len() == 1, "the image names each ordered function once");
    assert(dr[0] < sp[0] && sp[0] - dr[0] < 256, "ord_driver right before ord_spin");
    assert(sp[0] < on[0], "ord_spin before ord_once");
    let mut run = format("\"{}\"", gc.as_str());
    assert_eq(cli::run_with(run.cstr(), null, null, null, ""), 0);
    // The wasm linker: its name section names the functions it keeps and folds.
    if stdlib::get_env("WASI_SDK_PATH").unwrap_or(String::new()).len() == 0 || cli::on_wasm() {
        return;
    }
    let wa = format(
        "build main.spc -O2 -fno-function-sections -fno-data-sections --target=wasm -o \"{}/full.wasm\"",
        p.dir(),
    );
    assert(cli::superc_in(p.dir(), &wa).ok(), "the plain wasm build");
    let wb = format("build main.spc -O2 --target=wasm -o \"{}/gc.wasm\"", p.dir());
    assert(cli::superc_in(p.dir(), &wb).ok(), "the collected wasm build");
    let wfp = format("{}/full.wasm", p.dir());
    let wgp = format("{}/gc.wasm", p.dir());
    let wf = loader::read_file(&wfp).unwrap();
    let wg = loader::read_file(&wgp).unwrap();
    assert(has(&wf, "gc_inlined_marker"), "the plain wasm build keeps the inlined function's body");
    assert(!has(&wg, "gc_inlined_marker"), "the collected wasm build drops it");
    assert(has(&wg, "gc_exported_marker"), "an exported function stays in wasm");
    assert(has(&wg, "gc_through_table"), "a function a kept table points to stays in wasm");
    assert(wg.len() < wf.len(), "the collected wasm build is smaller");
    assert(has(&wg, "icf_twin_a") != has(&wg, "icf_twin_b"), "one body of the twins stays in wasm");
    assert(has(&wg, "icf_taken_a") && has(&wg, "icf_taken_b"), "both functions whose addresses are taken stay");
    let comp = if ARCH == Arch::X86_64 {
        "-C compiler=winch "
    } else {
        ""
    };
    let mut wrun = format("wasmtime run {}\"{}\"", comp, wgp.as_str());
    assert_eq(cli::run_with(wrun.cstr(), null, null, null, ""), 0);
}

// The addresses of the defined symbols of image `b` (a Mach-O or ELF image: its address; a PE one: its section
// << 32 | offset) whose names hold `s`, into `out`; false when `b` is none of these or has no symbol table.
fn symbol_addrs(b: str, s: str, out: &mut Vector<u64>) bool {
    if le(b, 0, 4) == 0xFEEDFACF {
        let mut at: usize = 32;
        for _ in 0..le(b, 16, 4) as usize {
            if le(b, at, 4) == 2 {
                let (symoff, nsyms, stroff) = (
                    le(b, at + 8, 4) as usize,
                    le(b, at + 12, 4) as usize,
                    le(b, at + 16, 4) as usize
                );
                for k in 0..nsyms {
                    let y = symoff + 16 * k;
                    // A symbol defined in a section; no debugger entry.
                    if (le(b, y + 4, 1) & 0xEE) == 0x0E && cname(b, stroff + le(b, y, 4) as usize).contains(s) {
                        out.push(le(b, y + 8, 8));
                    }
                }
                return true;
            }
            at += le(b, at + 4, 4) as usize;
        }
        return false;
    }
    if le(b, 0, 4) == 0x464C457F {
        let (shoff, shsize, shnum) = (le(b, 0x28, 8) as usize, le(b, 0x3A, 2) as usize, le(b, 0x3C, 2) as usize);
        for k in 0..shnum {
            let sh = shoff + k * shsize;
            if le(b, sh + 4, 4) != 2 {
                continue;
            }
            let strs = le(b, shoff + le(b, sh + 0x28, 4) as usize * shsize + 0x18, 8) as usize;
            let (off, size) = (le(b, sh + 0x18, 8) as usize, le(b, sh + 0x20, 8) as usize);
            for q in 0..size / 24 {
                let y = off + 24 * q;
                if le(b, y + 6, 2) != 0 && cname(b, strs + le(b, y, 4) as usize).contains(s) {
                    out.push(le(b, y + 8, 8));
                }
            }
            return true;
        }
        return false;
    }
    if b.len() > 0x40 && le(b, 0, 2) == 0x5A4D {
        let pe = le(b, 0x3C, 4) as usize;
        let (symtab, nsym) = (le(b, pe + 12, 4) as usize, le(b, pe + 16, 4) as usize);
        if symtab == 0 {
            return false;
        }
        let strs = symtab + 18 * nsym;
        let mut k: usize = 0;
        // Each step reads a symbol and skips its auxiliary records.
        while k < nsym {
            let y = symtab + 18 * k;
            let name = if le(b, y, 4) == 0 {
                cname(b, strs + le(b, y + 4, 4) as usize)
            } else {
                cname(b.slice(y, y + 8), 0)
            };
            if le(b, y + 12, 2) as i16 > 0 && name.contains(s) {
                out.push(le(b, y + 12, 2) << 32 | le(b, y + 8, 4));
            }
            k += 1 + le(b, y + 17, 1) as usize;
        }
        return true;
    }
    return false;
}

// The NUL-terminated name at `at` of `b` (to its end when it holds no NUL).
const fn cname<'a>(b: str<'a>, at: usize) str<'a> {
    let mut e = at;
    while e < b.len() && b.byte_at(e) != 0 {
        e += 1;
    }
    return b.slice(at, e);
}

// The order of code by its calls (`lu::order`). Section 1 calls 2 in a loop (8 runs), which calls 4 in a
// loop; 1 and 0 call 3 once; 1 calls 5 (2,000,000 bytes) once; 4 calls 6 (8192 bytes) once in 16 runs; 0 calls
// 7, and 7 and 8 call each other in loops. Runs: 4 1168, 2 144, 6 89, 3 48, 5 and 7 32 (8's call brings
// nothing: one cycle), the others 16. 4 follows 2, 2 follows 1, then 3 (its first heaviest caller); 5 makes
// the cluster too big, 6 its density more than 8 times smaller; 7 follows 8. The clusters by density:
// 1's (5.4 runs per byte), 8's (0.38), 6, 0, 5.
@test
fn code_follows_the_callers_that_call_it_most() {
    let mut size = Vector::<u64>::new();
    for z in [4096u64, 64, 64, 64, 64, 2000000, 8192, 64, 64] {
        size.push(z);
    }
    let mut cs = Vector::<lu::OrderCall>::new();
    for c in [
        (1u32, 2u32, 128u32),
        (2, 4, 128),
        (1, 3, 16),
        (0, 3, 16),
        (1, 5, 16),
        (4, 6, 1),
        (0, 7, 16),
        (7, 8, 128),
        (8, 7, 128),
    ] {
        cs.push(lu::OrderCall { from: c.0, to: c.1, w: c.2 });
    }
    let ord = lu::order(&size, &cs);
    let want: [u32; 9] = [1, 2, 4, 3, 8, 7, 6, 0, 5];
    assert_eq(ord.len(), 9);
    for i in 0..9usize {
        assert_eq(ord[i], want[i]);
    }
}

@test
fn identical_parts_fold_by_their_targets_classes() {
    // Parts 0 and 1 call 2 and 3, which call 0 and 1: two classes of two. Part 4 has 0's bytes but calls 5,
    // which differs from 2; part 6 has 0's bytes and calls but another key; part 7 has 2's bytes but calls
    // another target than a part.
    let mut b = Vector::<u8>::new();
    for c in "AAAABBBBCCCC".bytes() {
        b.push(c);
    }
    let mut ps = Vector::<lu::FoldPart>::new();
    let parts: [(usize, u64); 8] = [(0, 1), (0, 1), (4, 1), (4, 1), (0, 1), (8, 1), (0, 2), (4, 1)];
    for k in 0..8usize {
        ps.push(lu::FoldPart { at: parts[k].0, len: 4, key: parts[k].1, hash: 0, r0: k as u32, rn: 1 });
    }
    let calls: [u32; 8] = [2, 3, 0, 1, 5, lu::FOLD_NONE, 2, lu::FOLD_NONE];
    let mut rs = Vector::<lu::FoldRel>::new();
    for k in 0..8usize {
        let tgt = if calls[k] == lu::FOLD_NONE {
            lu::FOLD_GLOBAL | 7
        } else {
            0u64
        };
        rs.push(lu::FoldRel { off: 1, kind: 9, part: calls[k], tgt: tgt, val: 0 });
    }
    lu::fold_hashes(&mut ps, &b, 1);
    let into = lu::fold(&ps, &rs, &b);
    let want: [u32; 8] = [
        lu::FOLD_NONE,
        0,
        lu::FOLD_NONE,
        2,
        lu::FOLD_NONE,
        lu::FOLD_NONE,
        lu::FOLD_NONE,
        lu::FOLD_NONE,
    ];
    for k in 0..8usize {
        assert(into[k] == want[k], format("part {} folds into {}, not {}", k, into[k], want[k]).as_str());
    }
}

// Whether the bytes `b` hold those of `s`.
const fn has(b: str, s: str) bool {
    let n = s.len();
    if b.len() < n {
        return false;
    }
    for i in 0..b.len() - n + 1 {
        let mut k: usize = 0;
        while k < n && b.byte_at(i + k) == s.byte_at(k) {
            k += 1;
        }
        if k == n {
            return true;
        }
    }
    return false;
}

// Whether the shared library `x` the project in `dir` builds into `build/debug-lib` defines `name` for a
// program that loads it.
@platform(!wasm)
fn lib_defines(dir: str, name: str) bool {
    let lib = format("{}/build/debug-lib/{}", dir, bsys::lib_file("x", true, tgt::host_os()).as_str());
    let l = (unsafe dylib::open(&lib)).unwrap();
    return (unsafe l.symbol(name)).is_ok();
}

// A shared library exports every global by default, and its `@export` symbols alone with `exports = "c"`.
@platform(!wasm)
@test(timeout = 300)
fn a_c_export_list_keeps_the_export_symbols_alone() {
    let p = cli::proj_new();
    p.mkfile(
        "lib.spc",
        "@export(\"x_api\")\npub fn api() i32 {\n    return helper() + 1;\n}\n\npub fn helper() i32 {\n    return 41;\n}\n",
    );
    let toml = "[lib]\nname = \"x\"\nroot = \"lib.spc\"\ntype = [\"shared\"]\n";
    p.mkfile("build.toml", toml);
    assert(cli::superc_in(p.dir(), "build --lib").ok(), "the library builds");
    assert(lib_defines(p.dir(), "x_api") && lib_defines(p.dir(), "helper"), "every global is exported");
    p.mkfile("build.toml", format("{}exports = \"c\"\n", toml).as_str());
    assert(cli::superc_in(p.dir(), "build --lib").ok(), "the library builds again");
    assert(lib_defines(p.dir(), "x_api"), "the export symbol is exported");
    assert(!lib_defines(p.dir(), "helper"), "the other globals are not");
    assert(cli::superc_in(p.dir(), "build --lib --profile=release").ok(), "the release c-export library builds");
    let rel = format("{}/build/release-lib/{}", p.dir(), bsys::lib_file("x", true, tgt::host_os()).as_str());
    let l = (unsafe dylib::open(&rel)).unwrap();
    assert((unsafe l.symbol("x_api")).is_ok(), "the stripped release c-export library exports x_api");
    assert((unsafe l.symbol("helper")).is_err(), "the stripped release c-export library hides helper");
    let sz = loader::read_file(&rel).unwrap().len();
    assert(sz < 65536, "the pruned and stripped release c-export library stays small");
}

// A C shared library whose exports share a prefix: their names in the export trie run through a node per
// shared part, and each binds under its whole name. The own linker links the program against it.
@platform(macos)
@test
fn a_c_shared_library_links_with_the_own_linker() {
    if !cli::has_cc() {
        return; // the C compiler builds the library
    }
    let p = cli::proj_new();
    p.mkfile("d.c", "int dyl_add(int a, int b) { return a + b; }\nint dyl_mul(int a, int b) { return a * b; }\n");
    let mut cc = format(
        "{} -dynamiclib \"{}/d.c\" -install_name \"{}/libdyl.dylib\" -o \"{}/libdyl.dylib\"",
        unsafe str::from_cstr(cli::cc_name()),
        p.dir(),
        p.dir(),
        p.dir(),
    );
    assert(cli::run_with(cc.cstr(), null, null, null, "") == 0, "the C compiler builds the library");
    let mut m = format("@link(\"-L{} -ldyl\")\n", p.dir());
    m.push_str(
        "extern \"C\" {\n    fn dyl_add(a: i32, b: i32) i32;\n    fn dyl_mul(a: i32, b: i32) i32;\n}\n\nfn main() i32 {\n    return unsafe dyl_add(2, 3) + unsafe dyl_mul(4, 5) - 25;\n}\n",
    );
    p.mkfile("main.spc", &m);
    let r = cli::superc_in(p.dir(), "build main.spc -o bin");
    assert(r.ok(), "the own linker links the shared library");
    assert_eq(p.run_bin(), 0);
}

// `atexit` through the own linker (on Linux the runtime's, `__cxa_atexit` keyed on the image's
// `__dso_handle`): the handlers run at exit, the last registered first. `first` sees whether `later` ran.
const AT_EXIT_MAIN: str = M"(static mut LATER_RAN: bool = false;

extern "C" {
    fn atexit(f: fn()) i32;
    fn _Exit(code: i32);
}

fn first() {
    unsafe _Exit(if unsafe LATER_RAN {
        7
    } else {
        9
    });
}

fn later() {
    unsafe LATER_RAN = true;
}

fn main() i32 {
    if unsafe atexit(first) != 0 || unsafe atexit(later) != 0 {
        return 1;
    }
    return 0;
}
)";

@test
fn exit_handlers_run_last_registered_first() {
    let p = cli::proj_new();
    p.mkfile("main.spc", AT_EXIT_MAIN);
    assert(cli::superc_in(p.dir(), "build main.spc -o bin").ok(), "the program builds");
    assert_eq(p.run_bin(), 7);
}

// Two modules whose `@noinline` functions return one string literal: each object defines its copy. With
// variables in sections of their own (the default from -O1), each copy is a weak definition and the link
// keeps one; without, each object's copy is its own.
@test
fn a_string_literal_of_two_objects_links_once() {
    let p = cli::proj_new();
    p.mkfile("a.spc", "@noinline\npub fn a_text() str<'static> {\n    return \"dedup marker 7f3a9c\";\n}\n");
    p.mkfile("b.spc", "@noinline\npub fn b_text() str<'static> {\n    return \"dedup marker 7f3a9c\";\n}\n");
    p.mkfile(
        "main.spc",
        "import a;\nimport b;\n\nfn main() i32 {\n    return (a::a_text().len() + b::b_text().len()) as i32 - 38;\n}\n",
    );
    let one = format("{}/one{}", p.dir(), unsafe str::from_cstr(cli::binext()));
    let two = format("{}/two{}", p.dir(), unsafe str::from_cstr(cli::binext()));
    let a = format("build main.spc -O2 -o \"{}\"", one.as_str());
    assert(cli::superc_in(p.dir(), &a).ok(), "the build with data sections");
    let b = format("build main.spc -O2 -fno-data-sections -o \"{}\"", two.as_str());
    assert(cli::superc_in(p.dir(), &b).ok(), "the build without");
    let ob = loader::read_file(&one).unwrap();
    let tb = loader::read_file(&two).unwrap();
    assert_eq(count(&ob, "dedup marker 7f3a9c"), 1);
    assert_eq(count(&tb, "dedup marker 7f3a9c"), 2);
    let mut run = format("\"{}\"", one.as_str());
    assert_eq(cli::run_with(run.cstr(), null, null, null, ""), 0);
    if stdlib::get_env("WASI_SDK_PATH").unwrap_or(String::new()).len() == 0 || cli::on_wasm() {
        return;
    }
    let w = format("build main.spc -O2 --target=wasm -o \"{}/one.wasm\"", p.dir());
    assert(cli::superc_in(p.dir(), &w).ok(), "the wasm build");
    let wp = format("{}/one.wasm", p.dir());
    let wb = loader::read_file(&wp).unwrap();
    assert_eq(count(&wb, "dedup marker 7f3a9c"), 1);
    let comp = if ARCH == Arch::X86_64 {
        "-C compiler=winch "
    } else {
        ""
    };
    let mut wrun = format("wasmtime run {}\"{}\"", comp, wp.as_str());
    assert_eq(cli::run_with(wrun.cstr(), null, null, null, ""), 0);
}

// A C function declared with another type than libc's (`long` is 32 bits on wasm32): the call would be
// invalid code, so the link fails.
@test
fn a_call_of_another_type_than_the_definition_does_not_link() {
    if stdlib::get_env("WASI_SDK_PATH").unwrap_or(String::new()).len() == 0 || cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        "extern \"C\" {\n    fn labs(x: i64) i64;\n}\n\nfn main() i32 {\n    return unsafe labs(-7) as i32;\n}\n",
    );
    let r = cli::superc_in(p.dir(), "build main.spc --target=wasm -o bin.wasm");
    assert(!r.ok(), "the link fails");
    assert(
        r.out_has("function 'labs' is declared with another type than its definition"),
        "the link names the function",
    );
}

// How many times the bytes `b` hold those of `s`.
const fn count(b: str, s: str) u32 {
    let n = s.len();
    let mut c: u32 = 0;
    if b.len() < n {
        return 0;
    }
    for i in 0..b.len() - n + 1 {
        let mut k: usize = 0;
        while k < n && b.byte_at(i + k) == s.byte_at(k) {
            k += 1;
        }
        c += (k == n) as u32;
    }
    return c;
}

// `n` arm64 `nop` words, the word at index `at` a `b.ne` back by `back` words (0: none).
fn nops_with_loop(n: usize, at: usize, back: u32) Vector<u8> {
    let mut b = Vector::<u8>::new();
    for i in 0..n {
        let w: u32 = if back != 0 && i == at {
            0x54000001 | (0x80000 - back & 0x7FFFF) << 5
        } else {
            0xD503201F
        };
        ob::w32(&mut b, w);
    }
    return b;
}

// The bytes the linkers leave before arm64 code so that no 4096-byte boundary falls inside a short function
// or loop of it (`link::util::keep_pad`): none when the boundary is at the start, at the end, at a loop's
// head, after its branch or outside every loop; else the bytes that bring the function's or the widest
// loop's first instruction to the boundary, rounded up to the alignment. A loop of more than 128 bytes may
// hold one.
@test
fn short_code_stays_off_a_page_boundary() {
    let small = nops_with_loop(5, 0, 0);
    assert_eq(lu::keep_pad(small[0..small.len()], 0xFF0, 4, 0), 16);
    assert_eq(lu::keep_pad(small[0..small.len()], 0xFFC, 4, 0), 4);
    assert_eq(lu::keep_pad(small[0..small.len()], 0x1000, 4, 0), 0);
    assert_eq(lu::keep_pad(small[0..small.len()], 0xFEC, 4, 0), 0);
    assert_eq(lu::keep_pad(small[0..small.len()], 0xFF0, 64, 0), 64);
    // Words 54 to 60 are a loop.
    let f = nops_with_loop(100, 60, 6);
    let c = f[0..f.len()];
    assert_eq(lu::keep_pad(c, 0x2000 - 4 * 57, 4, 0), 12);
    assert_eq(lu::keep_pad(c, 0x2000 - 4 * 60, 4, 0), 24);
    assert_eq(lu::keep_pad(c, 0x2000 - 4 * 54, 4, 0), 0);
    assert_eq(lu::keep_pad(c, 0x2000 - 4 * 61, 4, 0), 0);
    assert_eq(lu::keep_pad(c, 0x2000 - 4 * 10, 4, 0), 0);
    assert_eq(lu::keep_pad(c, 0x2000 - 4 * 57, 16, 0), 16);
    // Words 50 to 70 are a loop around it: the outer one moves to the boundary.
    let mut g = nops_with_loop(100, 60, 6);
    let outer = nops_with_loop(100, 70, 20);
    for k in 280usize..284 {
        g[k] = outer[k];
    }
    assert_eq(lu::keep_pad(g[0..g.len()], 0x2000 - 4 * 57, 4, 0), 28);
    // Words 20 to 60 are a loop of 164 bytes.
    let wide = nops_with_loop(100, 60, 40);
    assert_eq(lu::keep_pad(wide[0..wide.len()], 0x2000 - 4 * 40, 4, 0), 0);
}

// With lines of 64 bytes (a Linux arm64 link), code that fits a line and would hold a boundary between
// two moves to the next line; longer code and its loops stay. The move off a page boundary then keeps the
// place in the line.
@test
fn code_that_fits_a_line_stays_inside_one() {
    let small = nops_with_loop(5, 0, 0);
    assert_eq(lu::keep_pad(small[0..small.len()], 0x30, 4, 64), 16);
    assert_eq(lu::keep_pad(small[0..small.len()], 0x2C, 4, 64), 0);
    assert_eq(lu::keep_pad(small[0..small.len()], 0x40, 4, 64), 0);
    assert_eq(lu::keep_pad(small[0..small.len()], 0x30, 4, 0), 0);
    assert_eq(lu::keep_pad(small[0..small.len()], 0xFF0, 4, 64), 16);
    let line = nops_with_loop(16, 0, 0);
    assert_eq(lu::keep_pad(line[0..line.len()], 0x44, 4, 64), 60);
    // Words 54 to 60 are a loop that holds a line boundary: a loop stays.
    let f = nops_with_loop(100, 60, 6);
    assert_eq(lu::keep_pad(f[0..f.len()], 16, 4, 64), 0);
    // Words 36 to 60 are a loop of 100 bytes that holds the page boundary: it moves past it by whole lines.
    let g = nops_with_loop(100, 60, 24);
    assert_eq(lu::keep_pad(g[0..g.len()], 0x2000 - 200, 4, 0), 56);
    assert_eq(lu::keep_pad(g[0..g.len()], 0x2000 - 200, 4, 64), 64);
}

// A little-endian value of `n` bytes at `at` of the bytes `b`.
const fn le(b: str, at: usize, n: usize) u64 {
    let mut v: u64 = 0;
    for k in 0..n {
        v |= b.byte_at(at + k) as u64 << (8 * k) as u64;
    }
    return v;
}

// The start and end addresses of each function of arm64 image `b`, a Mach-O or ELF executable, into `out`
// (start << 32 | end, sorted); false when `b` is neither. A Mach-O function ends where the next symbol of
// its section starts.
fn function_ranges(b: str, out: &mut Vector<u64>) bool {
    if le(b, 0, 4) == 0xFEEDFACF && le(b, 4, 4) == 0x0100000C {
        let mut at: usize = 32;
        let mut starts = Vector::<u64>::new();
        for _ in 0..le(b, 16, 4) as usize {
            if le(b, at, 4) == 2 {
                let (symoff, nsyms) = (le(b, at + 8, 4) as usize, le(b, at + 12, 4) as usize);
                for k in 0..nsyms {
                    let y = symoff + 16 * k;
                    // A symbol defined in section 1, the code; no debugger entry.
                    if (le(b, y + 4, 1) & 0xEE) == 0x0E && le(b, y + 5, 1) == 1 {
                        starts.push(le(b, y + 8, 8));
                    }
                }
            }
            at += le(b, at + 4, 4) as usize;
        }
        starts.sort();
        for k in 1..starts.len() {
            if starts[k] != starts[k - 1] {
                out.push((starts[k - 1] & 0xFFFFFFFF) << 32 | starts[k] & 0xFFFFFFFF);
            }
        }
        return true;
    }
    if le(b, 0, 4) == 0x464C457F && le(b, 18, 2) == 183 {
        let (shoff, shsize, shnum) = (le(b, 0x28, 8) as usize, le(b, 0x3A, 2) as usize, le(b, 0x3C, 2) as usize);
        for k in 0..shnum {
            let sh = shoff + k * shsize;
            if le(b, sh + 4, 4) != 2 {
                continue;
            }
            let (off, size) = (le(b, sh + 0x18, 8) as usize, le(b, sh + 0x20, 8) as usize);
            for q in 0..size / 24 {
                let y = off + 24 * q;
                // A function with a size.
                if (le(b, y + 4, 1) & 0xF) == 2 && le(b, y + 16, 8) != 0 {
                    let a = le(b, y + 8, 8);
                    out.push((a & 0xFFFFFFFF) << 32 | a + le(b, y + 16, 8) & 0xFFFFFFFF);
                }
            }
        }
        out.sort();
        return true;
    }
    return false;
}

// Three thousand functions of a few instructions each, linked for arm64: none of at most 128 bytes holds
// a 4096-byte boundary between two of its instructions, and the program runs.
@test(timeout = 300)
fn the_link_keeps_short_functions_off_page_boundaries() {
    if ARCH != Arch::AArch64 || cli::on_wasm() {
        return;
    }
    let mut src = String::new();
    let mut want: i64 = 1;
    for k in 0..3000 {
        src.format_into("@noinline\nfn f{}(x: i64) i64 {{\n    return x * 3 + {};\n}}\n\n", k, k);
        want = want * 3 + k as i64 & 0xFFFF;
    }
    // A table keeps them: the link drops a function nothing names.
    src.push_str("static mut TABLE: [fn(i64) i64; 3000] = [");
    for k in 0..3000 {
        src.format_into("f{}, ", k);
    }
    src.push_str("];\n\nfn main() i32 {\n    let mut s: i64 = 1;\n    for k in 0..3000usize {\n");
    src.push_str("        let f = unsafe TABLE[k];\n        s = f(s) & 0xFFFF;\n    }\n");
    src.format_into("    return if s == {} {{ 0 }} else {{ 1 }};\n}}\n", want);
    let p = cli::proj_new();
    p.mkfile("main.spc", &src);
    let exe = format("{}/keep{}", p.dir(), unsafe str::from_cstr(cli::binext()));
    let a = format("build main.spc -O2 -o \"{}\"", exe.as_str());
    assert(cli::superc_in(p.dir(), &a).ok(), "the build");
    let img = loader::read_file(&exe).unwrap();
    let mut fns = Vector::<u64>::new();
    if !function_ranges(&img, &mut fns) {
        return; // no arm64 image: the rule is arm64's
    }
    let mut short: u32 = 0;
    for k in 0..fns.len() {
        let (lo, hi) = (fns[k] >> 32, fns[k] & 0xFFFFFFFF);
        if hi - lo > 128 {
            continue;
        }
        short += 1;
        // The first boundary after the function's first instruction is at its end or after.
        assert((lo | 4095) + 1 >= hi, format("a function at {} to {} holds a boundary", lo, hi).as_str());
    }
    assert(short >= 3000, "the image names its functions");
    // A Mach-O image names the SDK it was linked with, as the SDK's settings give its version.
    let mut sdk = String::new();
    let t = tgt::target_of(tgt::axis_index("macos", false), tgt::axis_index("aarch64", true)).unwrap();
    if le(&img, 0, 4) == 0xFEEDFACF && ct::apple_sdk(&t, &mut sdk) {
        let settings = lu::read(format("{}/SDKSettings.json", sdk.as_str()).as_str());
        if settings.is_some() {
            let v = lu::sdk_settings_version(settings.unwrap().as_slice());
            assert(v > 0x000C0000, "the SDK's version");
            assert_eq(macho_sdk(&img), v);
        }
    }
    let mut run = format("\"{}\"", exe.as_str());
    assert_eq(cli::run_with(run.cstr(), null, null, null, ""), 0);
}

// The SDK version of Mach-O image `b` (LC_BUILD_VERSION), 0 without one.
const fn macho_sdk(b: str) u32 {
    let mut at: usize = 32;
    for _ in 0..le(b, 16, 4) as usize {
        if le(b, at, 4) == 0x32 {
            return le(b, at + 16, 4) as u32;
        }
        at += le(b, at + 4, 4) as usize;
    }
    return 0;
}

// The version word of settings text `s`.
fn settings_version(s: str) u32 {
    let mut b = Vector::<u8>::new();
    for i in 0..s.len() {
        b.push(s.byte_at(i));
    }
    return lu::sdk_settings_version(b[0..b.len()]);
}

// The version an Apple SDK's settings name becomes the Mach-O version word of an image linked with it
// (`link::util::sdk_settings_version`): major, minor and patch, 0 when the settings name none.
@test
fn an_sdks_settings_give_its_version() {
    let s = "{\"DisplayName\":\"macOS 27.2\",\"VersionMap\":{},\"Version\":\"27.2\",\"CanonicalName\":\"macosx27.2\"}";
    assert_eq(settings_version(s), 0x001B0200);
    let t = "{ \"Version\" : \"14.5.1\" }";
    assert_eq(settings_version(t), 0x000E0501);
    let u = "{\"Version\":\"15\"}";
    assert_eq(settings_version(u), 0x000F0000);
    let none = "{\"VersionMap\":{}}";
    assert_eq(settings_version(none), 0);
    let odd = "{\"Version\":15}";
    assert_eq(settings_version(odd), 0);
}

// Assemble `text` as an arm64 ELF object, mark `weak_name` weak when non-empty, and write it to `path`.
fn write_elf_obj(path: str, text: str, weak_name: str) {
    let mut o = ob::Obj::new();
    let mut a = asmr::Asm::new(asmr::ISA_A64, asmr::FMT_ELF);
    assert(a.module(&mut o, text), a.err.as_str());
    if weak_name.len() != 0 {
        for k in 0..o.syms.len() {
            if o.name_of(k as u32) == weak_name {
                o.syms.index_mut(k).flags |= ob::SF_WEAK;
            }
        }
    }
    let mut bytes = Vector::<u8>::new();
    telf::write(&o, true, 0, &mut bytes);
    assert(fs::publish(path, &bytes).is_ok(), path);
}

// The own ELF linker reports undefined and duplicate strong symbols by name, and resolves a strong
// definition over a weak one regardless of object order.
@test
fn own_linker_checks_undefined_duplicate_and_weak_symbols() {
    let p = cli::proj_new();
    let dir = p.dir();
    let empty_libc = ar_of([]);
    assert(fs::publish(format("{}/libc.a", dir).as_str(), &empty_libc).is_ok(), "stub libc archive");
    let mut u_dirs = Vector::<String>::new();
    u_dirs.push(String::from_str(dir));
    let u_path = format("{}/undef.o", dir);
    write_elf_obj(&u_path, ".text\n.globl main\nmain:\n    bl sc_missing_sym_xyz\n    ret\n", "");
    let mut u_objs = Vector::<String>::new();
    u_objs.push(u_path);
    let u_opts = lelf::Opts {
        out: format("{}/undef_out", dir),
        kind: lelf::K_EXE,
        objs: u_objs,
        libs: Vector::<String>::new(),
        dirs: u_dirs,
        sysroot: String::new(),
        a64: true,
        strip: false,
        soname: String::new(),
        gc: false,
        fold: false,
        exports: None,
        mem: null,
        jobs: 1,
    };
    let mut err = String::new();
    assert(!lelf::link(&u_opts, &mut err), "undefined symbol fails");
    assert(err.as_str().contains("undefined symbol") && err.as_str().contains("sc_missing_sym_xyz"), err.as_str());

    let d1_path = format("{}/dup1.o", dir);
    let d2_path = format("{}/dup2.o", dir);
    write_elf_obj(&d1_path, ".text\n.globl sc_dup_sym_xyz\nsc_dup_sym_xyz:\n    ret\n", "");
    write_elf_obj(&d2_path, ".text\n.globl sc_dup_sym_xyz\nsc_dup_sym_xyz:\n    ret\n", "");
    let mut d_objs = Vector::<String>::new();
    d_objs.push(d1_path);
    d_objs.push(d2_path);
    let mut d_dirs = Vector::<String>::new();
    d_dirs.push(String::from_str(dir));
    let d_opts = lelf::Opts {
        out: format("{}/dup.so", dir),
        kind: lelf::K_SHARED,
        objs: d_objs,
        libs: Vector::<String>::new(),
        dirs: d_dirs,
        sysroot: String::new(),
        a64: true,
        strip: false,
        soname: String::new(),
        gc: false,
        fold: false,
        exports: None,
        mem: null,
        jobs: 1,
    };
    err.clear();
    assert(!lelf::link(&d_opts, &mut err), "duplicate strong symbol fails");
    assert(err.as_str().contains("duplicate symbol") && err.as_str().contains("sc_dup_sym_xyz"), err.as_str());

    let w_path = format("{}/weak.o", dir);
    let s_path = format("{}/strong.o", dir);
    write_elf_obj(
        &w_path,
        ".text\n.globl weak_marker\nweak_marker:\n    nop\n.globl sym_ov\nsym_ov:\n    ret\n",
        "sym_ov",
    );
    write_elf_obj(
        &s_path,
        ".text\n.globl strong_marker\nstrong_marker:\n    nop\n.globl sym_ov\nsym_ov:\n    ret\n",
        "",
    );
    for order in 0..2 {
        let mut ws_objs = Vector::<String>::new();
        if order == 0 {
            ws_objs.push(w_path.clone());
            ws_objs.push(s_path.clone());
        } else {
            ws_objs.push(s_path.clone());
            ws_objs.push(w_path.clone());
        }
        let so_path = format("{}/ov_{}.so", dir, order);
        let mut ws_dirs = Vector::<String>::new();
        ws_dirs.push(String::from_str(dir));
        let ws_opts = lelf::Opts {
            out: so_path.clone(),
            kind: lelf::K_SHARED,
            objs: ws_objs,
            libs: Vector::<String>::new(),
            dirs: ws_dirs,
            sysroot: String::new(),
            a64: true,
            strip: false,
            soname: String::new(),
            gc: false,
            fold: false,
            exports: None,
            mem: null,
            jobs: 1,
        };
        err.clear();
        assert(lelf::link(&ws_opts, &mut err), err.as_str());
        let img = loader::read_file(&so_path).unwrap();
        let (mut ov, mut sm, mut wm) = (Vector::<u64>::new(), Vector::<u64>::new(), Vector::<u64>::new());
        assert(symbol_addrs(&img, "sym_ov", &mut ov), "shared image has symbol table");
        symbol_addrs(&img, "strong_marker", &mut sm);
        symbol_addrs(&img, "weak_marker", &mut wm);
        assert(ov.len() == 1 && sm.len() == 1 && wm.len() == 1, "each symbol defined once");
        assert_eq(ov[0], sm[0] + 4);
        assert(ov[0] != wm[0] + 4, "strong overrides weak");
    }
}

// Wasm code relocation LEB128 unpadding + call-frequency function index sorting: `hot` (defined after
// `cold` but called 5x vs 1x) receives a lower function index than `cold`, code calls emit minimal
// unpadded LEB128 immediates, and the module runs cleanly under wasmtime.
@test
fn wasm_leb_unpad_and_freq_sort_shrinks_and_runs() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        "@noinline\n@export(\"cold_fn\")\nfn cold_fn(x: i32) i32 {\n    return x + 7;\n}\n@noinline\n@export(\"hot_fn\")\nfn hot_fn(x: i32) i32 {\n    return x * 3 + 1;\n}\nfn main(args: Vector<str>) i32 {\n    let z = (args.len() > 1000) as i32;\n    let mut s: i32 = 0;\n    s += hot_fn(z + 1);\n    s += hot_fn(z + 2);\n    s += hot_fn(z + 3);\n    s += hot_fn(z + 4);\n    s += hot_fn(z + 5);\n    s += cold_fn(z + 1);\n    return s - 58;\n}\n",
    );
    let out = format("{}/out.wasm", p.dir());
    let a = format("build main.spc -O2 --target=wasm -o \"{}\"", out.as_str());
    assert(cli::superc_in(p.dir(), &a).ok(), "wasm build");
    let raw = loader::read_file(&out).unwrap();
    let rs = raw.as_str();
    let raw_vec = lu::read(&out).unwrap();
    let bytes = raw_vec.as_slice();
    assert(
        bytes.len() > 8 && bytes[0] == 0x00 && bytes[1] == 0x61 && bytes[2] == 0x73 && bytes[3] == 0x6d,
        "wasm magic",
    );
    let mut pos: usize = 8;
    let mut code_lo: usize = 0;
    let mut code_hi: usize = 0;
    let mut hot_idx: u64 = u64::MAX;
    let mut cold_idx: u64 = u64::MAX;
    while pos < bytes.len() {
        let id = bytes[pos];
        pos += 1;
        let slen = lu::read_uleb(bytes, &mut pos) as usize;
        let end = pos + slen;
        if id == 10 {
            code_lo = pos;
            code_hi = end;
        } else if id == 0 {
            let mut q = pos;
            let nlen = lu::read_uleb(bytes, &mut q) as usize;
            if q + nlen <= end && rs.slice(q, q + nlen) == "name" {
                q += nlen;
                while q < end {
                    let sub_id = bytes[q];
                    q += 1;
                    let sub_len = lu::read_uleb(bytes, &mut q) as usize;
                    let sub_end = q + sub_len;
                    if sub_id == 1 {
                        let cnt = lu::read_uleb(bytes, &mut q);
                        for _ in 0..cnt {
                            let idx = lu::read_uleb(bytes, &mut q);
                            let flen = lu::read_uleb(bytes, &mut q) as usize;
                            let fnm = rs.slice(q, q + flen);
                            if fnm == "hot_fn" {
                                hot_idx = idx;
                            } else if fnm == "cold_fn" {
                                cold_idx = idx;
                            }
                            q += flen;
                        }
                    }
                    q = sub_end;
                }
            }
        }
        pos = end;
    }
    assert(hot_idx != u64::MAX && cold_idx != u64::MAX, "found hot and cold in name section");
    assert(hot_idx < cold_idx, "more frequently called hot receives lower function index than cold");
    assert(hot_idx < 128 && code_hi > code_lo, "hot index fits in 1-byte LEB128");
    // Count unpadded 2-byte `call <hot_idx>` sequences (`0x10 <hot_idx>` with high bit 0) in code section.
    let mut short_calls: u32 = 0;
    for i in code_lo..code_hi - 1 {
        if bytes[i] == 0x10 && bytes[i + 1] == hot_idx as u8 {
            short_calls += 1;
        }
    }
    assert(short_calls >= 5, "all 5 calls to hot use minimal unpadded 1-byte LEB128");
    if cli::run_with("wasmtime --version", null, null, null, "") == 0 {
        let comp = if ARCH == Arch::X86_64 {
            "-C compiler=winch "
        } else {
            ""
        };
        let mut run = format("wasmtime run {}\"{}\"", comp, out.as_str());
        assert_eq(cli::run_with(run.cstr(), null, null, null, ""), 0);
    }
}

@test
fn wasm_inline_overlap_copy_runs_under_wasmtime() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        "extern \"C\" {\n    fn memmove(dst: *mut u8, src: *const u8, n: usize) *mut u8;\n}\n@noinline\nfn check_move(n: usize, shift: usize, forward: bool) i32 {\n    let mut buf: [u8; 160] = [0; 160];\n    let mut exp: [u8; 160] = [0; 160];\n    for i in 0..160usize {\n        buf[i] = ((i * 37 + 13) & 0xFF) as u8;\n        exp[i] = buf[i];\n    }\n    let dst_off = if forward { shift } else { 0usize };\n    let src_off = if forward { 0usize } else { shift };\n    for i in 0..n {\n        exp[dst_off + i] = ((src_off + i) * 37 + 13 & 0xFF) as u8;\n    }\n    unsafe {\n        let d = &mut buf[dst_off] as *mut u8;\n        let s = &buf[src_off] as *const u8;\n        switch n {\n            3 => { let _ = memmove(d, s, 3); },\n            7 => { let _ = memmove(d, s, 7); },\n            15 => { let _ = memmove(d, s, 15); },\n            16 => { let _ = memmove(d, s, 16); },\n            24 => { let _ = memmove(d, s, 24); },\n            31 => { let _ = memmove(d, s, 31); },\n            48 => { let _ = memmove(d, s, 48); },\n            63 => { let _ = memmove(d, s, 63); },\n            64 => { let _ = memmove(d, s, 64); },\n            72 => { let _ = memmove(d, s, 72); },\n            127 => { let _ = memmove(d, s, 127); },\n            _ => { let _ = memmove(d, s, 128); },\n        }\n    }\n    for i in 0..160usize {\n        if buf[i] != exp[i] {\n            return (i + 1) as i32;\n        }\n    }\n    return 0;\n}\nfn main(args: Vector<str>) i32 {\n    let _ = args.len();\n    let sizes: [usize; 12] = [3, 7, 15, 16, 24, 31, 48, 63, 64, 72, 127, 128];\n    for s in sizes {\n        let r1 = check_move(s, 1, true);\n        if r1 != 0 { return r1; }\n        let r2 = check_move(s, 1, false);\n        if r2 != 0 { return r2 + 100; }\n        let r3 = check_move(s, 5, true);\n        if r3 != 0 { return r3 + 200; }\n        let r4 = check_move(s, 5, false);\n        if r4 != 0 { return r4 + 300; }\n    }\n    return 0;\n}\n",
    );
    let out = format("{}/overlap.wasm", p.dir());
    let a = format("build main.spc -O2 --target=wasm -o \"{}\"", out.as_str());
    assert(cli::superc_in(p.dir(), &a).ok(), "wasm overlap build");
    if cli::run_with("wasmtime --version", null, null, null, "") == 0 {
        let comp = if ARCH == Arch::X86_64 {
            "-C compiler=winch "
        } else {
            ""
        };
        let mut run = format("wasmtime run {}\"{}\"", comp, out.as_str());
        assert_eq(cli::run_with(run.cstr(), null, null, null, ""), 0);
    }
}

@test
fn wasm_inline_mulo64_runs_under_wasmtime() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        "@noinline\nfn smul(a: i64, b: i64) i32 {\n    let (v, ov) = a.overflowing_mul(b);\n    let _ = v;\n    return if ov { 1 } else { 0 };\n}\n@noinline\nfn umul(a: u64, b: u64) i32 {\n    let (v, ov) = a.overflowing_mul(b);\n    let _ = v;\n    return if ov { 1 } else { 0 };\n}\nfn main(args: Vector<str>) i32 {\n    let _ = args.len();\n    let min64: i64 = i64::MIN;\n    let max64: i64 = i64::MAX;\n    if smul(0, min64) != 0 { return 1; }\n    if smul(min64, 0) != 0 { return 2; }\n    if smul(-1, min64) != 1 { return 3; }\n    if smul(min64, -1) != 1 { return 4; }\n    if smul(-2147483648, -2147483648) != 0 { return 5; }\n    if smul(2147483647, 2147483647) != 0 { return 6; }\n    if smul(-1, -2147483649) != 0 { return 7; }\n    if smul(max64, 2) != 1 { return 8; }\n    if smul(3037000499, 3037000499) != 0 { return 9; }\n    if smul(3037000500, 3037000500) != 1 { return 10; }\n    if umul(0, u64::MAX) != 0 { return 11; }\n    if umul(u64::MAX, 0) != 0 { return 12; }\n    if umul(u64::MAX, 1) != 0 { return 13; }\n    if umul(u64::MAX, 2) != 1 { return 14; }\n    if umul(0xFFFFFFFFu64, 0xFFFFFFFFu64) != 0 { return 15; }\n    if umul(0x100000000u64, 0x100000000u64) != 1 { return 16; }\n    return 0;\n}\n",
    );
    let out = format("{}/mulo64.wasm", p.dir());
    let a = format("build main.spc -O2 --target=wasm -o \"{}\"", out.as_str());
    assert(cli::superc_in(p.dir(), &a).ok(), "wasm mulo64 build");
    if cli::run_with("wasmtime --version", null, null, null, "") == 0 {
        let comp = if ARCH == Arch::X86_64 {
            "-C compiler=winch "
        } else {
            ""
        };
        let mut run = format("wasmtime run {}\"{}\"", comp, out.as_str());
        assert_eq(cli::run_with(run.cstr(), null, null, null, ""), 0);
    }
}

// `ElfScratch` / `CoffScratch` reuse across objects emits byte-identical output to fresh writers,
// ELF `code_order` keeps `.text.hot` / `.text` / `.text.unlikely` ordered independently, and
// COFF emits `.text$h` / `.text` / `.text$u` buckets cleanly.
@test
fn scratch_writers_and_hot_warm_cold_text_ordering() {
    let mut o1 = ob::Obj::new();
    let s_hot = o1.named(".text.hot", true);
    let s_cold = o1.named(".text.unlikely", true);
    let k_cold = o1.sym("cold_fn");
    let k_warm = o1.sym("warm_fn");
    let k_hot = o1.sym("hot_fn");
    o1.define(k_cold, s_cold, 2, 4, ob::SF_GLOBAL | ob::SF_FUNC);
    o1.put(s_cold, [0xC0u8, 0x03, 0x5F, 0xD6]);
    o1.define(k_warm, ob::S_TEXT, 2, 4, ob::SF_GLOBAL | ob::SF_FUNC);
    o1.put(ob::S_TEXT, [0xC0u8, 0x03, 0x5F, 0xD6]);
    o1.define(k_hot, s_hot, 2, 4, ob::SF_GLOBAL | ob::SF_FUNC);
    o1.put(s_hot, [0xC0u8, 0x03, 0x5F, 0xD6]);
    o1.calls.push(ob::OCall { from: k_hot, to: k_cold, w: 64 });
    let mut esc = telf::ElfScratch::new();
    let mut b_fresh = Vector::<u8>::new();
    let mut b_pool1 = Vector::<u8>::new();
    let mut b_pool2 = Vector::<u8>::new();
    telf::write(&o1, true, ob::SPLIT_FUNCS, &mut b_fresh);
    telf::write_with(&o1, true, ob::SPLIT_FUNCS, &mut b_pool1, &mut esc);
    telf::write_with(&o1, true, ob::SPLIT_FUNCS, &mut b_pool2, &mut esc);
    assert_eq(b_fresh.as_slice(), b_pool1.as_slice());
    assert_eq(b_fresh.as_slice(), b_pool2.as_slice());

    let mut o2 = ob::Obj::new();
    let c_hot = o2.named(".text$h", true);
    let c_cold = o2.named(".text$u", true);
    let kc_cold = o2.sym("cold_win");
    let kc_warm = o2.sym("warm_win");
    let kc_hot = o2.sym("hot_win");
    o2.define(kc_cold, c_cold, 4, 1, ob::SF_GLOBAL | ob::SF_FUNC);
    o2.put(c_cold, [0xC3u8]);
    o2.define(kc_warm, ob::S_TEXT, 4, 1, ob::SF_GLOBAL | ob::SF_FUNC);
    o2.put(ob::S_TEXT, [0xC3u8]);
    o2.define(kc_hot, c_hot, 4, 1, ob::SF_GLOBAL | ob::SF_FUNC);
    o2.put(c_hot, [0xC3u8]);
    let mut csc = coff::CoffScratch::new();
    let mut c_fresh = Vector::<u8>::new();
    let mut c_pool1 = Vector::<u8>::new();
    let mut c_pool2 = Vector::<u8>::new();
    coff::write(&o2, ob::SPLIT_FUNCS, &mut c_fresh);
    coff::write_with(&o2, ob::SPLIT_FUNCS, &mut c_pool1, &mut csc);
    coff::write_with(&o2, ob::SPLIT_FUNCS, &mut c_pool2, &mut csc);
    assert_eq(c_fresh.as_slice(), c_pool1.as_slice());
    assert_eq(c_fresh.as_slice(), c_pool2.as_slice());
    let bs = c_fresh.as_slice();
    for sec in [".text$h", ".text$u"] {
        let mut found = false;
        if bs.len() >= sec.len() {
            for i in 0..bs.len() - sec.len() + 1 {
                let mut eq = true;
                for j in 0..sec.len() {
                    if bs[i + j] != sec.byte_at(j) {
                        eq = false;
                        break;
                    }
                }
                if eq {
                    found = true;
                    break;
                }
            }
        }
        assert(found, "COFF hot/cold text sections emitted");
    }
}

fn short_coff_import(sym: str, dll: str) Vector<u8> {
    let mut imp = Vector::<u8>::new();
    let names_len = sym.len() + 1 + dll.len() + 1;
    for v in [0u16, 0xFFFF, 0, 0x8664] {
        ob::w16(&mut imp, v);
    }
    ob::w32(&mut imp, 0);
    ob::w32(&mut imp, names_len as u32);
    ob::w16(&mut imp, 0);
    ob::w16(&mut imp, 0x4);
    for c in sym.bytes() {
        imp.push(c);
    }
    imp.push(0);
    for c in dll.bytes() {
        imp.push(c);
    }
    imp.push(0);
    return imp;
}

// COFF splitting (`SPLIT_FUNCS`) splits `.text$h` and `.text$u` into per-symbol COMDAT sections so
// weak panic thunks (`SF_WEAK`) in `.text$u` receive `IMAGE_COMDAT_SELECT_ANY` (2) and deduplicate
// across objects during PE linking even when preceded by other cold symbols in `.text$u`.
@test
fn coff_splits_hot_cold_text_and_pe_deduplicates_weak_comdats() {
    let mut o1 = ob::Obj::new();
    let s1_hot = o1.named(".text$h", true);
    let s1_cold = o1.named(".text$u", true);
    let k1_hot_a = o1.sym("hot_a");
    let k1_hot_b = o1.sym("hot_b");
    let k1_cold = o1.sym("cold_a");
    let k1_weak = o1.sym("__sc_pk.shared_msg");
    let k1_fn = o1.sym("fn_a");
    o1.define(k1_hot_a, s1_hot, 4, 1, ob::SF_GLOBAL | ob::SF_FUNC);
    o1.put(s1_hot, [0xC3u8]);
    o1.define(k1_hot_b, s1_hot, 4, 1, ob::SF_GLOBAL | ob::SF_FUNC);
    o1.put(s1_hot, [0xC3u8]);
    o1.define(k1_cold, s1_cold, 4, 1, ob::SF_GLOBAL | ob::SF_FUNC);
    o1.put(s1_cold, [0xC3u8]);
    o1.define(k1_weak, s1_cold, 4, 1, ob::SF_FUNC | ob::SF_GLOBAL | ob::SF_HIDDEN | ob::SF_WEAK);
    o1.put(s1_cold, [0xC3u8]);
    o1.define(k1_fn, ob::S_TEXT, 4, 5, ob::SF_GLOBAL | ob::SF_FUNC);
    o1.put(ob::S_TEXT, [0xE9u8, 0, 0, 0, 0]);
    o1.reloc(ob::S_TEXT, 2, 1, k1_weak, -4); // R_PLT32

    let mut obj1 = Vector::<u8>::new();
    coff::write(&o1, ob::SPLIT_FUNCS, &mut obj1);
    let b1 = obj1.as_slice();
    let nsec = lu::r16(b1, 2) as usize;
    let symoff = lu::r32(b1, 8) as usize;
    let nsym = lu::r32(b1, 12) as usize;
    let stroff = symoff + 18 * nsym;
    assert_eq(nsec, 5usize);
    for s in 0..nsec {
        let fl = lu::r32(b1, 20 + 40 * s + 36);
        assert((fl & coff::SCN_LNK_COMDAT) != 0, "split .text$h/.text$u section is COMDAT");
    }
    let mut weak_sel: u8 = 0;
    let mut cold_sel: u8 = 0;
    let mut i: usize = 0;
    while i < nsym {
        let e = symoff + 18 * i;
        let cls = b1[e + 16];
        let sec = lu::r16(b1, e + 12) as usize;
        let naux = b1[e + 17] as usize;
        if cls == 2 && sec > 0 {
            let nm = if lu::r32(b1, e) == 0 {
                lu::cstr(b1, stroff + lu::r32(b1, e + 4) as usize)
            } else {
                lu::cstr(b1[e..e + 8], 0)
            };
            let sec_sym = symoff + 18 * 2 * (sec - 1);
            let sel = b1[sec_sym + 18 + 14];
            if nm == "__sc_pk.shared_msg" {
                weak_sel = sel;
            } else if nm == "cold_a" {
                cold_sel = sel;
            }
        }
        i += 1 + naux;
    }
    assert_eq(weak_sel, 2u8);
    assert_eq(cold_sel, 1u8);

    let mut o2 = ob::Obj::new();
    let s2_cold = o2.named(".text$u", true);
    let k2_weak = o2.sym("__sc_pk.shared_msg");
    let k2_cold = o2.sym("cold_b");
    let k2_fn = o2.sym("fn_b");
    o2.define(k2_weak, s2_cold, 4, 1, ob::SF_FUNC | ob::SF_GLOBAL | ob::SF_HIDDEN | ob::SF_WEAK);
    o2.put(s2_cold, [0xC3u8]);
    o2.define(k2_cold, s2_cold, 4, 1, ob::SF_GLOBAL | ob::SF_FUNC);
    o2.put(s2_cold, [0xC3u8]);
    o2.define(k2_fn, ob::S_TEXT, 4, 5, ob::SF_GLOBAL | ob::SF_FUNC);
    o2.put(ob::S_TEXT, [0xE9u8, 0, 0, 0, 0]);
    o2.reloc(ob::S_TEXT, 2, 1, k2_weak, -4);
    let mut obj2 = Vector::<u8>::new();
    coff::write(&o2, ob::SPLIT_FUNCS, &mut obj2);

    let p = cli::proj_new();
    let dir = p.dir();
    let p1 = format("{}/a.o", dir);
    let p2 = format("{}/b.o", dir);
    assert(fs::publish(&p1, &obj1).is_ok(), "write a.o");
    assert(fs::publish(&p2, &obj2).is_ok(), "write b.o");
    let k32 = ar_of([("k32.o", short_coff_import("ExitProcess", "kernel32.dll"))]);
    let ucrt = ar_of(
        [
            ("u0.o", short_coff_import("_initialize_onexit_table", "ucrtbase.dll")),
            ("u1.o", short_coff_import("_register_onexit_function", "ucrtbase.dll")),
            ("u2.o", short_coff_import("_execute_onexit_table", "ucrtbase.dll")),
        ],
    );
    assert(fs::publish(format("{}/libkernel32.a", dir).as_str(), &k32).is_ok(), "stub kernel32");
    assert(fs::publish(format("{}/libucrtbase.a", dir).as_str(), &ucrt).is_ok(), "stub ucrtbase");
    let mut objs = Vector::<String>::new();
    objs.push(p1);
    objs.push(p2);
    let mut dirs = Vector::<String>::new();
    dirs.push(String::from_str(dir));
    let out = format("{}/out.dll", dir);
    let opts = pe::Opts {
        out: out.clone(),
        shared: true,
        objs: objs,
        libs: Vector::<String>::new(),
        dirs: dirs,
        strip: false,
        stack: 0,
        gc: true,
        fold: true,
        exports: None,
        jobs: 1,
    };
    let mut err = String::new();
    assert(pe::link(&opts, &mut err), err.as_str());
}

// Post-link Wasm bytecode peephole: folds constants, turns `local.set X; local.get X` into
// `local.tee X`, inverts `i32.lt_s; i32.eqz` into `i32.ge_s`, drops dead code after `return`,
// strips redundant trailing `return`, and prunes unused locals.
@test
fn wasm_peephole_folds_constants_and_prunes_dead_locals() {
    let mut body = Vector::<u8>::new();
    // 2 declared locals: local 1 (i32, unused) and local 2 (i32, used); nparams = 1 (param 0).
    body.extend_from_slice([2u8, 1u8, tw::I32, 1u8, tw::I32]);
    // i32.const 10; i32.const 32; i32.add -> i32.const 42
    body.extend_from_slice([tw::I32_CONST, 10u8, tw::I32_CONST, 32u8, tw::I32_ADD]);
    // local.set 2; local.get 2 -> local.tee 1 (after pruning unused local 1!)
    body.extend_from_slice([tw::LOCAL_SET, 2u8, tw::LOCAL_GET, 2u8]);
    // local.get 0; i32.lt_s; i32.eqz -> local.get 0; i32.ge_s
    body.extend_from_slice([tw::LOCAL_GET, 0u8, tw::I32_LT_S, tw::I32_EQZ]);
    // return; i32.const 99; drop; end -> end (dead code + trailing return dropped)
    body.extend_from_slice([tw::RETURN, tw::I32_CONST, 99u8, tw::DROP, tw::END]);
    let orig_len = body.len();
    lwasm::peephole_wasm_body(&mut body, 1);
    assert(body.len() < orig_len, "peephole shrinks body");
    // Expected: 1 group of 1 i32 local (`01 01 7F`), `i32.const 42` (`41 2A`), `local.tee 1` (`22 01`),
    // `local.get 0` (`20 00`), `i32.ge_s` (`4E`), `end` (`0B`).
    let want: [u8; 11] = [1, 1, tw::I32, tw::I32_CONST, 42, tw::LOCAL_TEE, 1, tw::LOCAL_GET, 0, tw::I32_GE_S, tw::END];
    assert_eq(body.as_slice(), want[0..11]);
}

@test
fn elf_splits_text_hot_and_unlikely_per_function() {
    let mut o = ob::Obj::new();
    let s_hot = o.named(".text.hot", true);
    let s_cold = o.named(".text.unlikely", true);
    let ha = o.sym("hot_a");
    let hb = o.sym("hot_b");
    let ca = o.sym("cold_a");
    let cb = o.sym("cold_b");
    o.define(ha, s_hot, 2, 4, ob::SF_GLOBAL | ob::SF_FUNC);
    o.put(s_hot, [0xC0u8, 0x03, 0x5F, 0xD6]);
    o.define(hb, s_hot, 2, 4, ob::SF_GLOBAL | ob::SF_FUNC);
    o.put(s_hot, [0xC0u8, 0x03, 0x5F, 0xD6]);
    o.define(ca, s_cold, 2, 4, ob::SF_GLOBAL | ob::SF_FUNC);
    o.put(s_cold, [0xC0u8, 0x03, 0x5F, 0xD6]);
    o.define(cb, s_cold, 2, 4, ob::SF_GLOBAL | ob::SF_FUNC);
    o.put(s_cold, [0xC0u8, 0x03, 0x5F, 0xD6]);
    let mut elf = Vector::<u8>::new();
    telf::write(&o, true, ob::SPLIT_FUNCS, &mut elf);
    let bs = elf.as_slice();
    for want in [".text.hot.hot_a", ".text.hot.hot_b", ".text.unlikely.cold_a", ".text.unlikely.cold_b"] {
        let mut found = false;
        if bs.len() >= want.len() {
            for i in 0..bs.len() - want.len() + 1 {
                let mut eq = true;
                for j in 0..want.len() {
                    if bs[i + j] != want.byte_at(j) {
                        eq = false;
                        break;
                    }
                }
                if eq {
                    found = true;
                    break;
                }
            }
        }
        assert(found, want);
    }
}

// Shared `lu::CallBuckets` orders each bucket independently, ELF `code_order` falls back to static
// direct call relocations when an object has no `ob::CALLS_ELF` section, and ICF-folded call targets
// remap to their canonical surviving section so caller/callee clustering is preserved.
@test
fn call_buckets_icf_remap_and_static_reloc_fallback() {
    // 1. Direct `lu::CallBuckets`: 2 buckets `{0, 2}` (`0 -> 2`) and `{1, 3}` (`3 -> 1`).
    let mut bkt = Vector::<u32>::new();
    bkt.push(0);
    bkt.push(1);
    bkt.push(0);
    bkt.push(1);
    let mut cb = lu::CallBuckets::new(4, 2, bkt);
    cb.edge(0, 16, 2, 16, 100);
    cb.edge(3, 16, 1, 16, 100);
    let mut text = Vector::<bool>::new();
    for _ in 0..4 {
        text.push(true);
    }
    let seq = cb.seq(&text);
    assert_eq(seq.len(), 4);
    assert(seq[0] == 0 && seq[1] == 2, "bucket 0 orders caller 0 before callee 2");
    assert(seq[2] == 3 && seq[3] == 1, "bucket 1 orders caller 3 before callee 1");
    let rank = cb.rank();
    assert(rank[0] < rank[2], "rank preserves bucket 0 call order");
    assert(rank[3] < rank[1], "rank preserves bucket 1 call order");

    let p = cli::proj_new();
    let dir = p.dir();
    let empty_libc = ar_of([]);
    assert(fs::publish(format("{}/libc.a", dir).as_str(), &empty_libc).is_ok(), "stub libc archive");
    let mut err = String::new();

    // 2. Static call-relocation fallback: no `o.calls` (`ob::CALLS_ELF` omitted).
    // Input order: `caller`, 516B `cold_pad`, `callee`. `caller` calls `callee` via `bl`.
    let mut o_fb = ob::Obj::new();
    let k_caller = o_fb.sym("fb_caller");
    let k_pad = o_fb.sym("fb_cold_pad");
    let k_callee = o_fb.sym("fb_callee");
    o_fb.define(k_caller, ob::S_TEXT, 2, 8, ob::SF_GLOBAL | ob::SF_FUNC);
    let off_bl = o_fb.secs[ob::S_TEXT as usize].bytes.len() as u32;
    o_fb.put_words(ob::S_TEXT, [0x94000000u32, 0xD65F03C0u32]); // bl 0; ret
    o_fb.reloc(ob::S_TEXT, a64::R_BRANCH26, off_bl, k_callee, 0);
    o_fb.define(k_pad, ob::S_TEXT, 2, 516, ob::SF_GLOBAL | ob::SF_FUNC);
    for _ in 0..128 {
        o_fb.put_words(ob::S_TEXT, [0xD503201Fu32]); // nop
    }
    o_fb.put_words(ob::S_TEXT, [0xD65F03C0u32]); // ret
    o_fb.define(k_callee, ob::S_TEXT, 2, 4, ob::SF_GLOBAL | ob::SF_FUNC);
    o_fb.put_words(ob::S_TEXT, [0xD65F03C0u32]); // ret
    let mut fb_bytes = Vector::<u8>::new();
    telf::write(&o_fb, true, ob::SPLIT_FUNCS, &mut fb_bytes);
    let mut mem_fb = lu::Mem::new();
    mem_fb.objs.insert(String::from_str("fb.o"), fb_bytes);
    let fb_so = format("{}/fb.so", dir);
    let mut fb_objs = Vector::<String>::new();
    fb_objs.push(String::from_str("fb.o"));
    let mut fb_dirs = Vector::<String>::new();
    fb_dirs.push(String::from_str(dir));
    let fb_opts = lelf::Opts {
        out: fb_so.clone(),
        kind: lelf::K_SHARED,
        objs: fb_objs,
        libs: Vector::<String>::new(),
        dirs: fb_dirs,
        sysroot: String::new(),
        a64: true,
        strip: false,
        soname: String::new(),
        gc: false,
        fold: false,
        exports: None,
        mem: &mut mem_fb,
        jobs: 1,
    };
    assert(lelf::link(&fb_opts, &mut err), err.as_str());
    let fb_img = loader::read_file(&fb_so).unwrap();
    let (mut a_caller, mut a_callee) = (Vector::<u64>::new(), Vector::<u64>::new());
    assert(symbol_addrs(&fb_img, "fb_caller", &mut a_caller), "fb_caller present");
    assert(symbol_addrs(&fb_img, "fb_callee", &mut a_callee), "fb_callee present");
    assert(a_caller.len() == 1 && a_callee.len() == 1, "each fallback symbol once");
    let fb_dist = if a_callee[0] >= a_caller[0] {
        a_callee[0] - a_caller[0]
    } else {
        a_caller[0] - a_callee[0]
    };
    assert(fb_dist < 64, "static call reloc fallback clusters caller and callee past 516B cold_pad");

    // 3. ICF-folded call-edge remap: `caller` calls identical local `twin_a` and `twin_b`,
    // separated by 516B `cold_pad`. `o.calls` only records `caller -> twin_b` (folded away).
    let mut o_icf = ob::Obj::new();
    let i_caller = o_icf.sym("icf_caller");
    let i_pad = o_icf.sym("icf_cold_pad");
    let i_ta = o_icf.sym("icf_local_a");
    let i_tb = o_icf.sym("icf_local_b");
    o_icf.define(i_caller, ob::S_TEXT, 2, 12, ob::SF_GLOBAL | ob::SF_FUNC);
    let off_a = o_icf.secs[ob::S_TEXT as usize].bytes.len() as u32;
    o_icf.put_words(ob::S_TEXT, [0x94000000u32]); // bl twin_a
    o_icf.reloc(ob::S_TEXT, a64::R_BRANCH26, off_a, i_ta, 0);
    let off_b = o_icf.secs[ob::S_TEXT as usize].bytes.len() as u32;
    o_icf.put_words(ob::S_TEXT, [0x94000000u32, 0xD65F03C0u32]); // bl twin_b; ret
    o_icf.reloc(ob::S_TEXT, a64::R_BRANCH26, off_b, i_tb, 0);
    o_icf.define(i_pad, ob::S_TEXT, 2, 516, ob::SF_GLOBAL | ob::SF_FUNC);
    for _ in 0..128 {
        o_icf.put_words(ob::S_TEXT, [0xD503201Fu32]); // nop
    }
    o_icf.put_words(ob::S_TEXT, [0xD65F03C0u32]); // ret
    o_icf.define(i_ta, ob::S_TEXT, 2, 8, ob::SF_FUNC);
    o_icf.put_words(ob::S_TEXT, [0xD28000E0u32, 0xD65F03C0u32]); // mov x0, #7; ret
    o_icf.define(i_tb, ob::S_TEXT, 2, 8, ob::SF_FUNC);
    o_icf.put_words(ob::S_TEXT, [0xD28000E0u32, 0xD65F03C0u32]); // mov x0, #7; ret
    o_icf.calls.push(ob::OCall { from: i_caller, to: i_tb, w: 1000 });
    let mut icf_bytes = Vector::<u8>::new();
    telf::write(&o_icf, true, ob::SPLIT_FUNCS, &mut icf_bytes);
    let mut mem_icf = lu::Mem::new();
    mem_icf.objs.insert(String::from_str("icf.o"), icf_bytes);
    let icf_so = format("{}/icf.so", dir);
    let mut icf_objs = Vector::<String>::new();
    icf_objs.push(String::from_str("icf.o"));
    let mut icf_dirs = Vector::<String>::new();
    icf_dirs.push(String::from_str(dir));
    let icf_opts = lelf::Opts {
        out: icf_so.clone(),
        kind: lelf::K_SHARED,
        objs: icf_objs,
        libs: Vector::<String>::new(),
        dirs: icf_dirs,
        sysroot: String::new(),
        a64: true,
        strip: false,
        soname: String::new(),
        gc: true,
        fold: true,
        exports: None,
        mem: &mut mem_icf,
        jobs: 1,
    };
    err.clear();
    assert(lelf::link(&icf_opts, &mut err), err.as_str());
    let icf_img = loader::read_file(&icf_so).unwrap();
    let (mut c_addr, mut ta_addr, mut tb_addr) = (Vector::<u64>::new(), Vector::<u64>::new(), Vector::<u64>::new());
    assert(symbol_addrs(&icf_img, "icf_caller", &mut c_addr), "icf_caller present");
    assert(symbol_addrs(&icf_img, "icf_local_a", &mut ta_addr), "icf_local_a present");
    assert(symbol_addrs(&icf_img, "icf_local_b", &mut tb_addr), "icf_local_b present");
    assert_eq(ta_addr[0], tb_addr[0]);
    let icf_dist = if ta_addr[0] >= c_addr[0] {
        ta_addr[0] - c_addr[0]
    } else {
        c_addr[0] - ta_addr[0]
    };
    assert(icf_dist < 64, "ICF-folded call target clusters caller and canonical twin past 516B cold_pad");
}

// Parse top-level Wasm sections of `bytes`: records which section IDs appear, the export names, the
// elem-section function count, and the defined function count in section 3.
struct WasmInspect {
    has_import: bool,
    has_table: bool,
    has_elem: bool,
    n_funcs: u64,
    n_elem: u64,
    exports: Vector<String>,
}

fn inspect_wasm(bytes: []u8) WasmInspect {
    let mut info = WasmInspect {
        has_import: false,
        has_table: false,
        has_elem: false,
        n_funcs: 0,
        n_elem: 0,
        exports: Vector::<String>::new(),
    };
    assert(
        bytes.len() >= 8 && bytes[0] == 0x00 && bytes[1] == 0x61 && bytes[2] == 0x73 && bytes[3] == 0x6D,
        "valid wasm magic",
    );
    let mut pos: usize = 8;
    while pos < bytes.len() {
        let id = bytes[pos];
        pos += 1;
        let slen = lu::read_uleb(bytes, &mut pos) as usize;
        let end = pos + slen;
        if id == 2 {
            info.has_import = true;
        } else if id == 3 {
            let mut q = pos;
            info.n_funcs = lu::read_uleb(bytes, &mut q);
        } else if id == 4 {
            info.has_table = true;
        } else if id == 7 {
            let mut q = pos;
            let cnt = lu::read_uleb(bytes, &mut q);
            for _ in 0..cnt {
                let nlen = lu::read_uleb(bytes, &mut q) as usize;
                let nm = unsafe str::from_raw(bytes.as_ptr() + q, nlen);
                q += nlen;
                let _kind = bytes[q];
                q += 1;
                let _idx = lu::read_uleb(bytes, &mut q);
                info.exports.push(String::from_str(nm));
            }
        } else if id == 9 {
            info.has_elem = true;
            let mut q = pos;
            let segs = lu::read_uleb(bytes, &mut q);
            for _ in 0..segs {
                let _flags = lu::read_uleb(bytes, &mut q);
                // Active offset expr: i32.const <n>; end
                while q < end && bytes[q] != 0x0B {
                    q += 1;
                }
                if q < end {
                    q += 1;
                }
                let n = lu::read_uleb(bytes, &mut q);
                info.n_elem += n;
                for _ in 0..n {
                    let _ = lu::read_uleb(bytes, &mut q);
                }
            }
        }
        pos = end;
    }
    return info;
}

const fn has_export(info: &WasmInspect, name: str) bool {
    for i in 0..info.exports.len() {
        if info.exports.at(i).as_str() == name {
            return true;
        }
    }
    return false;
}

// Wasm reactor/freestanding `[lib] type = ["shared"]`: exports `@export` symbols with `exports = "c"`
// (or all globals except `_start` with `exports = "all"`), omits `_start`, dead WASI imports, empty
// `__wasm_call_ctors`, and unused tables, emits matching TypeScript `.d.ts` declarations (`--emit-dts`),
// and executes cleanly with zero imports under Node's WebAssembly engine when available.
@test(timeout = 300)
fn wasm_reactor_exports_zero_imports_and_dts() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile(
        "lib.spc",
        M"(pub type Handle = u32;

pub struct Pair {
    a: i32,
    b: i32,
}

pub struct Wrap {
    v: i32,
}

@export("add")
pub fn add(a: i32, b: i32) i32 {
    return a.wrapping_add(b);
}

@export("mul64")
pub fn mul64(a: i64, b: i64) i64 {
    return a.wrapping_mul(b);
}

@export("handle_inc")
pub fn handle_inc(h: Handle) Handle {
    return h.wrapping_add(1);
}

@export("wrap_id")
pub fn wrap_id(w: Wrap) Wrap {
    return w;
}

@export("pair_sum")
pub fn pair_sum(p: Pair) i32 {
    return p.a.wrapping_add(p.b);
}

@export("pair_make")
pub fn pair_make(a: i32, b: i32) Pair {
    return Pair { a: a, b: b };
}

pub fn hidden_helper(x: i32) i32 {
    return x * 3;
}
)",
    );
    p.mkfile("build.toml", "[lib]\nname = \"calc\"\nroot = \"lib.spc\"\ntype = [\"shared\"]\nexports = \"c\"\n");
    let r = cli::superc_in(p.dir(), "build --lib --target=wasm --profile=release --emit-dts");
    assert(r.ok(), "wasm reactor c-export release build succeeds");
    let wasm_path = format("{}/build/release-lib/calc.wasm", p.dir());
    let dts_path = format("{}/build/release-lib/calc.d.ts", p.dir());
    let raw = lu::read(&wasm_path).unwrap();
    let info = inspect_wasm(&raw);
    assert(!info.has_import, "freestanding reactor has zero WASI imports");
    assert(!info.has_table && !info.has_elem, "unused indirect table is omitted");
    assert(!has_export(&info, "_start"), "reactor omits _start");
    assert(!has_export(&info, "_initialize"), "reactor with no constructors omits _initialize");
    assert(has_export(&info, "memory"), "reactor exports memory");
    assert(has_export(&info, "add"), "reactor exports add");
    assert(has_export(&info, "mul64"), "reactor exports mul64");
    assert(has_export(&info, "handle_inc"), "reactor exports handle_inc");
    assert(has_export(&info, "wrap_id"), "reactor exports wrap_id");
    assert(has_export(&info, "pair_sum"), "reactor exports pair_sum");
    assert(has_export(&info, "pair_make"), "reactor exports pair_make");
    assert(!has_export(&info, "hidden_helper"), "exports = c hides non-@export pub fn");
    assert_eq(info.n_funcs, 6);
    // Verify generated TypeScript declarations.
    let dts = loader::read_file(&dts_path).unwrap();
    let ds = dts.as_str();
    assert(ds.contains("export interface WasmExports extends WebAssembly.Exports"), "dts interface");
    assert(ds.contains("readonly memory: WebAssembly.Memory;"), "dts memory");
    assert(!ds.contains("_start(): void;"), "dts reactor omits _start");
    assert(ds.contains("add(a: number, b: number): number;"), "dts add signature");
    assert(ds.contains("mul64(a: bigint, b: bigint): bigint;"), "dts mul64 bigint signature");
    assert(ds.contains("handle_inc(h: number): number;"), "dts resolves type alias");
    assert(ds.contains("wrap_id(w: number): number;"), "dts single-scalar struct passes direct");
    assert(ds.contains("pair_sum(p: number): number;"), "dts aggregate param passes by ptr");
    assert(ds.contains("pair_make(sret: number, a: number, b: number): void;"), "dts aggregate return uses sret");
    assert(!ds.contains("hidden_helper"), "dts respects exports = c");
    // Execute the freestanding zero-import Wasm module directly in Node when installed.
    let mut has_node_cmd = String::from_str("which node >/dev/null 2>&1");
    if cli::run_with(has_node_cmd.cstr(), null, null, null, "") == 0 {
        let js = format(
            "const fs=require('fs');const m=new WebAssembly.Module(fs.readFileSync('{}'));const i=new WebAssembly.Instance(m,{{}});const e=i.exports;if(e.add(19,23)!==42)process.exit(1);if(e.mul64(1000000000000n,3n)!==3000000000000n)process.exit(2);if(e.handle_inc(7)!==8)process.exit(3);if(e.wrap_id(99)!==99)process.exit(4);e.pair_make(16,11,31);if(e.pair_sum(16)!==42)process.exit(5);",
            wasm_path.as_str(),
        );
        p.mkfile("check.js", &js);
        let mut ncmd = format("node \"{}/check.js\"", p.dir());
        assert_eq(cli::run_with(ncmd.cstr(), null, null, null, ""), 0);
    }
    // `exports = "all"` exports non-@export pub functions too, still omitting `_start`.
    p.mkfile("build.toml", "[lib]\nname = \"calc\"\nroot = \"lib.spc\"\ntype = [\"shared\"]\n");
    let custom_dts = format("{}/custom.d.ts", p.dir());
    let cmd_all = format("build --lib --target=wasm --emit-dts=\"{}\"", custom_dts.as_str());
    assert(cli::superc_in(p.dir(), &cmd_all).ok(), "wasm reactor exports=all debug build succeeds");
    let dbg_wasm = lu::read(format("{}/build/debug-lib/calc.wasm", p.dir()).as_str()).unwrap();
    let dbg_info = inspect_wasm(&dbg_wasm);
    assert(!has_export(&dbg_info, "_start"), "exports=all reactor still omits _start");
    assert(has_export(&dbg_info, "add"), "exports=all exports add");
    assert(has_export(&dbg_info, "hidden_helper"), "exports=all exports pub fn hidden_helper");
    let cdts = loader::read_file(&custom_dts).unwrap();
    assert(cdts.as_str().contains("hidden_helper(x: number): number;"), "custom dts includes pub fn under exports=all");
}

// Signature-based `call_indirect` table pruning: functions whose addresses live in a reachable table or
// pointer comparison, but whose Wasm signature has no reachable `call_indirect` / `return_call_indirect`,
// are dropped from both the code and the indirect function table while preserving non-null and equality
// comparisons.
@test(timeout = 300)
fn wasm_signature_call_indirect_pruning_keeps_equality_and_runs() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(@noinline
fn used_sig_a(x: i32) i32 {
    return x * 3 + 1;
}

@noinline
fn used_sig_b(x: i32) i32 {
    return x * 5 + 2;
}

@noinline
fn pruned_sig_a(a: i32, b: i64, c: f64) f64 {
    return a as f64 + b as f64 + c + 101.5;
}

@noinline
fn pruned_sig_b(a: i32, b: i64, c: f64) f64 {
    return a as f64 + b as f64 + c + 202.5;
}

static mut USED_TAB: [fn(i32) i32; 2] = [used_sig_a, used_sig_b];
static mut PRUNED_TAB: [fn(i32, i64, f64) f64; 2] = [pruned_sig_a, pruned_sig_b];

fn main() i32 {
    let f0 = unsafe USED_TAB[0];
    let f1 = unsafe USED_TAB[1];
    let p0 = unsafe PRUNED_TAB[0];
    let p1 = unsafe PRUNED_TAB[1];
    let p0_again = unsafe PRUNED_TAB[0];
    if p0 == p1 || p0 != p0_again {
        return 1;
    }
    if (p0 as usize) == 0 || (p1 as usize) == 0 {
        return 2;
    }
    if f0(10) + f1(4) != 53 {
        return 3;
    }
    return 0;
}
)",
    );
    let out = format("{}/prune.wasm", p.dir());
    let cmd = format("build main.spc -O2 --target=wasm -o \"{}\"", out.as_str());
    assert(cli::superc_in(p.dir(), &cmd).ok(), "wasm build with signature pruning");
    let text = loader::read_file(&out).unwrap();
    assert(has(&text, "used_sig_a") && has(&text, "used_sig_b"), "called indirect targets stay");
    assert(!has(&text, "pruned_sig_a"), "uninvoked signature target A is pruned");
    assert(!has(&text, "pruned_sig_b"), "uninvoked signature target B is pruned");
    let raw = lu::read(&out).unwrap();
    let info = inspect_wasm(&raw);
    assert(info.has_table && info.has_elem, "table stays for used indirect calls");
    assert(info.n_elem >= 2, "used indirect targets occupy table slots");
    let mut has_wt = String::from_str("which wasmtime >/dev/null 2>&1");
    if cli::run_with(has_wt.cstr(), null, null, null, "") == 0 {
        let comp = if ARCH == Arch::X86_64 {
            "-C compiler=winch "
        } else {
            ""
        };
        let mut wrun = format("wasmtime run {}\"{}\"", comp, out.as_str());
        assert_eq(cli::run_with(wrun.cstr(), null, null, null, ""), 0);
    }
}

// Explicit `-Wl,--no-entry -Wl,--export=NAME`, reactor `_initialize` export when a constructor exists,
// and single-file `--emit-dts` on a command build.
@test(timeout = 300)
fn wasm_no_entry_explicit_export_and_single_file_dts() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile(
        "mod.spc",
        M"(@export("only_this")
pub fn only_this(x: i32) i32 {
    return x.wrapping_add(10);
}

@export("other_fn")
pub fn other_fn(x: i32) i32 {
    return x.wrapping_add(20);
}

fn main() i32 {
    return only_this(1) - 11;
}
)",
    );
    // 1. Single-file command build with `--emit-dts`: exports `_start` + `@export`s in `.d.ts`.
    let cmd_wasm = format("{}/cmd.wasm", p.dir());
    let cmd_dts = format("{}/cmd.d.ts", p.dir());
    let cmd1 = format("build mod.spc -O2 --target=wasm --emit-dts -o \"{}\"", cmd_wasm.as_str());
    assert(cli::superc_in(p.dir(), &cmd1).ok(), "single-file wasm build with --emit-dts");
    let dts = loader::read_file(&cmd_dts).unwrap();
    assert(dts.as_str().contains("_start(): void;"), "command dts includes _start");
    assert(dts.as_str().contains("only_this(x: number): number;"), "command dts includes only_this");
    assert(dts.as_str().contains("other_fn(x: number): number;"), "command dts includes other_fn");

    // 2. Project with `-Wl,--no-entry -Wl,--export=only_this`: reactor exports ONLY `memory` and `only_this`.
    p.mkfile(
        "build.toml",
        "bin = \"ne\"\nroot = \"mod.spc\"\nldflags = [\"-Wl,--no-entry\", \"-Wl,--export=only_this\"]\n",
    );
    let ne_wasm = format("{}/ne.wasm", p.dir());
    let cmd2 = format("build -O2 --target=wasm -o \"{}\"", ne_wasm.as_str());
    assert(cli::superc_in(p.dir(), &cmd2).ok(), "no-entry explicit export build");
    let raw = lu::read(&ne_wasm).unwrap();
    let info = inspect_wasm(&raw);
    assert(!info.has_import, "no-entry explicit export has zero imports");
    assert(has_export(&info, "memory") && has_export(&info, "only_this"), "exports memory and only_this");
    assert(!has_export(&info, "other_fn") && !has_export(&info, "_start"), "prunes unrequested exports and _start");
    assert_eq(info.n_funcs, 1);

    // 3. Reactor with a `.init_array` constructor exports `_initialize` and runs the constructor.
    let mut o = wo::WObj::new();
    let mut enc_v = Vector::<u8>::new();
    enc_v.push(0);
    enc_v.push(0);
    let ty_v = o.type_index(&enc_v);
    let mut enc_i = Vector::<u8>::new();
    enc_i.push(0);
    enc_i.push(1);
    enc_i.push(tw::I32);
    let ty_i = o.type_index(&enc_i);
    let s_flag = o.sym("flag", wo::K_DATA);
    let mut flag_bytes = Vector::<u8>::new();
    for _ in 0..4 {
        flag_bytes.push(0);
    }
    o.define_data(
        s_flag,
        wo::F_HIDDEN,
        wo::WSeg {
            name: String::from_str(".data.flag"),
            align_log2: 2,
            bytes: flag_bytes,
            rels: Vector::<wo::WRel>::new(),
            retain: false,
            tls: false,
        },
    );
    // ctor: flag = 77
    let s_ctor = o.sym("my_ctor", wo::K_FUNC);
    let mut ctor_code = Vector::<u8>::new();
    ctor_code.push(tw::I32_CONST);
    let ctor_addr_off = ctor_code.len() as u32;
    for _ in 0..5 {
        ctor_code.push(0);
    }
    ctor_code.push(tw::I32_CONST);
    ob::sleb(&mut ctor_code, 77);
    ctor_code.push(tw::I32_STORE);
    ctor_code.push(2);
    ctor_code.push(0);
    ctor_code.push(tw::END);
    let mut ctor_rels = Vector::<wo::WRel>::new();
    ctor_rels.push(wo::WRel { kind: tw::R_MEMORY_ADDR_SLEB, off: ctor_addr_off, sym: s_flag, addend: 0 });
    o.define_func(
        s_ctor,
        ty_v,
        wo::F_LOCAL,
        wo::WFunc {
            sym: s_ctor,
            locals: Vector::<u8>::new(),
            code: ctor_code,
            rels: ctor_rels,
            lines: Vector::<ob::OLine>::new(),
            body: 0,
        },
    );
    // get_flag: return *(i32*)flag
    let s_get = o.sym("get_flag", wo::K_FUNC);
    let mut get_code = Vector::<u8>::new();
    get_code.push(tw::I32_CONST);
    let get_addr_off = get_code.len() as u32;
    for _ in 0..5 {
        get_code.push(0);
    }
    get_code.push(tw::I32_LOAD);
    get_code.push(2);
    get_code.push(0);
    get_code.push(tw::END);
    let mut get_rels = Vector::<wo::WRel>::new();
    get_rels.push(wo::WRel { kind: tw::R_MEMORY_ADDR_SLEB, off: get_addr_off, sym: s_flag, addend: 0 });
    o.define_func(
        s_get,
        ty_i,
        wo::F_HIDDEN,
        wo::WFunc {
            sym: s_get,
            locals: Vector::<u8>::new(),
            code: get_code,
            rels: get_rels,
            lines: Vector::<ob::OLine>::new(),
            body: 0,
        },
    );
    // .init_array entry pointing to my_ctor
    let s_init = o.sym(".init_array", wo::K_DATA);
    let mut init_bytes = Vector::<u8>::new();
    for _ in 0..4 {
        init_bytes.push(0);
    }
    let mut init_rels = Vector::<wo::WRel>::new();
    init_rels.push(wo::WRel { kind: tw::R_TABLE_INDEX_I32, off: 0, sym: s_ctor, addend: 0 });
    o.define_data(
        s_init,
        wo::F_LOCAL,
        wo::WSeg {
            name: String::from_str(".init_array"),
            align_log2: 2,
            bytes: init_bytes,
            rels: init_rels,
            retain: true,
            tls: false,
        },
    );
    let mut obj_bytes = Vector::<u8>::new();
    wo::write(&o, &mut obj_bytes);
    let mut mem_c = lu::Mem::new();
    mem_c.objs.insert(String::from_str("ctor.o"), obj_bytes);
    let ctor_wasm = format("{}/ctor.wasm", p.dir());
    let mut largs = Vector::<String>::new();
    largs.push(String::from_str("-shared"));
    largs.push(String::from_str("-Wl,--gc-sections"));
    largs.push(String::from_str("-o"));
    largs.push(ctor_wasm.clone());
    largs.push(String::from_str("ctor.o"));
    let mut why = String::new();
    let wos = tgt::axis_index("wasm", false);
    let wisa = tgt::axis_index("wasm32", true);
    assert_eq(lk::link_args(wos, wisa, &largs, true, 1, &mut mem_c, &mut why), lk::LINKED);
    let craw = lu::read(&ctor_wasm).unwrap();
    let cinfo = inspect_wasm(&craw);
    assert(!cinfo.has_import, "ctor reactor has zero imports");
    assert(has_export(&cinfo, "_initialize"), "ctor reactor exports _initialize");
    assert(has_export(&cinfo, "get_flag"), "ctor reactor exports get_flag");
    let mut has_node_cmd = String::from_str("which node >/dev/null 2>&1");
    if cli::run_with(has_node_cmd.cstr(), null, null, null, "") == 0 {
        let js = format(
            "const fs=require('fs');const i=new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync('{}')),{{}});if(i.exports.get_flag()!==0)process.exit(1);i.exports._initialize();if(i.exports.get_flag()!==77)process.exit(2);",
            ctor_wasm.as_str(),
        );
        p.mkfile("ctor_check.js", &js);
        let mut ncmd = format("node \"{}/ctor_check.js\"", p.dir());
        assert_eq(cli::run_with(ncmd.cstr(), null, null, null, ""), 0);
    }
}

@test
fn lu_write_creates_missing_parent_directories() {
    let p = cli::proj_new();
    let out = format("{}/nested/dir/out.bin", p.dir());
    let first: [u8; 4] = [0x00, 0x61, 0x73, 0x6d];
    assert(lu::write(&out, first[0..4], 0o644), "lu::write creates missing parents");
    let got = lu::read(&out).unwrap();
    assert_eq(got.as_slice(), first[0..4]);

    let second: [u8; 2] = [0xde, 0xad];
    assert(lu::write(&out, second[0..2], 0o644), "lu::write overwrites existing file");
    let got2 = lu::read(&out).unwrap();
    assert_eq(got2.as_slice(), second[0..2]);
}

// End-to-end Wasm multithreading test: verifies shared imported memory (flags=3), passive data
// segments + DataCount before Code + Start (__wasm_init_memory), mutable __tls_base,
// wasi_thread_start export, and real multi-thread execution (thread::spawn, Atomic, Mutex,
// Condvar, @thread_local .tdata/.tbss, TlsKey, launch, parallel_for) via ci/wasm-run-threads.mjs.
@test
fn wasm_threads_shared_memory_tls_and_parallel_execution() {
    if cli::on_wasm() {
        return;
    }
    let runner = fs::realpath("ci/wasm-run-threads.mjs").unwrap();
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(
import std::parallel::thread as th;
import std::parallel::atomics as atm;
import std::parallel::sync as psy;
import std::parallel::data;
import std::cpu::topology;
import std::platform::thread as pth;
import std::mem::ptr;

@thread_local
static mut TL_INIT: i32 = 1234;
@thread_local
static mut TL_ZERO: i32 = 0;

fn main() i32 {
    let ncpu = topology::logical_cores();
    let sum = atm::Atomic::<i32>::new(0);
    let mu = psy::Mutex::<i32>::new(0);
    let cv_mu = psy::Mutex::<i32>::new(0);
    let cv = psy::Condvar::new();
    let key = pth::TlsKey::new().unwrap();
    let sum_ptr = (&sum as *const atm::Atomic<i32>) as usize;
    let mu_ptr = (&mu as *const psy::Mutex<i32>) as usize;
    let cv_mu_ptr = (&cv_mu as *const psy::Mutex<i32>) as usize;
    let cv_ptr = (&cv as *const psy::Condvar) as usize;
    let key_ptr = (&key as *const pth::TlsKey) as usize;
    let mut hs = Vector::<th::JoinHandle<i32>>::new();
    for i in 0..4i32 {
        let idx = i;
        hs.push(th::spawn(|| {
            let s = unsafe &*(sum_ptr as *const atm::Atomic<i32>);
            let m = unsafe &*(mu_ptr as *const psy::Mutex<i32>);
            let k = unsafe &mut *ptr::from_addr_mut::<pth::TlsKey>(key_ptr);
            let before = unsafe TL_INIT;
            unsafe TL_INIT = before + idx + 1;
            unsafe TL_ZERO = idx + 100;
            let _ = k.set(ptr::from_addr_mut::<void>(idx as usize + 500));
            let _ = s.fetch_add(10, atm::MemoryOrder::SeqCst);
            {
                let mut g = m.lock();
                *g += idx + 1;
            }
            let kv = k.get() as usize as i32;
            return (unsafe TL_INIT) + (unsafe TL_ZERO) + kv;
        }));
    }
    let mut tsum: i32 = 0;
    while let Some(h) = hs.pop() {
        tsum += h.join();
    }
    if unsafe TL_INIT != 1234 || unsafe TL_ZERO != 0 {
        return 1;
    }
    if sum.load(atm::MemoryOrder::SeqCst) != 40 {
        return 2;
    }
    {
        let g = mu.lock();
        if *g != 10 {
            return 3;
        }
    }
    // Condvar handoff across threads
    let h_cv = th::spawn(|| {
        let cm = unsafe &*(cv_mu_ptr as *const psy::Mutex<i32>);
        let c = unsafe &*(cv_ptr as *const psy::Condvar);
        let mut g = cm.lock();
        *g = 1;
        c.notify_one();
    });
    {
        let g = cv_mu.lock();
        while *g == 0 {
            let _ = cv.wait(&g);
        }
    }
    h_cv.join();
    // launch + WaitGroup
    let wg = psy::WaitGroup::new();
    let lsum = atm::Atomic::<i32>::new(0);
    let lsum_ptr = (&lsum as *const atm::Atomic<i32>) as usize;
    wg.add(8);
    for i in 0..8i32 {
        let wgc = wg.clone();
        let v = i + 1;
        launch || {
            let ls = unsafe &*(lsum_ptr as *const atm::Atomic<i32>);
            let _ = ls.fetch_add(v, atm::MemoryOrder::SeqCst);
            wgc.done();
        };
    }
    wg.wait();
    if lsum.load(atm::MemoryOrder::SeqCst) != 36 {
        return 4;
    }
    // parallel range (RK_JOB)
    let psum = atm::Atomic::<i64>::new(0);
    let psum_ptr = (&psum as *const atm::Atomic<i64>) as usize;
    data::range(0usize..100usize, |i: usize| {
        let ps = unsafe &*(psum_ptr as *const atm::Atomic<i64>);
        let _ = ps.fetch_add(i as i64, atm::MemoryOrder::Relaxed);
    });
    if psum.load(atm::MemoryOrder::SeqCst) != 4950 {
        return 5;
    }
    println("OK ncpu={} tsum={} lsum={} psum={}", ncpu, tsum, lsum.load(atm::MemoryOrder::SeqCst), psum.load(atm::MemoryOrder::SeqCst));
    return 0;
}
)",
    );
    let out = format("{}/mt.wasm", p.dir());
    let a = format("build main.spc --target=wasm --target-feature=+atomics -o \"{}\"", out.as_str());
    let r = cli::superc_in(p.dir(), &a);
    assert(r.ok(), r.text());

    // Inspect binary sections: shared imported memory, Start, DataCount before Code, passive data, wasi_thread_start export.
    let raw = lu::read(&out).unwrap();
    let b = raw.as_slice();
    let info = inspect_wasm(&raw);
    assert(has_export(&info, "memory"), "exports memory");
    assert(has_export(&info, "_start"), "exports _start");
    assert(has_export(&info, "wasi_thread_start"), "exports wasi_thread_start");
    let mut pos: usize = 8;
    let mut has_mem_sec = false;
    let mut has_shared_mem_imp = false;
    let mut has_start_sec = false;
    let mut datacount_pos: usize = usize::MAX;
    let mut code_pos: usize = usize::MAX;
    let mut has_mut_tls_base = false;
    let mut has_passive_data = false;
    while pos < b.len() {
        let id = b[pos];
        pos += 1;
        let slen = lu::read_uleb(b, &mut pos) as usize;
        let end = pos + slen;
        if id == 2 {
            let mut q = pos;
            let cnt = lu::read_uleb(b, &mut q);
            for _ in 0..cnt {
                let ml = lu::read_uleb(b, &mut q) as usize;
                q += ml;
                let nl = lu::read_uleb(b, &mut q) as usize;
                q += nl;
                let kind = b[q];
                q += 1;
                if kind == 0 {
                    let _ = lu::read_uleb(b, &mut q);
                } else if kind == 1 {
                    q += 1;
                    let fl = lu::read_uleb(b, &mut q);
                    let _ = lu::read_uleb(b, &mut q);
                    if (fl & 1) != 0 {
                        let _ = lu::read_uleb(b, &mut q);
                    }
                } else if kind == 2 {
                    let fl = lu::read_uleb(b, &mut q);
                    let _ = lu::read_uleb(b, &mut q);
                    if (fl & 1) != 0 {
                        let _ = lu::read_uleb(b, &mut q);
                    }
                    if fl == 3 {
                        has_shared_mem_imp = true;
                    }
                } else {
                    q += 2;
                }
            }
        } else if id == 5 {
            has_mem_sec = true;
        } else if id == 6 {
            let mut q = pos;
            let cnt = lu::read_uleb(b, &mut q);
            if cnt >= 2 {
                // Skip global 0 (__stack_pointer): type(1) mut(1) expr..0x0B
                q += 2;
                while q < end && b[q] != 0x0B {
                    q += 1;
                }
                q += 1;
                if q + 1 < end && b[q] == tw::I32 && b[q + 1] == 1 {
                    has_mut_tls_base = true;
                }
            }
        } else if id == 8 {
            has_start_sec = true;
        } else if id == 12 {
            datacount_pos = pos;
        } else if id == 10 {
            code_pos = pos;
        } else if id == 11 {
            let mut q = pos;
            let cnt = lu::read_uleb(b, &mut q);
            if cnt > 0 && b[q] == 1 {
                has_passive_data = true;
            }
        }
        pos = end;
    }
    assert(!has_mem_sec, "imported shared memory omits section 5");
    assert(has_shared_mem_imp, "section 2 imports shared memory with flags=3");
    assert(has_mut_tls_base, "global 1 (__tls_base) is mutable i32");
    assert(has_start_sec, "section 8 (Start) is emitted");
    assert(datacount_pos < code_pos, "section 12 (DataCount) precedes section 10 (Code)");
    assert(has_passive_data, "section 11 uses passive data segments");

    // Run on Node.js worker_threads if node is installed.
    let mut has_node_cmd = String::from_str("which node >/dev/null 2>&1");
    if cli::run_with(has_node_cmd.cstr(), null, null, null, "") == 0 {
        let mut ncmd = format("node --no-warnings \"{}\" --ncpu=4 \"{}\"", runner.as_str(), out.as_str());
        let mut out_path = format("{}/node.out", p.dir());
        let mut err_path = format("{}/node.err", p.dir());
        let rc = cli::run_with(ncmd.cstr(), null, out_path.cstr(), err_path.cstr(), "");
        let stdout = cli::read_text(&out_path);
        let stderr = cli::read_text(&err_path);
        assert(rc == 0, stderr.as_str());
        assert_eq(stdout.as_str(), "OK ncpu=4 tsum=7358 lsum=36 psum=4950\n");
    }

    // Non-atomic build stays single-threaded (no shared memory, no Start, no wasi_thread_start).
    p.mkfile("st.spc", "fn main() i32 { return 0; }\n");
    let st_out = format("{}/st.wasm", p.dir());
    let sa = format("build st.spc --target=wasm -o \"{}\"", st_out.as_str());
    assert(cli::superc_in(p.dir(), &sa).ok(), "single-threaded wasm build");
    let sraw = lu::read(&st_out).unwrap();
    let sinfo = inspect_wasm(&sraw);
    assert(!has_export(&sinfo, "wasi_thread_start"), "non-atomic wasm omits wasi_thread_start");
}
