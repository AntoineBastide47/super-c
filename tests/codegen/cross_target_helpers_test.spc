// Direct unit tests of the cross-compilation helpers. A real `--target=ios/android/wasm` build needs
// the target SDK (not present or stable in every lane), but these functions are pure string/record
// builders, so calling them directly covers the per-target SDK flags, the library-artifact naming, and
// the pointer-width target record on every platform.
import driver::util as util;
import driver::taskctl as tctl;
import driver::tuc as tuc;
import emit::mangle as mbe;
import module::loader as loader;
import build_system::build as bsys;
import ir::layout as lay;
import ir::cpu_features as cf;
import driver_shim as shim;
import target::table as tgt;
import tests::cli_harness as cli;

@test
fn sdk_flags_carry_the_triple() {
    // Each SDK contributes its own leading flags; the iOS triple carries the TLS-capable floor.
    let mut ios = String::new();
    util::push_sdk_flags(&mut ios, 4, 1, tgt::baseline(4, 1));
    assert(ios.as_str().contains("-target"), "ios sdk flags include a target triple");
    let mut wasm = String::new();
    util::push_sdk_flags(&mut wasm, 3, 2, tgt::baseline(3, 2));
    assert(wasm.as_str().ends_with(" -msimd128"), "wasm32 has simd128 in every build");
    // The features' flags follow the triple, in table order.
    let mut rel = String::new();
    util::push_sdk_flags(&mut rel, 3, 2, cf::close(cf::with(tgt::baseline(3, 2), cf::F_RELAXED_SIMD)));
    assert(rel.as_str().ends_with(" -msimd128 -mrelaxed-simd"), "relaxed-simd implies simd128");
}

// Windows arm64 builds through its C tree alone: its atomics go through compiler-rt's helpers, which pick
// LSE once by the CPU (`Target.outline_atomics`), unless the build has LSE; Linux arm64's native code
// chooses its own copies (no flag).
@test
fn windows_arm64_atomics_choose_lse_at_run_time() {
    let win = tgt::axis_index("windows", false);
    let a64 = tgt::axis_index("aarch64", true);
    let mut w = String::new();
    util::push_sdk_flags(&mut w, win, a64, tgt::baseline(win, a64));
    assert(w.as_str().ends_with(" -moutline-atomics"), w.as_str());
    let mut wl = String::new();
    util::push_sdk_flags(&mut wl, win, a64, cf::close(cf::with(tgt::baseline(win, a64), cf::find("lse", a64) as usize)));
    assert(!wl.as_str().contains("outline"), wl.as_str());
    let lin = tgt::axis_index("linux", false);
    let mut l = String::new();
    util::push_sdk_flags(&mut l, lin, a64, tgt::baseline(lin, a64));
    assert(!l.as_str().contains("outline"), l.as_str());
}

@test
fn wasi_sysroot_is_one_unquoted_argument() {
    // The flag string is split on whitespace into argv, so a quote would reach the compiler verbatim.
    let _env3 = cli::set_env("WASI_SDK_PATH", "/opt/wasi");
    let mut fl = String::new();
    util::push_sdk_flags(&mut fl, 3, 2, tgt::baseline(3, 2));
    let mut args = Vector::<String>::new();
    util::split_args(&mut args, &fl);
    let mut found = false;
    for i in 0..args.len() {
        assert(!args[i].as_str().contains("\""), "no argument carries a quote");
        found = found || args[i].as_str() == "--sysroot=/opt/wasi/share/wasi-sysroot";
    }
    assert(found, "the sysroot is one argument");
    assert(fl.as_str().contains("-target wasm32-wasip1 "), "the wasi triple is the current wasip1 one");
}

// wasm-ld's default 64 KiB stack and a Windows executable's 1 MiB reserve are far below the main thread
// of Linux and macOS: every wasm and Windows link asks for 8 MiB, wasm's placed first so an overflow traps.
@test
fn links_with_the_native_stack_size() {
    let ld = tgt::os(3).exe_link;
    assert(ld.contains(" -Wl,-z,stack-size=8388608 "), "an 8 MiB wasm stack");
    assert(ld.contains(" -Wl,--stack-first"), "the stack below static data");
    assert(tgt::os(0).exe_link == " -Wl,--stack,8388608", "an 8 MiB Windows reserve");
    assert(tgt::os(2).exe_link.len() == 0, "Linux keeps its own 8 MiB default");
}

@test
fn build_mem_budget_suffixes() {
    let _env4 = cli::set_env("SC_BUILD_MEM_BUDGET", "64M");
    assert_eq(tctl::budget_from_env(), 64u64 << 20);
    let _env5 = cli::set_env("SC_BUILD_MEM_BUDGET", "2g");
    assert_eq(tctl::budget_from_env(), 2u64 << 30);
    let _env6 = cli::set_env("SC_BUILD_MEM_BUDGET", "4096");
    assert_eq(tctl::budget_from_env(), 4096u64);
}

// The one size parser behind SC_BUILD_MEM_BUDGET and --const-eval-memory: a value past u64 is
// rejected, never wrapped.
@test
fn size_parser_rejects_overflow() {
    assert_eq(tctl::parse_size("16m").unwrap(), 16u64 << 20);
    assert_eq(tctl::parse_size("18446744073709551615").unwrap(), 0xFFFFFFFFFFFFFFFFu64);
    assert(tctl::parse_size("18446744073709551616").is_none(), "one past u64");
    assert(tctl::parse_size("99999999999G").is_none(), "the suffix overflows");
    assert(tctl::parse_size("17179869184G").is_none(), "exactly 2^64 bytes");
    assert(tctl::parse_size("-1").is_none(), "a sign");
    assert(tctl::parse_size(" 5").is_none(), "a space");
    assert(tctl::parse_size("5KB").is_none(), "a two-letter suffix");
    assert(tctl::parse_size("").is_none(), "empty");
}

@test
fn library_artifact_names_per_platform() {
    // Static is lib<name>.a everywhere; shared is platform-shaped (targets: 0 windows, 1 macos,
    // 2 linux, 4 ios, 5 android).
    assert(bsys::lib_file("mylib", false, 1).as_str() == "libmylib.a", "static on macos");
    assert(bsys::lib_file("mylib", false, 0).as_str() == "libmylib.a", "static on windows");
    assert(bsys::lib_file("mylib", true, 1).as_str() == "libmylib.dylib", "shared on macos");
    assert(bsys::lib_file("mylib", true, 4).as_str() == "libmylib.dylib", "shared on ios");
    assert(bsys::lib_file("mylib", true, 2).as_str() == "libmylib.so", "shared on linux");
    assert(bsys::lib_file("mylib", true, 5).as_str() == "libmylib.so", "shared on android");
    assert(bsys::lib_file("mylib", true, 0).as_str() == "mylib.dll", "shared on windows");
    assert(bsys::lib_file("mylib", true, 3).as_str() == "mylib.wasm", "shared on wasm");
}

// A per-TU cache event whose type-table ref lies outside its section's table rejects the section instead
// of replaying with no type; an absent ref (all ones) is valid.
@test
fn tu_cache_event_ref_outside_the_table_rejects() {
    let p = loader::package_from_source("", "std", unsafe shim::sc_host_platform());
    let tab = Vector::<tuc::TtEnt>::new();
    let dn = Vector::<u32>::new();
    let mut ids = Map::<u64, u64>::new();
    let mut ev = mbe::RecEv::blank(mbe::RK_STAT);
    ev.d = 0;
    assert(!tuc::ev_patch(&p, &tab, &dn, &mut ids, &mut ev), "a ref past the table is a mismatch");
    ev.d = 0xFFFFFFFFu32;
    assert(tuc::ev_patch(&p, &tab, &dn, &mut ids, &mut ev), "an absent ref patches to no type");
}
