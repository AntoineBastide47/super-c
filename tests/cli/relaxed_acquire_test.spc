// Tests for hardened atomics (`-frelaxed-acquire`, `-fno-weak-relaxed-atomics`, and `relaxed-acquire = true` profile).
import tests::cli_harness as cli;

@test
fn relaxed_acquire_cli_flags_and_native_codegen() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile(
        "main.spc",
        M"(import std::parallel::atomics as atomics;

fn main() i32 {
    let a = atomics::Atomic::<i32>::new(10);
    let v = a.load(atomics::MemoryOrder::Relaxed);
    assert(v == 10, "relaxed load");
    let ok = a.compare_exchange(
        10,
        42,
        atomics::MemoryOrder::Relaxed,
        atomics::MemoryOrder::Relaxed,
    );
    assert(ok, "relaxed cas succeeds");
    let miss = a.compare_exchange(
        10,
        99,
        atomics::MemoryOrder::Relaxed,
        atomics::MemoryOrder::Relaxed,
    );
    assert(!miss, "relaxed cas fails when expected does not match");
    let final_v = a.load(atomics::MemoryOrder::Relaxed);
    assert(final_v == 42, "updated value visible");
    return 0;
}
)",
    );

    // 1. Default --emit-c does not define SC_RELAXED_ACQUIRE.
    let r_def = p.compile_flags("", "main.spc");
    assert(r_def.ok(), "default --emit-c succeeds");
    assert(!p.gen_has("super_rt.h", "#define SC_RELAXED_ACQUIRE 1"), "default build omits SC_RELAXED_ACQUIRE");

    // 2. -frelaxed-acquire defines SC_RELAXED_ACQUIRE in super_rt.h.
    let r_ra = p.compile_flags("-frelaxed-acquire", "main.spc");
    assert(r_ra.ok(), "-frelaxed-acquire --emit-c succeeds");
    assert(p.gen_has("super_rt.h", "#define SC_RELAXED_ACQUIRE 1"), "-frelaxed-acquire emits SC_RELAXED_ACQUIRE");

    // 3. -fno-weak-relaxed-atomics alias also defines SC_RELAXED_ACQUIRE.
    let r_alias = p.compile_flags("-fno-weak-relaxed-atomics", "main.spc");
    assert(r_alias.ok(), "-fno-weak-relaxed-atomics --emit-c succeeds");
    assert(
        p.gen_has("super_rt.h", "#define SC_RELAXED_ACQUIRE 1"),
        "-fno-weak-relaxed-atomics emits SC_RELAXED_ACQUIRE",
    );

    // 4. Native backend builds and executes relaxed load + CAS under -fno-weak-relaxed-atomics.
    let r_nat = p.native_build("-fno-weak-relaxed-atomics", "main.spc");
    assert(r_nat.ok(), "native build with -fno-weak-relaxed-atomics succeeds");
    assert(p.run_bin() == 0, "native binary runs and passes atomic assertions");
}

@test
fn relaxed_acquire_manifest_profile() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("build.toml", M"(bin = "app"
root = "main.spc"

[profile.hardened]
relaxed-acquire = true
)");
    p.mkfile(
        "main.spc",
        M"(import std::parallel::atomics as atomics;

fn main() i32 {
    let flag = atomics::Atomic::<usize>::new(7);
    let got = flag.load(atomics::MemoryOrder::Relaxed);
    return if got == 7 { 0 } else { 1 };
}
)",
    );

    let root = p.dir();
    let r_emit = cli::superc_in(root, "build --profile=hardened --emit-c");
    assert(r_emit.ok(), "manifest hardened profile --emit-c succeeds");
    let rt_path = format("{}/build/hardened/raw/super_rt.h", root);
    let rt_text = cli::read_text(&rt_path);
    assert(
        cli::diag_has(&rt_text, "#define SC_RELAXED_ACQUIRE 1"),
        "hardened profile emits SC_RELAXED_ACQUIRE in super_rt.h",
    );

    let r_run = cli::superc_in(root, "run --profile=hardened");
    assert(r_run.ok(), "manifest hardened profile native run succeeds");
}
