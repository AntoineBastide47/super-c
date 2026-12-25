// Tests for `std::fs::DirCap` OS confinement and `forbid-capabilities` package restrictions.
import std::fs as sfs;
import std::platform::fs as pfs;
import tests::cli_harness as cli;

@test
fn dircap_allows_confined_ops_and_blocks_escapes_and_symlinks() {
    if cli::on_wasm() {
        return;
    }
    let outer = cli::proj_new();
    outer.mkfile("secret.txt", "TOP_SECRET");
    outer.mkfile("sandbox/inside.txt", "HELLO_INSIDE");
    let root_dir = format("{}/sandbox", outer.dir());
    let outside_file = format("{}/secret.txt", outer.dir());

    let cap_res = sfs::DirCap::open(&root_dir);
    assert(cap_res.is_ok(), "DirCap::open on sandbox dir succeeds");
    let cap = cap_res.unwrap();

    // Confined reads, writes, subdirs, create_new, attenuation, remove.
    let s1 = cap.read_to_string("inside.txt");
    assert(s1.is_ok() && s1.unwrap().as_str() == "HELLO_INSIDE", "read confined file");
    assert(cap.exists("inside.txt"), "exists inside sandbox");
    assert(!cap.exists("nonexistent.txt"), "nonexistent returns false");

    assert(cap.create_dir("sub").is_ok(), "create_dir inside sandbox");
    let payload = "SUB_DATA";
    assert(
        cap.write_all("sub/data.txt", unsafe Slice::<u8> { ptr: payload.ptr(), len: payload.len() }).is_ok(),
        "write_all inside subdir",
    );
    let sub_cap = cap.open_dir("sub").unwrap();
    let s2 = sub_cap.read_to_string("data.txt");
    assert(s2.is_ok() && s2.unwrap().as_str() == "SUB_DATA", "attenuated sub DirCap reads file");

    let cn1 = cap.create_new("once.txt");
    assert(cn1.is_ok(), "create_new succeeds first time");
    let cn2 = cap.create_new("once.txt");
    assert(cn2.is_err(), "create_new fails second time (O_EXCL)");
    assert(cap.remove_file("once.txt").is_ok(), "remove_file inside sandbox");
    assert(!cap.exists("once.txt"), "removed file no longer exists");

    // Path traversal, absolute paths, and malformed paths MUST be rejected.
    assert(cap.open_read("../secret.txt").is_err(), "rejects ../ traversal");
    assert(cap.open_read("sub/../../secret.txt").is_err(), "rejects nested ../ traversal");
    assert(cap.open_read(&outside_file).is_err(), "rejects absolute path");
    assert(cap.open_read("").is_err(), "rejects empty path");
    assert(cap.open_read("sub//data.txt").is_err(), "rejects empty path segment");
    assert(cap.open_write("../pwned.txt").is_err(), "rejects write via ../ traversal");
    assert(sub_cap.open_read("../inside.txt").is_err(), "attenuated DirCap cannot escape back to parent");

    // Symlink escapes (both file symlink and intermediate directory symlink) MUST be rejected.
    let file_link = format("{}/link_secret.txt", root_dir);
    let dir_link = format("{}/link_outer", root_dir);
    if pfs::symlink(&outside_file, &file_link).is_ok() {
        assert(cap.open_read("link_secret.txt").is_err(), "rejects reading through escaping file symlink");
        assert(cap.open_write("link_secret.txt").is_err(), "rejects writing through escaping file symlink");
    }
    if pfs::symlink(outer.dir(), &dir_link).is_ok() {
        assert(cap.open_read("link_outer/secret.txt").is_err(), "rejects traversal through escaping dir symlink");
        assert(cap.open_dir("link_outer").is_err(), "rejects open_dir on escaping dir symlink");
    }

    assert(cap.remove_file("sub/data.txt").is_ok(), "remove file in subdir");
    assert(cap.remove_dir("sub").is_ok(), "remove empty subdir");
}

@test
fn forbid_capabilities_enforces_manifest_and_cli_restrictions() {
    if cli::on_wasm() {
        return;
    }
    let p = cli::proj_new();
    p.mkfile("build.toml", M"(bin = "app"
root = "main.spc"

[forbid-capabilities]
untrusted = ["fs", "net", "ffi"]
)");
    // Project itself is allowed to import `std::fs`; vendor `untrusted` is clean.
    p.mkfile(
        "main.spc",
        M"(import std::fs as sfs;
import vendor::untrusted::untrusted as u;

fn main() i32 {
    let _ = sfs::DirCap::open(".");
    return u::compute(3) - 6;
}
)",
    );
    p.mkfile("vendor/untrusted/untrusted.spc", M"(pub fn compute(x: i32) i32 {
    return x * 2;
}
)");
    let root = p.dir();
    let ok = cli::superc_in(root, "build");
    assert(ok.ok(), "clean vendor package builds under forbid-capabilities while project can use std::fs");

    // 1. Vendor importing `std::fs` must be rejected.
    p.mkfile(
        "vendor/untrusted/untrusted.spc",
        M"(import std::fs as sfs;
pub fn compute(x: i32) i32 {
    let _ = sfs::DirCap::open(".");
    return x * 2;
}
)",
    );
    let r_fs = cli::superc_in(root, "build");
    assert(!r_fs.ok(), "vendor importing std::fs rejected");
    assert(r_fs.out_has("forbids capability 'fs'"), "diagnostic names forbidden fs capability");

    // 2. Vendor importing `std::net` must be rejected.
    p.mkfile(
        "vendor/untrusted/untrusted.spc",
        M"(import std::net as net;
pub fn compute(x: i32) i32 {
    return x * 2;
}
)",
    );
    let r_net = cli::superc_in(root, "build");
    assert(!r_net.ok(), "vendor importing std::net rejected");
    assert(r_net.out_has("forbids capability 'net'"), "diagnostic names forbidden net capability");

    // 3. Vendor declaring `extern "C"` block must be rejected under `ffi`.
    p.mkfile(
        "vendor/untrusted/untrusted.spc",
        M"(extern "C" {
    fn getpid() i32;
}
pub fn compute(x: i32) i32 {
    return x * 2;
}
)",
    );
    let r_ffi = cli::superc_in(root, "build");
    assert(!r_ffi.ok(), "vendor extern block rejected under ffi");
    assert(r_ffi.out_has("forbids capability 'ffi'"), "diagnostic names forbidden ffi capability");

    // 4. Vendor importing `std::platform::env` passes manifest rule (env not listed),
    //    but fails when CLI passes `--forbid-capabilities=untrusted=env`.
    p.mkfile(
        "vendor/untrusted/untrusted.spc",
        M"(import std::platform::env as penv;
pub fn compute(x: i32) i32 {
    let _ = penv::get("HOME");
    return x * 2;
}
)",
    );
    let r_env_ok = cli::superc_in(root, "build");
    assert(r_env_ok.ok(), "env allowed when not in forbid-capabilities");
    let r_env_ban = cli::superc_in(root, "build --forbid-capabilities=untrusted=env");
    assert(!r_env_ban.ok(), "CLI --forbid-capabilities rejects env import");
    assert(r_env_ban.out_has("forbids capability 'env'"), "CLI diagnostic names forbidden env capability");

    // 5. Wildcard `forbid-capabilities = ["*=all"]` blocks any vendor OS capability while allowing project.
    p.mkfile("build.toml", M"(bin = "app"
root = "main.spc"
forbid-capabilities = ["*=all"]
)");
    let r_star = cli::superc_in(root, "build");
    assert(
        !r_star.ok() && r_star.out_has("forbids capability 'env'"),
        "wildcard *=all blocks vendor std::platform::env",
    );
}
