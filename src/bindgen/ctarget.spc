// Target C environment builder for `bindgen::cpp`: merges predefined macro and `__has_*` layers
// from `bindgen::ctarget_data`, supplies built-in headers from `bindgen::ctarget_headers`, and
// locates target sysroot/SDK include and library directories without spawning a C compiler.
import stdlib;
import driver_shim as shim;
import std::platform::fs;
import module::loader as loader;
import driver::util as *;
import build_system::objcache as oc;
import bindgen::ctarget_data as data;
import bindgen::ctarget_headers as hdrs;
import target::table as tgt;

pub(package) const BUILTIN_DIR: str<'static> = "<super-c>";

/// Target C toolchain environment (predefined macros, feature probes, system include paths, frameworks,
/// and built-in shim headers) probed once per target for `bindgen` and `native_header_facts`.
pub(package) struct CTarget {
    pub(package) predefs: String,
    pub(package) has: Vector<str<'static>>,
    pub(package) sys_dirs: Vector<String>,
    pub(package) frameworks: Vector<String>,
    pub(package) headers: Vector<str<'static>>,
}

/// Return the built-in header text for `name`, or empty if none exists.
pub(package) const fn builtin_header(name: str) str<'static> {
    let hs: []hdrs::Header = hdrs::HEADERS;
    for i in 0..hs.len() {
        if hs[i].name == name {
            return hs[i].text;
        }
    }
    let ws: []hdrs::Header = hdrs::WASI_LIBC_HEADERS;
    for i in 0..ws.len() {
        if ws[i].name == name {
            return ws[i].text;
        }
    }
    return "";
}

fn merge_layers(ids: []u8, layers: []str<'static>, out: &mut Vector<str<'static>>) {
    let mut at = Map::<str<'static>, usize>::new();
    for k in 0..ids.len() {
        if ids[k] == 255 {
            break;
        }
        let mut it = layers[ids[k] as usize].lines();
        while let Some(line) = it.next() {
            let key = entry_name(line);
            if let Some(slot) = at.get(&key) {
                out.set(*slot, line);
            } else {
                at.insert(key, out.len());
                out.push(line);
            }
        }
    }
}

const fn entry_name<'a>(line: str<'a>) str<'a> {
    let mut e: usize = 0;
    while e < line.len() && line[e] != b' ' && line[e] != b'(' {
        e += 1;
    }
    return line.slice(0, e);
}

fn fill_tables(row: &data::Row, out: &mut CTarget) {
    let ver = data::PINNED_VERSION;
    let mut parts = ver.split(".");
    let major = parts.next().unwrap();
    let minor = parts.next().unwrap();
    let patch = parts.next().unwrap();
    out.predefs.format_into(
        "#define __clang_major__ {}\n#define __clang_minor__ {}\n#define __clang_patchlevel__ {}\n#define __clang_version__ \"{}\"\n#define __VERSION__ \"Clang {}\"\n",
        major,
        minor,
        patch,
        ver,
        ver,
    );
    let ml: []str<'static> = data::MACRO_LAYERS;
    let mut lines = Vector::<str<'static>>::new();
    merge_layers(row.layers, ml, &mut lines);
    for i in 0..lines.len() {
        out.predefs.push_str("#define ");
        out.predefs.push_str(lines[i]);
        out.predefs.push_byte(b'\n');
    }
    let hl: []str<'static> = data::HAS_LAYERS;
    merge_layers(row.layers, hl, &mut out.has);
}

fn fill_headers(arch: i32, out: &mut CTarget) {
    let hs: []hdrs::Header = hdrs::HEADERS;
    for i in 0..hs.len() {
        if (hs[i].arch >> arch as u8 & 1) != 0 {
            out.headers.push(hs[i].name);
        }
    }
}

fn fill_wasi_libc_headers(out: &mut CTarget) {
    let ws: []hdrs::Header = hdrs::WASI_LIBC_HEADERS;
    for i in 0..ws.len() {
        out.headers.push(ws[i].name);
    }
}

const fn trim_slashes(path: str) str {
    let mut e = path.len();
    while e > 0 && path[e - 1] == b'/' {
        e -= 1;
    }
    return path.slice(0, e);
}

fn push_dir(prefix: str, suffix: str, out: &mut Vector<String>) {
    let p = format("{}{}", prefix, suffix);
    if is_dir(&p) {
        out.push(p);
    }
}

fn no_sysroot(row: &data::Row, hint: str) bool {
    eprintln("super-c: no sysroot found for {}; {}", row.triple, hint);
    return false;
}

pub(package) fn apple_sdk(t: &tgt::Target, out: &mut String) bool {
    if tgt::os(t.os).sdk == tgt::SDK_NONE {
        let env = stdlib::get_env("SDKROOT").unwrap_or(String::new());
        let root = trim_slashes(&env);
        if root.len() != 0 && is_dir(root) {
            out.push_str(root);
            return true;
        }
    }
    if !tgt::os(unsafe shim::sc_host_platform()).darwin {
        return false;
    }
    let platform = t.apple_sdk;
    let devs = [
        stdlib::get_env("DEVELOPER_DIR").unwrap_or(String::new()),
        oc::xcode_select_dir(),
        String::from_str("/Library/Developer/CommandLineTools"),
    ];
    for d in devs {
        if d.len() == 0 {
            continue;
        }
        let xcode = format("{}/Platforms/{}.platform/Developer/SDKs/{}.sdk", d.as_str(), platform, platform);
        let tools = format("{}/SDKs/{}.sdk", d.as_str(), platform);
        for c in [xcode, tools] {
            if is_dir(&c) {
                out.push_string(&c);
                return true;
            }
        }
    }
    return false;
}

fn apple_dirs(t: &tgt::Target, row: &data::Row, sysroot: str, out: &mut CTarget) bool {
    let mut sdk = String::from_str(trim_slashes(sysroot));
    if sysroot.len() == 0 && !apple_sdk(t, &mut sdk) {
        return no_sysroot(row, "set SDKROOT or DEVELOPER_DIR, or pass the SDK path");
    }
    let base = sdk.as_str();
    push_dir(base, "/usr/local/include", &mut out.sys_dirs);
    out.sys_dirs.push(String::from_str(BUILTIN_DIR));
    push_dir(base, "/usr/include", &mut out.sys_dirs);
    push_dir(base, "/System/Library/Frameworks", &mut out.frameworks);
    push_dir(base, "/System/Library/SubFrameworks", &mut out.frameworks);
    push_dir(base, "/Library/Frameworks", &mut out.frameworks);
    return true;
}

fn elf_dirs(root: str, dir: str, out: &mut Vector<String>) {
    out.push(String::from_str(BUILTIN_DIR));
    push_dir(root, "/usr/local/include", out);
    let multiarch = format("/usr/include/{}", dir);
    push_dir(root, &multiarch, out);
    push_dir(root, "/include", out);
    push_dir(root, "/usr/include", out);
}

fn linux_dirs(t: &tgt::Target, row: &data::Row, sysroot: str, out: &mut CTarget) bool {
    if sysroot.len() == 0 {
        let multiarch = format("/usr/include/{}", row.dir);
        let native = unsafe shim::sc_host_platform() == t.os as i32 && unsafe shim::sc_host_arch() == t.isa as i32;
        let ok = is_dir("/usr/include") && (native || is_dir(&multiarch));
        if !ok {
            return no_sysroot(row, "pass the sysroot");
        }
    }
    elf_dirs(trim_slashes(sysroot), row.dir, &mut out.sys_dirs);
    return true;
}

fn android_dirs(row: &data::Row, sysroot: str, out: &mut CTarget) bool {
    let mut root = String::from_str(trim_slashes(sysroot));
    if sysroot.len() == 0 {
        if !ndk_llvm(&mut root) {
            return no_sysroot(row, "set ANDROID_NDK_HOME or pass the NDK sysroot");
        }
        root.push_str("/sysroot");
    }
    elf_dirs(&root, row.dir, &mut out.sys_dirs);
    return true;
}

fn mingw_root(dir: str, out: &mut String) bool {
    let mut names = Vector::<String>::new();
    let cc = stdlib::get_env("CC").unwrap_or(String::new());
    if cc.len() != 0 {
        names.push(cc);
    }
    names.push(format("{}-gcc", dir));
    names.push(format("{}-clang", dir));
    for n in ["gcc", "cc", "clang"] {
        names.push(String::from_str(n));
    }
    for i in 0..names.len() {
        let mut found = String::new();
        if oc::which_path(&names[i], &mut found) == 0 {
            continue;
        }
        let resolved = fs::realpath(&found);
        if resolved.is_err() {
            continue;
        }
        let real = resolved.unwrap();
        let bin = loader::dirname_of(&real);
        let root = loader::dirname_of(bin);
        if is_mingw_tree(root, dir) {
            out.push_str(root);
            return true;
        }
    }
    return false;
}

fn is_mingw_tree(root: str, dir: str) bool {
    let base = trim_slashes(root);
    for c in [format("{}/{}/include", base, dir), format("{}/include", base)] {
        let marker = format("{}/_mingw.h", c.as_str());
        if file_mtime(&marker) != 0 {
            return true;
        }
    }
    return false;
}

pub(package) fn mingw_lib_dirs(target: i32, arch: i32, sysroot: str, out: &mut Vector<String>) bool {
    let to = tgt::target_of(target, arch);
    if to.is_none() {
        return false;
    }
    let rows: []data::Row = data::ROWS;
    let row = &rows[to.unwrap().cenv as usize];
    let mut root = String::from_str(sysroot);
    if sysroot.len() == 0 && !mingw_root(row.dir, &mut root) || !is_mingw_tree(&root, row.dir) {
        return false;
    }
    let base = trim_slashes(&root);
    for d in [format("{}/{}/lib", base, row.dir), format("{}/lib", base)] {
        if is_dir(&d) {
            out.push(d);
        }
    }
    return true;
}

fn windows_dirs(row: &data::Row, sysroot: str, out: &mut CTarget) bool {
    let mut root = String::from_str(sysroot);
    if sysroot.len() == 0 && !mingw_root(row.dir, &mut root) {
        return no_sysroot(row, "put a mingw-w64 toolchain in PATH or pass its root");
    }
    if !is_mingw_tree(&root, row.dir) {
        eprintln("super-c: '{}' holds no mingw-w64 headers for {}", root.as_str(), row.triple);
        return false;
    }
    let base = trim_slashes(&root);
    out.sys_dirs.push(String::from_str(BUILTIN_DIR));
    let triple_inc = format("/{}/include", row.dir);
    let triple_usr = format("/{}/usr/include", row.dir);
    push_dir(base, &triple_inc, &mut out.sys_dirs);
    push_dir(base, &triple_usr, &mut out.sys_dirs);
    push_dir(base, "/include", &mut out.sys_dirs);
    return true;
}

fn wasm_dirs(row: &data::Row, sysroot: str, out: &mut CTarget) bool {
    let mut root = String::from_str(trim_slashes(sysroot));
    out.sys_dirs.push(String::from_str(BUILTIN_DIR));
    if sysroot.len() == 0 && !wasi_sysroot(&mut root) {
        return true;
    }
    let multiarch = format("/include/{}", row.dir);
    push_dir(&root, &multiarch, &mut out.sys_dirs);
    push_dir(&root, "/include", &mut out.sys_dirs);
    return true;
}

/// Populate `out` with the full C environment for `(target, arch)` and `sysroot` (auto-discovered
/// from SDK/NDK/PATH/WASI env vars when empty). Returns false with a stderr diagnostic on failure.
pub(package) fn c_target(target: i32, arch: i32, sysroot: str, out: &mut CTarget) bool {
    let to = tgt::target_of(target, arch);
    if to.is_none() {
        eprintln("super-c: no C environment for target code {} with arch code {}", target, arch);
        return false;
    }
    let tv = to.unwrap();
    let t = &tv;
    let rows: []data::Row = data::ROWS;
    let row = &rows[t.cenv as usize];
    *out = CTarget::new();
    let sr = tgt::os(target).sysroot;
    let ok = if sr == tgt::SYSROOT_APPLE {
        apple_dirs(t, row, sysroot, out)
    } else if sr == tgt::SYSROOT_LINUX {
        linux_dirs(t, row, sysroot, out)
    } else if sr == tgt::SYSROOT_ANDROID {
        android_dirs(row, sysroot, out)
    } else if sr == tgt::SYSROOT_MINGW {
        windows_dirs(row, sysroot, out)
    } else {
        wasm_dirs(row, sysroot, out)
    };
    if !ok {
        return false;
    }
    let builtin_wasi = sr == tgt::SYSROOT_WASI && sysroot.len() == 0 && out.sys_dirs.len() == 1;
    if !builtin_wasi && out.sys_dirs.len() <= 1 {
        eprintln("super-c: no system include directory found for {}", row.triple);
        return false;
    }
    fill_tables(row, out);
    fill_headers(arch, out);
    if builtin_wasi {
        fill_wasi_libc_headers(out);
    }
    return true;
}

/// Populate `out` with built-in headers and predefined macros only (no C library sysroot).
pub(package) fn builtin_target(target: i32, arch: i32, out: &mut CTarget) bool {
    let to = tgt::target_of(target, arch);
    if to.is_none() {
        return false;
    }
    let rows: []data::Row = data::ROWS;
    let row = &rows[to.unwrap().cenv as usize];
    *out = CTarget::new();
    out.sys_dirs.push(String::from_str(BUILTIN_DIR));
    fill_tables(row, out);
    fill_headers(arch, out);
    return true;
}

/// Populate `out` with built-in WASI Preview 1 libc headers (matching `std::rt::libc`) and
/// predefined macros, with no external sysroot directories.
pub(package) fn wasi_builtin_target(target: i32, arch: i32, out: &mut CTarget) bool {
    if !builtin_target(target, arch, out) {
        return false;
    }
    fill_wasi_libc_headers(out);
    return true;
}

fn undefine(predefs: &mut String, name: str) {
    let old = replace(predefs, String::new());
    let mut it = old.as_str().lines();
    while let Some(line) = it.next() {
        if !line.starts_with("#define ") || entry_name(line.slice(8, line.len())) != name {
            predefs.push_str(line);
            predefs.push_byte(b'\n');
        }
    }
}

fn define(predefs: &mut String, text: str) {
    undefine(predefs, entry_name(text));
    predefs.push_str("#define ");
    predefs.push_str(text);
    predefs.push_byte(b'\n');
}

const fn value_of<'a>(predefs: &'a String, name: str) str<'a> {
    let mut it = predefs.as_str().lines();
    while let Some(line) = it.next() {
        if line.starts_with("#define ") {
            let body = line.slice(8, line.len());
            if entry_name(body) == name && body.len() > name.len() {
                return body.slice(name.len() + 1, body.len());
            }
        }
    }
    return "";
}

fn apply_std(predefs: &mut String, std: str) bool {
    let mut strict = true;
    let mut name = std;
    if std.starts_with("gnu") {
        strict = false;
        name = std.slice(3, std.len());
    } else if !std.starts_with("c") {
        return false;
    } else {
        name = std.slice(1, std.len());
    }
    let version = if name == "89" || name == "90" {
        ""
    } else if name == "99" {
        "199901L"
    } else if name == "11" {
        "201112L"
    } else if name == "17" || name == "18" {
        "201710L"
    } else if name == "23" || name == "2x" {
        "202311L"
    } else if name == "2y" {
        "202400L"
    } else {
        return false;
    };
    if version.len() == 0 {
        undefine(predefs, "__STDC_VERSION__");
        undefine(predefs, "__GNUC_STDC_INLINE__");
        define(predefs, "__GNUC_GNU_INLINE__ 1");
    } else {
        define(predefs, format("__STDC_VERSION__ {}", version).as_str());
    }
    if strict {
        define(predefs, "__STRICT_ANSI__ 1");
        let names: []str<'static> = tgt::STRICT_UNDEFINED;
        for n in names {
            undefine(predefs, n);
        }
    }
    if name == "23" || name == "2x" || name == "2y" {
        let mut extra = Vector::<String>::new();
        let mut it = predefs.as_str().lines();
        while let Some(line) = it.next() {
            if line.starts_with("#define __") {
                let body = line.slice(8, line.len());
                let n = entry_name(body);
                if n.ends_with("_FMTx__") && body.ends_with("x\"") {
                    let stem = n.slice(0, n.len() - 7);
                    let val = body.slice(n.len() + 1, body.len() - 2);
                    extra.push(format("{}_FMTB__ {}B\"", stem, val));
                    extra.push(format("{}_FMTb__ {}b\"", stem, val));
                }
            }
        }
        let lock = String::from_str(value_of(predefs, "__CLANG_ATOMIC_CHAR_LOCK_FREE"));
        for i in 0..extra.len() {
            predefs.format_into("#define {}\n", extra[i].as_str());
        }
        predefs.format_into(
            "#define __CHAR8_TYPE__ unsigned char\n#define __CLANG_ATOMIC_CHAR8_T_LOCK_FREE {}\n#define __GCC_ATOMIC_CHAR8_T_LOCK_FREE {}\n",
            lock.as_str(),
            lock.as_str(),
        );
    }
    return true;
}

/// Apply whitespace-separated `-std=`, `-D`, `-U`, `-funsigned-char`, and `-fsigned-char` flags
/// to `out`'s predefined macros (last `-std=` wins and applies before `-D`/`-U`/char flags).
/// Errors: rejects unknown flags to stderr and returns false.
pub(package) fn apply_c_flags(flags: str, out: &mut CTarget) bool {
    let mut words = Vector::<String>::new();
    let mut a: usize = 0;
    for i in 0..flags.len() + 1 {
        if i == flags.len() || flags[i] == b' ' || flags[i] == b'\t' {
            if i > a {
                words.push(String::from_str(flags.slice(a, i)));
            }
            a = i + 1;
        }
    }
    let base = out.predefs.clone();
    let mut std = "";
    let mut at: usize = 0;
    while at < words.len() {
        let w = words[at].as_str();
        if w.starts_with("-std=") {
            std = w.slice(5, w.len());
        }
        at += 1;
    }
    if std.len() != 0 && !apply_std(&mut out.predefs, std) {
        eprintln("super-c: the C dialect '-std={}' is not modelled by bindgen's C environment", std);
        out.predefs = base;
        return false;
    }
    at = 0;
    while at < words.len() {
        let w = words[at].as_str();
        at += 1;
        if w.starts_with("-std=") {
            continue;
        }
        if w == "-funsigned-char" {
            define(&mut out.predefs, "__CHAR_UNSIGNED__ 1");
        } else if w == "-fsigned-char" {
            undefine(&mut out.predefs, "__CHAR_UNSIGNED__");
        } else if w.starts_with("-D") || w.starts_with("-U") {
            let mut arg = w.slice(2, w.len());
            if arg.len() == 0 && at < words.len() {
                arg = words[at].as_str();
                at += 1;
            }
            if arg.len() == 0 {
                eprintln("super-c: '{}' needs a macro name", w);
                out.predefs = base;
                return false;
            }
            if w.starts_with("-U") {
                undefine(&mut out.predefs, entry_name(arg));
            } else {
                let e = arg.find_byte(b'=');
                if e < 0 {
                    define(&mut out.predefs, format("{} 1", arg).as_str());
                } else {
                    define(
                        &mut out.predefs,
                        format("{} {}", arg.slice(0, e as usize), arg.slice(e as usize + 1, arg.len())).as_str(),
                    );
                }
            }
        } else {
            eprintln("super-c: the C flag '{}' is not modelled by bindgen's C environment", w);
            out.predefs = base;
            return false;
        }
    }
    return true;
}

extend CTarget {
    pub(package) fn new() CTarget {
        return CTarget {
            predefs: String::new(),
            has: Vector::<str<'static>>::new(),
            sys_dirs: Vector::<String>::new(),
            frameworks: Vector::<String>::new(),
            headers: Vector::<str<'static>>::new(),
        };
    }
}
