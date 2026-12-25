// The build cache shared by the build engine and script builds: its base and shared directories
// (`.prelude` for prelude images, `.prove` for proof records, `.obj` for shared native objects), the 128-bit key mix, and the executable
// search of PATH. Its retention lives in build_system::build (`sweep`).
import stdlib;
import driver_shim as shim;
import std::platform::fs;
import std::platform::process;
import module::loader as loader;
import ast::ast as *;
import driver::util as *;
import target::table as tgt;

/// A temp file an interrupted install left behind is removed after this many seconds.
pub(package) const TMP_IDLE: i64 = 3600;

@platform(!windows)
extern "C" "unistd.h" {
    @import("access")
    fn c_access(path: *const char, mode: i32) i32;
}

@platform(!windows)
fn dir_writable(p: &mut String) bool {
    mkdir_p(p.as_str());
    return is_dir(p.as_str()) && unsafe c_access(p.cstr(), 2) == 0;
}

@platform(windows)
fn dir_writable(p: &mut String) bool {
    mkdir_p(p.as_str());
    return is_dir(p.as_str());
}

/// The build cache base: $SC_CACHE_DIR, else <home>/.super-c/cache (falling back to $TMPDIR/super-c-cache
/// when the home directory is not writable, e.g. inside a sandbox); empty when no home resolves.
pub(package) fn cache_base() String {
    let dir = stdlib::get_env("SC_CACHE_DIR").unwrap_or(String::new());
    if dir.len() != 0 {
        return dir;
    }
    let mut out = stdlib::get_env("HOME").unwrap_or(String::new());
    if out.len() == 0 {
        out = stdlib::get_env("USERPROFILE").unwrap_or(String::new());
    }
    if out.len() == 0 {
        return out;
    }
    out.push_str("/.super-c/cache");
    if dir_writable(&mut out) {
        return out;
    }
    let mut tmp = stdlib::get_env("TMPDIR").unwrap_or(String::new());
    if tmp.len() == 0 {
        tmp = stdlib::get_env("TEMP").unwrap_or(String::new());
    }
    if tmp.len() == 0 && PLATFORM != Platform::Windows {
        tmp.push_str("/tmp");
    }
    while tmp.len() > 1 && (tmp.as_str()[tmp.len() - 1] == b'/' || tmp.as_str()[tmp.len() - 1] == b'\\') {
        tmp.truncate(tmp.len() - 1);
    }
    if tmp.len() != 0 {
        tmp.push_str("/super-c-cache");
        if dir_writable(&mut tmp) {
            return tmp;
        }
    }
    return out;
}

// `<base>/<name>`, or empty when caching is disabled (SC_NO_CACHE set, or no resolvable home).
fn cache_subdir(name: str) String {
    let off = stdlib::getenv("SC_NO_CACHE");
    if off != null && unsafe *off != 0 as char {
        return String::new();
    }
    let base = cache_base();
    if base.len() == 0 {
        return base;
    }
    return loader::join2(&base, name);
}

/// The prelude images' directory name below the cache base.
pub(package) const PRELUDE_DIR: str<'static> = ".prelude";

/// The proof records' directory name below the cache base.
pub(package) const PROVE_DIR: str<'static> = ".prove";

/// The shared native objects' directory name below the cache base.
pub(package) const OBJ_DIR: str<'static> = ".obj";

/// The directory of the checked prelude images below the cache base, which every project and script
/// shares (the key holds the std directory, build settings, and compiler): empty when caching is
/// disabled.
pub(package) fn prelude_dir() String {
    return cache_subdir(PRELUDE_DIR);
}

/// The directory of the proof records below the cache base, which every project's builds share (the
/// proof key holds each module's sources and the compiler): empty when caching is disabled.
pub(package) fn prove_dir() String {
    return cache_subdir(PROVE_DIR);
}

/// The directory of shared content-addressed native objects below the cache base: empty when
/// caching or emit caching is disabled (`SC_NO_CACHE` or `SC_NO_EMIT_CACHE`).
pub(package) fn obj_dir() String {
    let off = stdlib::getenv("SC_NO_EMIT_CACHE");
    if off != null && unsafe *off != 0 as char {
        return String::new();
    }
    return cache_subdir(OBJ_DIR);
}

/// The real path of `p`; empty when it does not resolve.
pub(package) fn real_path(p: str) String {
    return loader::real_path_of(p);
}

/// Mix `n` bytes at `p` into the two key lanes. Two independent lanes: a cached result served for the
/// WRONG key would be silently wrong output, so the key is 128 bits, not 64.
pub(package) const fn ch_mix_bytes(h1: &mut u64, h2: &mut u64, p: *const u8, n: usize) {
    let mut a = *h1;
    let mut b = *h2;
    let mut i: usize = 0;
    while i + 8 <= n {
        let mut w: u64 = 0;
        let mut k: usize = 0;
        while k < 8 {
            w = w | (unsafe p[i + k]) as u64 << (k * 8) as u64;
            k = k + 1;
        }
        a = skey_mix(a, w);
        b = skey_mix(b, ~w);
        i = i + 8;
    }
    let mut tail: u64 = 0;
    let mut k: usize = 0;
    while i < n {
        tail = tail | (unsafe p[i]) as u64 << (k * 8) as u64;
        i = i + 1;
        k = k + 1;
    }
    a = skey_mix(a, tail ^ n as u64);
    b = skey_mix(b, ~(tail ^ n as u64));
    *h1 = a;
    *h2 = b;
}

/// Append `v` as 16 lowercase hex digits.
pub(package) fn hex64(v: u64, out: &mut String) {
    let d = "0123456789abcdef";
    let mut i = 16;
    while i > 0 {
        i = i - 1;
        out.push_byte(d.byte_at((v >> (i * 4) as u64 & 15u64) as usize));
    }
}

/// The executable the first word of `cmd` names: as given when it has a directory part, else the
/// first PATH entry holding it (`.exe` too on a Windows host). Returns its mtime; 0 when unresolved
/// (`out` then holds the bare word).
pub(package) fn which_path(cmd: str, out: &mut String) i64 {
    let mut e: usize = 0;
    while e < cmd.len() && cmd[e] != b' ' {
        e += 1;
    }
    let name = cmd.slice(0, e);
    let win = PLATFORM == Platform::Windows;
    let mut cand = String::new();
    let mut has_dir = false;
    for i in 0..name.len() {
        if name[i] == b'/' || name[i] == b'\\' {
            has_dir = true;
        }
    }
    if !has_dir {
        let pe = stdlib::get_env("PATH");
        if pe.is_some() {
            let pv = pe.unwrap();
            let path = pv.as_str();
            let sep = if win {
                b';'
            } else {
                b':'
            };
            let mut a: usize = 0;
            for i in 0..path.len() + 1 {
                if i == path.len() || path[i] == sep {
                    if i > a {
                        for x in 0..2 {
                            cand.clear();
                            cand.push_str(path.slice(a, i));
                            cand.push_byte(b'/');
                            cand.push_str(name);
                            if x == 1 {
                                cand.push_str(".exe");
                            }
                            let mt = file_mtime(&cand);
                            if mt != 0 {
                                out.push_string(&cand);
                                return mt;
                            }
                            if !win {
                                break;
                            }
                        }
                    }
                    a = i + 1;
                }
            }
        }
    }
    out.push_str(name);
    cand.clear();
    cand.push_str(name);
    return file_mtime(&cand);
}

/// The developer directory `xcode-select` chose (the target of `/var/db/xcode_select_link`); empty when
/// none is set.
pub(package) fn xcode_select_dir() String {
    return fs::readlink("/var/db/xcode_select_link").unwrap_or(String::new());
}
