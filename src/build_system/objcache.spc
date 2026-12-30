// Shared compiler cache layout (`.prelude`, `.prove`, `.obj`), content hashing, and PATH lookup.
// Resolves `SC_CACHE_DIR`, `~/.super-c/cache`, or a writable temp fallback; `SC_NO_CACHE` disables
// all subdirs (returning empty) and `SC_NO_EMIT_CACHE` disables `.obj`.
import stdlib;
import driver_shim as shim;
import std::platform::fs;
import std::platform::process;
import module::loader as loader;
import ast::ast as *;
import driver::util as *;
import target::table as tgt;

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

pub(package) const PRELUDE_DIR: str<'static> = ".prelude";

pub(package) const PROVE_DIR: str<'static> = ".prove";

pub(package) const OBJ_DIR: str<'static> = ".obj";

pub(package) const INSPECT_DIR: str<'static> = ".inspect";

pub(package) const PLAY_DOC_DIR: str<'static> = ".play_doc";

pub(package) fn prelude_dir() String {
    return cache_subdir(PRELUDE_DIR);
}

pub(package) fn play_doc_dir() String {
    return cache_subdir(PLAY_DOC_DIR);
}

pub(package) fn prove_dir() String {
    return cache_subdir(PROVE_DIR);
}

pub(package) fn obj_dir() String {
    let off = stdlib::getenv("SC_NO_EMIT_CACHE");
    if off != null && unsafe *off != 0 as char {
        return String::new();
    }
    return cache_subdir(OBJ_DIR);
}

pub(package) fn inspect_dir(target: i32, arch: i32) String {
    let off = stdlib::getenv("SC_NO_EMIT_CACHE");
    if off != null && unsafe *off != 0 as char {
        return String::new();
    }
    let root = cache_subdir(INSPECT_DIR);
    if root.len() == 0 {
        return root;
    }
    let sub = format("{}-{}", tgt::os(target).name, tgt::isa(arch).name);
    return loader::join2(&root, &sub);
}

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

pub(package) fn hex64(v: u64, out: &mut String) {
    let d = "0123456789abcdef";
    let mut i = 16;
    while i > 0 {
        i = i - 1;
        out.push_byte(d.byte_at((v >> (i * 4) as u64 & 15u64) as usize));
    }
}

/// Resolve `cmd`'s executable via `PATH` into `out` and return its mtime, or 0 if missing.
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

pub(package) fn xcode_select_dir() String {
    return fs::readlink("/var/db/xcode_select_link").unwrap_or(String::new());
}

pub(package) const fn is_abs_path(s: str) bool {
    if s.len() == 0 {
        return false;
    }
    let c0 = s[0];
    if c0 == b'/' || c0 == b'\\' {
        return true;
    }
    return s.len() >= 3 && (c0 >= b'A' && c0 <= b'Z' || c0 >= b'a' && c0 <= b'z') && s[1] == b':' && (s[2] == b'/' || s[2] == b'\\');
}

const fn lz4_rd32(s: []u8, i: usize) u32 {
    return s[i] as u32 | s[i + 1] as u32 << 8 | s[i + 2] as u32 << 16 | s[i + 3] as u32 << 24;
}

fn lz4_put_len(out: &mut Vector<u8>, mut extra: usize) {
    for _ in 0..extra / 255 + 1 {
        if extra >= 255 {
            out.push(255u8);
            extra -= 255;
        } else {
            out.push(extra as u8);
            return;
        }
    }
}

/// Compress `src` into an LZ4 block appended to `out` (zero external dependencies).
pub(package) fn lz4_encode(src: []u8, out: &mut Vector<u8>) {
    let n = src.len();
    if n == 0 {
        return;
    }
    let mut ht = Vector::<u32>::new();
    ht.resize_default(4096);
    let mut anchor: usize = 0;
    let mut i: usize = 0;
    let limit = if n > 12 {
        n - 12
    } else {
        0
    };
    let match_end = if n > 5 {
        n - 5
    } else {
        0
    };
    for _ in 0..n + 1 {
        if i >= limit {
            break;
        }
        let v = lz4_rd32(src, i);
        let h = (v.wrapping_mul(2654435761u32) >> 20) as usize;
        let prev = ht[h];
        ht[h] = (i + 1) as u32;
        if prev != 0 {
            let p = (prev - 1) as usize;
            let dist = i - p;
            if dist > 0 && dist <= 65535 && lz4_rd32(src, p) == v {
                let mut ml: usize = 4;
                while i + ml < match_end && src[p + ml] == src[i + ml] {
                    ml += 1;
                }
                let lit = i - anchor;
                let t_lit: u8 = if lit >= 15 {
                    15u8
                } else {
                    lit as u8
                };
                let ml_ex = ml - 4;
                let t_ml: u8 = if ml_ex >= 15 {
                    15u8
                } else {
                    ml_ex as u8
                };
                out.push(t_lit << 4 | t_ml);
                if lit >= 15 {
                    lz4_put_len(out, lit - 15);
                }
                if lit != 0 {
                    out.extend_from_slice(src[anchor..i]);
                }
                out.push((dist & 0xFF) as u8);
                out.push((dist >> 8 & 0xFF) as u8);
                if ml_ex >= 15 {
                    lz4_put_len(out, ml_ex - 15);
                }
                i += ml;
                anchor = i;
                continue;
            }
        }
        i += 1;
    }
    let lit = n - anchor;
    let t_lit: u8 = if lit >= 15 {
        15u8
    } else {
        lit as u8
    };
    out.push(t_lit << 4);
    if lit >= 15 {
        lz4_put_len(out, lit - 15);
    }
    if lit != 0 {
        out.extend_from_slice(src[anchor..n]);
    }
}

/// Decompress an LZ4 block `src` of expected uncompressed size `raw_len` into `out`.
/// Returns `false` if the stream is malformed, truncated, or does not decode to exactly `raw_len` bytes.
pub(package) fn lz4_decode(src: []u8, raw_len: usize, out: &mut Vector<u8>) bool {
    out.truncate(0);
    if raw_len == 0 {
        return src.len() == 0;
    }
    if src.len() == 0 {
        return false;
    }
    out.reserve(raw_len);
    let mut si: usize = 0;
    let sn = src.len();
    for _ in 0..sn + 1 {
        if si >= sn {
            break;
        }
        let tok = src[si];
        si += 1;
        let mut lit = (tok >> 4) as usize;
        if lit == 15 {
            let mut more = true;
            for _ in 0..sn + 1 {
                if si >= sn {
                    return false;
                }
                let b = src[si] as usize;
                si += 1;
                if lit > raw_len - out.len() || b > raw_len - out.len() - lit {
                    return false;
                }
                lit += b;
                if b != 255 {
                    more = false;
                    break;
                }
            }
            if more {
                return false;
            }
        }
        if lit > sn - si || lit > raw_len - out.len() {
            return false;
        }
        if lit != 0 {
            out.extend_from_slice(src[si..si + lit]);
            si += lit;
        }
        if si == sn {
            break;
        }
        if sn - si < 2 {
            return false;
        }
        let off = src[si] as usize | src[si + 1] as usize << 8;
        si += 2;
        if off == 0 || off > out.len() {
            return false;
        }
        let mut ml = (tok & 15) as usize + 4;
        if (tok & 15) == 15 {
            let mut more = true;
            for _ in 0..sn + 1 {
                if si >= sn {
                    return false;
                }
                let b = src[si] as usize;
                si += 1;
                if ml > raw_len - out.len() || b > raw_len - out.len() - ml {
                    return false;
                }
                ml += b;
                if b != 255 {
                    more = false;
                    break;
                }
            }
            if more {
                return false;
            }
        }
        if ml > raw_len - out.len() {
            return false;
        }
        let base = out.len() - off;
        for k in 0..ml {
            let b = out[base + k];
            out.push(b);
        }
    }
    return out.len() == raw_len && si == sn;
}
