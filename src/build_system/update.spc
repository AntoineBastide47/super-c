// Self-updater (`super-c update`) fetching GitHub Release archives for the host target.
// Stages the new binary (and adjacent `std/`/`ffi/` trees in installed layouts, never in a source
// checkout) beside the live path before renaming so failures leave the existing install intact.
import build_system::build as bsys;
import build_system::ext as ext;
import build_system::objcache as ocache;
import build_system::version as ver;
import driver::util as *;
import module::loader as loader;
import stdio;
import stdlib;
import std::platform::clock as clock;
import std::platform::entropy as entropy;
import std::platform::fs;
import std::platform::process;
import target::table as tgt;

const RELEASES_PAGE: str = "https://github.com/AntoineBastide47/super-c/releases";
const LATEST_RELEASE_URL: str = "https://github.com/AntoineBastide47/super-c/releases/latest";
const DEFAULT_BASE_URL: str = "https://github.com/AntoineBastide47/super-c/releases/latest/download";
const CHECK_TTL_SECS: i64 = 86400;

@platform(macos | ios | linux | android)
extern "C" "unistd.h" {
    fn isatty(fd: i32) i32;
}

@platform(macos | ios | linux | android)
fn stderr_is_tty() bool {
    return unsafe isatty(2) != 0;
}

@platform(windows)
extern "C" "windows.h" {
    fn GetStdHandle(which: u32) *mut void;
    fn GetConsoleMode(handle: *mut void, mode: *mut u32) i32;
}

@platform(windows)
fn stderr_is_tty() bool {
    // STD_ERROR_HANDLE ((DWORD)-12).
    let h = unsafe GetStdHandle(4294967284u32);
    let mut mode: u32 = 0;
    return unsafe GetConsoleMode(h, &mut mode) != 0;
}

@platform(wasm)
fn stderr_is_tty() bool {
    return false;
}

/// Parsed `major.minor.patch` release version compared during `super-c update` checks.
pub(package) struct Semver {
    pub(package) major: u64,
    pub(package) minor: u64,
    pub(package) patch: u64,
}

const fn parse_u64_part(s: str, i: &mut usize) Option<u64> {
    let start = *i;
    let mut v: u64 = 0;
    while *i < s.len() {
        let c = s.byte_at(*i);
        if c < b'0' || c > b'9' {
            break;
        }
        let d = (c - b'0') as u64;
        if v > (18446744073709551615u64 - d) / 10u64 {
            return None;
        }
        v = v * 10u64 + d;
        *i += 1;
    }
    if *i == start {
        return None;
    }
    return Some(v);
}

pub(package) const fn parse_tag(tag: str) Option<Semver> {
    let mut i: usize = 0;
    if tag.len() > 0 && tag.byte_at(0) == b'v' {
        i = 1;
    }
    let maj = parse_u64_part(tag, &mut i)?;
    if i >= tag.len() || tag.byte_at(i) != b'.' {
        return None;
    }
    i += 1;
    let min = parse_u64_part(tag, &mut i)?;
    if i >= tag.len() || tag.byte_at(i) != b'.' {
        return None;
    }
    i += 1;
    let pat = parse_u64_part(tag, &mut i)?;
    if i != tag.len() {
        return None;
    }
    return Some(Semver { major: maj, minor: min, patch: pat });
}

pub(package) const fn is_newer_tag(current: str, latest: str) bool {
    let c = switch parse_tag(current) {
        Some(v) => v,
        None => {
            return false;
        },
    };
    let l = switch parse_tag(latest) {
        Some(v) => v,
        None => {
            return false;
        },
    };
    if l.major != c.major {
        return l.major > c.major;
    }
    if l.minor != c.minor {
        return l.minor > c.minor;
    }
    return l.patch > c.patch;
}

const fn ascii_eq_ignore_case(a: str, b: str) bool {
    if a.len() != b.len() {
        return false;
    }
    for i in 0..a.len() {
        if tgt::asm_lower(a.byte_at(i)) != tgt::asm_lower(b.byte_at(i)) {
            return false;
        }
    }
    return true;
}

pub(package) const fn parse_location_tag(headers: str) str {
    let mut start: usize = 0;
    while start < headers.len() {
        let mut end = start;
        while end < headers.len() && headers.byte_at(end) != b'\n' {
            end += 1;
        }
        let mut line = headers.slice(start, end);
        if line.len() > 0 && line.byte_at(line.len() - 1) == b'\r' {
            line = line.slice(0, line.len() - 1);
        }
        start = if end < headers.len() {
            end + 1
        } else {
            end
        };
        if line.len() < 9 || !ascii_eq_ignore_case(line.slice(0, 9), "location:") {
            continue;
        }
        let mut val = line.slice(9, line.len());
        while val.len() > 0 && (val.byte_at(0) == b' ' || val.byte_at(0) == b'\t') {
            val = val.slice(1, val.len());
        }
        while val.len() > 0 && (val.byte_at(val.len() - 1) == b' ' || val.byte_at(val.len() - 1) == b'\t') {
            val = val.slice(0, val.len() - 1);
        }
        let marker = "/releases/tag/";
        let pos = val.find(marker);
        if pos < 0 {
            continue;
        }
        let mut tag = val.slice(pos as usize + marker.len(), val.len());
        let mut cut: usize = 0;
        while cut < tag.len() {
            let c = tag.byte_at(cut);
            if c == b'/' || c == b'?' || c == b'#' || c == b' ' || c == b'\t' {
                break;
            }
            cut += 1;
        }
        tag = tag.slice(0, cut);
        if parse_tag(tag).is_some() {
            return tag;
        }
    }
    return "";
}

pub(package) const fn parse_cache_entry(text: str) Option<(i64, str)> {
    let mut line = text;
    while line.len() > 0 && (line.byte_at(line.len() - 1) == b'\n' || line.byte_at(line.len() - 1) == b'\r') {
        line = line.slice(0, line.len() - 1);
    }
    let tab = line.find_byte(b'\t');
    if tab <= 0 {
        return None;
    }
    let ts = line.slice(0, tab as usize).parse_i64()?;
    let tag = line.slice(tab as usize + 1, line.len());
    return Some((ts, tag));
}

const fn archive_stem(asset: str) str {
    if asset.ends_with(".tar.gz") {
        return asset.slice(0, asset.len() - 7);
    }
    if asset.ends_with(".zip") {
        return asset.slice(0, asset.len() - 4);
    }
    return asset;
}

fn is_file(path: str) bool {
    return fs::stat(path).map(|m: fs::Metadata| m.kind == fs::FileKind::File).unwrap_or(false);
}

fn is_source_checkout(dir: str) bool {
    let git_entry = loader::join2(dir, ".git");
    if fs::lstat(&git_entry).is_ok() {
        return true;
    }
    let main_src = loader::join2(dir, "src/main.spc");
    return is_file(&main_src);
}

fn detect_dist_root(exe: str) String {
    let exe_dir = loader::dirname_of(exe);
    let sib_std = loader::join2(exe_dir, "std");
    if is_dir(&sib_std) && !is_source_checkout(exe_dir) {
        return String::from_str(exe_dir);
    }
    if loader::basename_of(exe_dir) == "bin" {
        let parent = loader::dirname_of(exe_dir);
        if parent.len() != 0 && parent != exe_dir && parent != "." {
            let par_std = loader::join2(parent, "std");
            if is_dir(&par_std) && !is_source_checkout(parent) {
                return String::from_str(parent);
            }
        }
    }
    return String::new();
}

fn files_equal(a: str, b: str) bool {
    let ra = fs::open(a, fs::OpenOptions { read: true });
    if ra.is_err() {
        return false;
    }
    let rb = fs::open(b, fs::OpenOptions { read: true });
    if rb.is_err() {
        return false;
    }
    let mut fa = ra.unwrap();
    let mut fb = rb.unwrap();
    let mut ba = Array::<u8, 16384>::new();
    let mut bb = Array::<u8, 16384>::new();
    loop {
        let mut na: usize = 0;
        while na < 16384 {
            switch fa.read(ba.as_mut_slice()[na..16384]) {
                Ok(n) => {
                    if n == 0 {
                        break;
                    }
                    na += n;
                },
                Err(_) => {
                    return false;
                },
            }
        }
        let mut nb: usize = 0;
        while nb < 16384 {
            switch fb.read(bb.as_mut_slice()[nb..16384]) {
                Ok(n) => {
                    if n == 0 {
                        break;
                    }
                    nb += n;
                },
                Err(_) => {
                    return false;
                },
            }
        }
        if na != nb || ba.as_slice()[0..na] != bb.as_slice()[0..nb] {
            return false;
        }
        if na == 0 {
            return true;
        }
    }
}

fn make_temp_dir(pid: u32) String {
    let base = fs::temp_dir().unwrap_or(String::from_str("/tmp"));
    let hex: str = "0123456789abcdef";
    for attempt in 0u32..64u32 {
        let mut raw: [u8; 8] = [0; 8];
        let _ = entropy::fill(&mut raw[0..8]);
        let mut tag = String::with_capacity(16);
        for k in 0..8 {
            let b = raw[k];
            tag.push_byte(hex.byte_at((b >> 4) as usize));
            tag.push_byte(hex.byte_at((b & 0x0f) as usize));
        }
        let leaf = format("super-c-update-{}-{}-{}", pid, attempt, tag.as_str());
        let dir = loader::join2(&base, &leaf);
        if fs::mkdir(&dir).is_ok() {
            return dir;
        }
    }
    return String::new();
}

@platform(windows)
const fn ps_quote(s: str) String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push_byte(b'\'');
    for i in 0..s.len() {
        let c = s.byte_at(i);
        if c == b'\'' {
            out.push_byte(b'\'');
        }
        out.push_byte(c);
    }
    out.push_byte(b'\'');
    return out;
}

@platform(!windows)
fn download_archive(url: str, dst: str) bool {
    let mut args = Vector::<String>::new();
    push_arg(&mut args, "curl");
    push_arg(&mut args, "-fsSL");
    push_arg(&mut args, "--connect-timeout");
    push_arg(&mut args, "15");
    push_arg(&mut args, "-o");
    push_arg(&mut args, dst);
    push_arg(&mut args, url);
    let rc = exec_args(&args, "");
    if rc == 0 {
        return true;
    }
    if rc < 0 {
        let mut wargs = Vector::<String>::new();
        push_arg(&mut wargs, "wget");
        push_arg(&mut wargs, "-qO");
        push_arg(&mut wargs, dst);
        push_arg(&mut wargs, url);
        return exec_args(&wargs, "") == 0;
    }
    return false;
}

@platform(windows)
fn download_archive(url: str, dst: str) bool {
    let mut args = Vector::<String>::new();
    push_arg(&mut args, "curl.exe");
    push_arg(&mut args, "-fsSL");
    push_arg(&mut args, "--connect-timeout");
    push_arg(&mut args, "15");
    push_arg(&mut args, "-o");
    push_arg(&mut args, dst);
    push_arg(&mut args, url);
    let rc = exec_args(&args, "");
    if rc == 0 {
        return true;
    }
    if rc < 0 {
        let qurl = ps_quote(url);
        let qdst = ps_quote(dst);
        let cmd = format("Invoke-WebRequest -UseBasicParsing -Uri {} -OutFile {}", qurl.as_str(), qdst.as_str());
        let mut pargs = Vector::<String>::new();
        push_arg(&mut pargs, "powershell");
        push_arg(&mut pargs, "-NoProfile");
        push_arg(&mut pargs, "-NonInteractive");
        push_arg(&mut pargs, "-Command");
        pargs.push(cmd);
        return exec_args(&pargs, "") == 0;
    }
    return false;
}

@platform(!windows)
fn extract_archive(archive: str, out_dir: str, is_zip: bool) bool {
    let mut args = Vector::<String>::new();
    if is_zip {
        push_arg(&mut args, "unzip");
        push_arg(&mut args, "-q");
        push_arg(&mut args, archive);
        push_arg(&mut args, "-d");
        push_arg(&mut args, out_dir);
    } else {
        push_arg(&mut args, "tar");
        push_arg(&mut args, "-xzf");
        push_arg(&mut args, archive);
        push_arg(&mut args, "-C");
        push_arg(&mut args, out_dir);
    }
    return exec_args(&args, "") == 0;
}

@platform(windows)
fn extract_archive(archive: str, out_dir: str, is_zip: bool) bool {
    if is_zip {
        let sys_tar = "C:/Windows/System32/tar.exe";
        if is_file(sys_tar) {
            let mut targs = Vector::<String>::new();
            push_arg(&mut targs, sys_tar);
            push_arg(&mut targs, "-xf");
            push_arg(&mut targs, archive);
            push_arg(&mut targs, "-C");
            push_arg(&mut targs, out_dir);
            if exec_at(sys_tar, &targs, "") == 0 {
                return true;
            }
        }
        let qarc = ps_quote(archive);
        let qout = ps_quote(out_dir);
        let cmd = format("Expand-Archive -Force -LiteralPath {} -DestinationPath {}", qarc.as_str(), qout.as_str());
        let mut pargs = Vector::<String>::new();
        push_arg(&mut pargs, "powershell");
        push_arg(&mut pargs, "-NoProfile");
        push_arg(&mut pargs, "-NonInteractive");
        push_arg(&mut pargs, "-Command");
        pargs.push(cmd);
        return exec_args(&pargs, "") == 0;
    }
    let mut args = Vector::<String>::new();
    push_arg(&mut args, "tar");
    push_arg(&mut args, "-xzf");
    push_arg(&mut args, archive);
    push_arg(&mut args, "-C");
    push_arg(&mut args, out_dir);
    return exec_args(&args, "") == 0;
}

fn find_archive_root(extract_dir: str, stem: str, bin_name: str) Option<String> {
    let nested = loader::join2(extract_dir, stem);
    let nested_bin = loader::join2(&nested, bin_name);
    if is_file(&nested_bin) {
        return Some(nested);
    }
    let flat_bin = loader::join2(extract_dir, bin_name);
    if is_file(&flat_bin) {
        return Some(String::from_str(extract_dir));
    }
    return None;
}

fn swap_staged_dir(staged: str, dst: str, pid: u32) bool {
    let old = format("{}.old.{}", dst, pid);
    let _ = fs::remove_all(&old);
    let had_old = is_dir(dst);
    if had_old && fs::rename(dst, &old).is_err() {
        let _ = fs::remove_all(staged);
        return false;
    }
    if fs::rename(staged, dst).is_err() {
        if had_old {
            let _ = fs::rename(&old, dst);
        }
        let _ = fs::remove_all(staged);
        return false;
    }
    if had_old {
        let _ = fs::remove_all(&old);
    }
    return true;
}

fn fetch_headers(url: str, dst: str) bool {
    let mut args = Vector::<String>::new();
    push_arg(&mut args, pick(PLATFORM == Platform::Windows, "curl.exe", "curl"));
    push_arg(&mut args, "-sSI");
    push_arg(&mut args, "--connect-timeout");
    push_arg(&mut args, "3");
    push_arg(&mut args, "--max-time");
    push_arg(&mut args, "5");
    push_arg(&mut args, url);
    return exec_args(&args, dst) == 0;
}

fn cache_path() String {
    let base = ocache::cache_base();
    if base.len() == 0 {
        return base;
    }
    return loader::join2(&base, "update-check");
}

fn write_cache_at(path: str, checked_at: i64, tag: str) {
    mkdir_p(loader::dirname_of(path));
    let body = format("{}\t{}\n", checked_at, tag);
    let _ = write_file_atomic(path, &body);
}

fn env_set(name: str) bool {
    let v = stdlib::get_env(name).unwrap_or(String::new());
    return v.len() != 0;
}

pub(package) fn fetch_latest_tag(url: str) String {
    if PLATFORM == Platform::Wasm || !process_allowed("curl") {
        return String::new();
    }
    let pid = process::pid().unwrap_or(0);
    let tmp_dir = make_temp_dir(pid);
    if tmp_dir.len() == 0 {
        return String::new();
    }
    let hdr = loader::join2(&tmp_dir, "headers");
    let mut out = String::new();
    if fetch_headers(url, &hdr) {
        if let Some(text) = loader::read_file(&hdr) {
            out.push_str(parse_location_tag(&text));
        }
    }
    let _ = fs::remove_all(&tmp_dir);
    return out;
}

fn spawn_background_check(exe: str) {
    let argv: [str; 3] = [exe, "update", "--check"];
    let mut cmd = process::Command::new(argv[0..3]);
    cmd.program = Some(exe);
    cmd.stdin = process::Redirect::Null;
    cmd.stdout = process::Redirect::Null;
    cmd.stderr = process::Redirect::Null;
    // Detached: dropping `Child` neither waits nor kills, so the parent exits without blocking.
    let _ = process::spawn(cmd);
}

/// Evaluate the 24h TTL update cache at `now_secs`, returning `(notice, should_refresh)`.
/// Stamps `cache_file` before requesting a refresh so concurrent runs spawn at most one check per TTL.
pub(package) fn check_notice(current_tag: str, exe: str, cache_file: str, now_secs: i64) (String, bool) {
    if current_tag.len() == 0 || exe.len() == 0 || is_source_checkout(loader::dirname_of(exe)) {
        return (String::new(), false);
    }
    if let Some(text) = loader::read_file(cache_file) {
        if let Some((checked_at, cached_tag)) = parse_cache_entry(&text) {
            let notice = if is_newer_tag(current_tag, cached_tag) {
                format(
                    "note: a newer super-c release is available ({} -> {}); run `super-c update`",
                    current_tag,
                    cached_tag,
                )
            } else {
                String::new()
            };
            if now_secs >= checked_at && now_secs - checked_at < CHECK_TTL_SECS {
                return (notice, false);
            }
            write_cache_at(cache_file, now_secs, cached_tag);
            return (notice, true);
        }
    }
    write_cache_at(cache_file, now_secs, "");
    return (String::new(), true);
}

/// Print a cached release notice and spawn a detached refresh when expired.
/// No-op on dev builds, source checkouts, CI, WASI, non-TTY stderr, or when `SC_NO_UPDATE_CHECK` is set.
pub(package) fn maybe_notify_update() {
    if PLATFORM == Platform::Wasm || ver::RELEASE_TAG.len() == 0 {
        return;
    }
    if env_set("CI") || env_set("SC_NO_UPDATE_CHECK") || !stderr_is_tty() || !ext::may_start_process() {
        return;
    }
    let raw_exe = exe_path();
    if raw_exe.len() == 0 {
        return;
    }
    let resolved = loader::real_path_of(&raw_exe);
    let exe = if resolved.len() != 0 {
        resolved
    } else {
        raw_exe
    };
    let cp = cache_path();
    if cp.len() == 0 {
        return;
    }
    let now = clock::wall_ns() / 1000000000;
    let (notice, refresh) = check_notice(ver::RELEASE_TAG, &exe, &cp, now);
    if notice.len() != 0 {
        eprintln("{}", notice.as_str());
    }
    if refresh {
        spawn_background_check(&exe);
    }
}

pub(package) fn run_check() i32 {
    if PLATFORM == Platform::Wasm {
        eprintln("update: update checks are not supported under WASI; see {}", RELEASES_PAGE);
        return 1;
    }
    let latest = fetch_latest_tag(LATEST_RELEASE_URL);
    let now = clock::wall_ns() / 1000000000;
    let cp = cache_path();
    if cp.len() != 0 {
        if latest.len() != 0 {
            write_cache_at(&cp, now, &latest);
        } else {
            let prev = loader::read_file(&cp).unwrap_or(String::new());
            let prev_tag = switch parse_cache_entry(&prev) {
                Some((_, t)) => t,
                None => "",
            };
            write_cache_at(&cp, now, prev_tag);
        }
    }
    if latest.len() == 0 {
        eprintln("update: could not check for updates (see {})", RELEASES_PAGE);
        return 1;
    }
    if ver::RELEASE_TAG.len() != 0 {
        if is_newer_tag(ver::RELEASE_TAG, &latest) {
            println("update available: {} -> {} (run `super-c update`)", ver::RELEASE_TAG, latest.as_str());
        } else {
            println("up to date ({})", ver::RELEASE_TAG);
        }
    } else {
        println("latest release: {} (running local build)", latest.as_str());
    }
    return 0;
}

pub(package) fn run_update() i32 {
    if PLATFORM == Platform::Wasm {
        let trow = tgt::target_of(tgt::host_os(), tgt::host_isa());
        let asset = if trow.is_none() {
            ""
        } else {
            trow.unwrap().release_asset
        };
        eprintln("update: self-update is not supported under WASI; download {} from {}", asset, RELEASES_PAGE);
        return 1;
    }
    let raw_exe = exe_path();
    if raw_exe.len() == 0 {
        eprintln("update: cannot determine the path of the running executable");
        return 1;
    }
    let resolved = loader::real_path_of(&raw_exe);
    let exe = if resolved.len() != 0 {
        resolved
    } else {
        raw_exe
    };
    let rc = update_from(DEFAULT_BASE_URL, &exe);
    if rc == 0 {
        let cp = cache_path();
        if cp.len() != 0 {
            let _ = fs::unlink(&cp);
        }
    }
    return rc;
}

/// Self-update the `super-c` binary at `exe` from release index `base_url`: check the latest host
/// release archive, download and verify its SHA-256 digest, extract to a staging directory, and
/// atomically replace the running binary and bundled `std/`. Returns 0 on success or already up to date.
pub(package) fn update_from(base_url: str, exe: str) i32 {
    let os = tgt::host_os();
    let isa = tgt::host_isa();
    let trow = tgt::target_of(os, isa);
    if trow.is_none() {
        eprintln("update: unsupported host platform");
        return 1;
    }
    let asset = trow.unwrap().release_asset;
    if asset.len() == 0 {
        eprintln("update: no release archive for {}-{}; see {}", tgt::os(os).name, tgt::isa(isa).name, RELEASES_PAGE);
        return 1;
    }
    if PLATFORM == Platform::Wasm {
        eprintln("update: self-update is not supported under WASI; download {} from {}", asset, RELEASES_PAGE);
        return 1;
    }
    if !process_allowed("curl") {
        return 1;
    }

    let mut base = base_url;
    while base.len() > 0 && base[base.len() - 1] == b'/' {
        base = base.slice(0, base.len() - 1);
    }
    let url = format("{}/{}", base, asset);

    let pid = process::pid().unwrap_or(0);
    let tmp_dir = make_temp_dir(pid);
    if tmp_dir.len() == 0 {
        eprintln("update: cannot create a temporary directory");
        return 1;
    }
    let archive = loader::join2(&tmp_dir, asset);
    let extract_dir = loader::join2(&tmp_dir, "extract");
    mkdir_p(&extract_dir);

    println("downloading {} ...", asset);
    if !download_archive(&url, &archive) {
        eprintln("update: failed to download {} (see {})", url.as_str(), RELEASES_PAGE);
        let _ = fs::remove_all(&tmp_dir);
        return 1;
    }
    if !extract_archive(&archive, &extract_dir, asset.ends_with(".zip")) {
        eprintln("update: failed to extract {}", asset);
        let _ = fs::remove_all(&tmp_dir);
        return 1;
    }

    let bin_name = bsys::exe_name("super-c", os);
    let root_opt = find_archive_root(&extract_dir, archive_stem(asset), &bin_name);
    if root_opt.is_none() {
        eprintln("update: downloaded archive does not contain '{}'", bin_name.as_str());
        let _ = fs::remove_all(&tmp_dir);
        return 1;
    }
    let root = root_opt.unwrap();
    let new_bin = loader::join2(&root, &bin_name);
    let dist_root = detect_dist_root(exe);
    let dist_std = if dist_root.len() != 0 {
        loader::join2(&dist_root, "std")
    } else {
        String::new()
    };
    let dist_ffi = if dist_root.len() != 0 {
        loader::join2(&dist_root, "ffi")
    } else {
        String::new()
    };
    let dist_prove = if dist_root.len() != 0 {
        loader::join2(&dist_root, "prove")
    } else {
        String::new()
    };
    let dist_prelude = if dist_root.len() != 0 {
        loader::join2(&dist_root, "prelude")
    } else {
        String::new()
    };

    let src_prove = loader::join2(&root, "prove");
    let src_prelude = loader::join2(&root, "prelude");
    let dist_ready = dist_root.len() == 0 || is_dir(&dist_std) && is_dir(&dist_ffi) && (!is_dir(&src_prove) || is_dir(
        &dist_prove,
    )) && (!is_dir(&src_prelude) || is_dir(&dist_prelude));
    if files_equal(exe, &new_bin) && dist_ready {
        let _ = fs::remove_all(&tmp_dir);
        println("already up to date ({})", exe);
        return 0;
    }

    let tmp_bin = format("{}.tmp.{}", exe, pid);
    if !copy_file(&new_bin, &tmp_bin) {
        let _ = fs::unlink(&tmp_bin);
        let _ = fs::remove_all(&tmp_dir);
        eprintln("update: cannot write '{}'", tmp_bin.as_str());
        return 1;
    }
    let _ = fs::set_permissions(&tmp_bin, 0o755);

    let mut staged_std = String::new();
    let mut staged_ffi = String::new();
    let mut staged_prove = String::new();
    let mut staged_prelude = String::new();
    if dist_root.len() != 0 {
        let mut stage_ok = true;
        let sub_names: [str; 4] = ["std", "ffi", "prove", "prelude"];
        let dists: [str; 4] = [dist_std.as_str(), dist_ffi.as_str(), dist_prove.as_str(), dist_prelude.as_str()];
        let mut staged_paths = [String::new(), String::new(), String::new(), String::new()];
        for si in 0..4usize {
            let src_sub = loader::join2(&root, sub_names[si]);
            if is_dir(&src_sub) {
                let st = format("{}.new.{}", dists[si], pid);
                let _ = fs::remove_all(&st);
                if !bsys::copy_tree(&src_sub, &st, 0) {
                    let _ = fs::remove_all(&st);
                    eprintln("update: cannot stage '{}'", dists[si]);
                    stage_ok = false;
                    break;
                }
                staged_paths[si] = st;
            }
        }
        staged_std = replace(&mut staged_paths[0], String::new());
        staged_ffi = replace(&mut staged_paths[1], String::new());
        staged_prove = replace(&mut staged_paths[2], String::new());
        staged_prelude = replace(&mut staged_paths[3], String::new());
        if !stage_ok {
            let _ = fs::unlink(&tmp_bin);
            for s in [&staged_std, &staged_ffi, &staged_prove, &staged_prelude] {
                if s.len() != 0 {
                    let _ = fs::remove_all(s.as_str());
                }
            }
            let _ = fs::remove_all(&tmp_dir);
            return 1;
        }
    }

    if fs::rename(&tmp_bin, exe).is_err() {
        let _ = fs::unlink(&tmp_bin);
        for s in [&staged_std, &staged_ffi, &staged_prove, &staged_prelude] {
            if s.len() != 0 {
                let _ = fs::remove_all(s.as_str());
            }
        }
        let _ = fs::remove_all(&tmp_dir);
        eprintln("update: cannot replace '{}'", exe);
        return 1;
    }

    let mut trees_ok = true;
    if staged_std.len() != 0 && !swap_staged_dir(&staged_std, &dist_std, pid) {
        eprintln("update: cannot replace '{}'", dist_std.as_str());
        trees_ok = false;
    }
    if staged_ffi.len() != 0 && !swap_staged_dir(&staged_ffi, &dist_ffi, pid) {
        eprintln("update: cannot replace '{}'", dist_ffi.as_str());
        trees_ok = false;
    }
    if staged_prove.len() != 0 && !swap_staged_dir(&staged_prove, &dist_prove, pid) {
        eprintln("update: cannot replace '{}'", dist_prove.as_str());
        trees_ok = false;
    }
    if staged_prelude.len() != 0 && !swap_staged_dir(&staged_prelude, &dist_prelude, pid) {
        eprintln("update: cannot replace '{}'", dist_prelude.as_str());
        trees_ok = false;
    }
    let _ = fs::remove_all(&tmp_dir);
    if !trees_ok {
        return 1;
    }
    if staged_prove.len() != 0 && staged_prelude.len() != 0 {
        println("updated {} (+ std, ffi, prove, prelude)", exe);
    } else if staged_prove.len() != 0 {
        println("updated {} (+ std, ffi, prove)", exe);
    } else if staged_prelude.len() != 0 {
        println("updated {} (+ std, ffi, prelude)", exe);
    } else if staged_std.len() != 0 || staged_ffi.len() != 0 {
        println("updated {} (+ std, ffi)", exe);
    } else {
        println("updated {}", exe);
    }
    return 0;
}
