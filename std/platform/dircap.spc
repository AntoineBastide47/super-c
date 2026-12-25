// OS-confined directory capability substrate backing `std::fs::DirCap`.
// POSIX keeps an open `O_DIRECTORY | O_CLOEXEC` descriptor and walks components with
// `openat(..., O_NOFOLLOW)`; Windows/WASI canonicalize the root and reject escaping paths or links.

import errno;
import fcntl;
import stdlib;
import string as cstring;
import unistd;
import std::platform::error as perror;
import std::platform::fs as pfs;

@platform(macos | ios | linux | android)
extern "C" "fcntl.h" {
    fn openat(dirfd: i32, path: *const char, flags: i32, ...) i32;
    fn unlinkat(dirfd: i32, path: *const char, flags: i32) i32;
}

@platform(macos | ios | linux | android)
extern "C" "sys/stat.h" {
    fn mkdirat(dirfd: i32, path: *const char, mode: stdlib::mode_t) i32;
    fn fstatat(dirfd: i32, path: *const char, buf: *mut void, flags: i32) i32;
}

@platform(macos | ios)
const O_NOFOLLOW: i32 = 0x00000100;
@platform(macos | ios)
const O_DIRECTORY: i32 = 0x00100000;
@platform(macos | ios)
const AT_SYMLINK_NOFOLLOW: i32 = 0x0020;
@platform(macos | ios)
const AT_REMOVEDIR: i32 = 0x0080;

@platform(linux | android)
@arch(x86_64)
const O_DIRECTORY: i32 = 0x10000;
@platform(linux | android)
@arch(x86_64)
const O_NOFOLLOW: i32 = 0x20000;
@platform(linux | android)
@arch(aarch64)
const O_DIRECTORY: i32 = 0x04000;
@platform(linux | android)
@arch(aarch64)
const O_NOFOLLOW: i32 = 0x08000;
@platform(linux | android)
const AT_SYMLINK_NOFOLLOW: i32 = 0x0100;
@platform(linux | android)
const AT_REMOVEDIR: i32 = 0x0200;

fn parse_rel_components(rel: str, op: IoOp) Result<Vector<String>, IoError> {
    if rel.len() == 0 {
        return Err(IoError::new(IoErrorKind::InvalidInput, op));
    }
    let first = rel.byte_at(0);
    if first == '/' as u8 || first == '\\' as u8 {
        return Err(IoError::new(IoErrorKind::InvalidInput, op));
    }
    if rel.len() >= 2 && rel.byte_at(1) == ':' as u8 {
        return Err(IoError::new(IoErrorKind::InvalidInput, op));
    }
    for i in 0..rel.len() {
        if rel.byte_at(i) == 0 {
            return Err(IoError::new(IoErrorKind::InvalidInput, op));
        }
    }
    let mut parts = Vector::<String>::new();
    let mut start: usize = 0;
    let n = rel.len();
    for i in 0..n + 1 {
        let is_sep = i == n || rel.byte_at(i) == '/' as u8 || rel.byte_at(i) == '\\' as u8;
        if is_sep {
            if i == start {
                return Err(IoError::new(IoErrorKind::InvalidInput, op));
            }
            let seg = rel.slice(start, i);
            if seg == ".." {
                return Err(IoError::new(IoErrorKind::InvalidInput, op));
            }
            if seg != "." {
                parts.push(String::from_str(seg));
            }
            start = i + 1;
        }
    }
    if parts.len() == 0 {
        return Err(IoError::new(IoErrorKind::InvalidInput, op));
    }
    return Ok(parts);
}

@platform(macos | ios | linux | android)
fn to_cstr(s: str) Vector<u8> {
    let mut buf = Vector::<u8>::new();
    buf.reserve(s.len() + 1);
    for i in 0..s.len() {
        buf.push(s.byte_at(i));
    }
    buf.push(0);
    return buf;
}

@platform(macos | ios | linux | android)
fn open_dir_step(parent_fd: i32, comp: str, op: IoOp) Result<i32, IoError> {
    let c = to_cstr(comp);
    let flags = fcntl::O_RDONLY | O_DIRECTORY | O_NOFOLLOW | fcntl::O_CLOEXEC;
    loop {
        let fd = unsafe openat(parent_fd, c.as_ptr() as *const char, flags);
        if fd >= 0 {
            return Ok(fd);
        }
        if !perror::interrupted() {
            return Err(perror::last_error(op));
        }
    }
}

@platform(macos | ios | linux | android)
fn walk_dirs(root_fd: i32, comps: &Vector<String>, count: usize, op: IoOp) Result<(i32, bool), IoError> {
    let mut cur = root_fd;
    let mut owned = false;
    for i in 0..count {
        let next = switch open_dir_step(cur, &comps[i], op) {
            Ok(fd) => fd,
            Err(e) => {
                if owned {
                    unsafe {
                        let _ = unistd::close(cur);
                    }
                }
                return Err(e);
            },
        };
        if owned {
            unsafe {
                let _ = unistd::close(cur);
            }
        }
        cur = next;
        owned = true;
    }
    return Ok((cur, owned));
}

/// Directory capability handle backed by an open POSIX directory descriptor.
///
/// Ownership: Closes the directory descriptor on drop.
@platform(macos | ios | linux | android)
@no_const
pub struct RawDir {
    fd: i32,
}

@platform(macos | ios | linux | android)
extend RawDir as Free {
    pub fn free(self: &mut RawDir) {
        if self.fd >= 0 {
            unsafe {
                let _ = unistd::close(self.fd);
            }
            self.fd = -1;
        }
    }
}

@platform(macos | ios | linux | android)
extend RawDir {
    /// Opens `path` as a confined directory capability root.
    ///
    /// Errors: Returns [`IoError`] if `path` does not exist, is not a directory, or cannot be opened.
    pub fn open_root(path: str) Result<RawDir, IoError> {
        if path.len() == 0 {
            return Err(IoError::new(IoErrorKind::InvalidInput, IoOp::Open));
        }
        for i in 0..path.len() {
            if path.byte_at(i) == 0 {
                return Err(IoError::new(IoErrorKind::InvalidInput, IoOp::Open));
            }
        }
        let c = to_cstr(path);
        let flags = fcntl::O_RDONLY | O_DIRECTORY | fcntl::O_CLOEXEC;
        loop {
            let fd = unsafe fcntl::open(c.as_ptr() as *const char, flags);
            if fd >= 0 {
                return Ok(RawDir { fd: fd });
            }
            if !perror::interrupted() {
                return Err(perror::last_error(IoOp::Open));
            }
        }
    }

    /// Opens a file at relative path `rel` strictly inside this directory root.
    ///
    /// Errors: Returns [`IoError`] if `rel` attempts to escape the root, crosses a symlink, or fails to open.
    pub fn open_file(self: &Self, rel: str, write: bool, create: bool, trunc: bool, excl: bool) Result<
        pfs::File,
        IoError
    > {
        let comps = switch parse_rel_components(rel, IoOp::Open) {
            Ok(v) => v,
            Err(e) => {
                return Err(e);
            },
        };
        let n = comps.len();
        let (dir_fd, dir_owned) = switch walk_dirs(self.fd, &comps, n - 1, IoOp::Open) {
            Ok(p) => p,
            Err(e) => {
                return Err(e);
            },
        };
        let leaf = to_cstr(&comps[n - 1]);
        let mut flags = if write {
            fcntl::O_RDWR
        } else {
            fcntl::O_RDONLY
        };
        if create {
            flags |= fcntl::O_CREAT;
        }
        if trunc {
            flags |= fcntl::O_TRUNC;
        }
        if excl {
            flags |= fcntl::O_EXCL;
        }
        flags |= O_NOFOLLOW | fcntl::O_CLOEXEC;
        let mut out_fd: i32 = -1;
        let mut err = IoError::new(IoErrorKind::Other, IoOp::Open);
        loop {
            let fd = unsafe openat(dir_fd, leaf.as_ptr() as *const char, flags, 0o666i32);
            if fd >= 0 {
                out_fd = fd;
                break;
            }
            if !perror::interrupted() {
                err = perror::last_error(IoOp::Open);
                break;
            }
        }
        if dir_owned {
            unsafe {
                let _ = unistd::close(dir_fd);
            }
        }
        if out_fd < 0 {
            return Err(err);
        }
        return Ok(unsafe pfs::File::from_raw(out_fd));
    }

    /// Opens a subdirectory at relative path `rel` as a nested [`RawDir`] capability.
    ///
    /// Errors: Returns [`IoError`] if `rel` escapes the root, crosses a symlink, or is not a directory.
    pub fn open_dir(self: &Self, rel: str) Result<RawDir, IoError> {
        let comps = switch parse_rel_components(rel, IoOp::Open) {
            Ok(v) => v,
            Err(e) => {
                return Err(e);
            },
        };
        let (dir_fd, _owned) = switch walk_dirs(self.fd, &comps, comps.len(), IoOp::Open) {
            Ok(p) => p,
            Err(e) => {
                return Err(e);
            },
        };
        return Ok(RawDir { fd: dir_fd });
    }

    /// Creates a subdirectory at relative path `rel` inside this directory root.
    ///
    /// Errors: Returns [`IoError`] if `rel` escapes the root, crosses a symlink, or creation fails.
    pub fn create_dir(self: &Self, rel: str) Result<Unit, IoError> {
        let comps = switch parse_rel_components(rel, IoOp::CreateDir) {
            Ok(v) => v,
            Err(e) => {
                return Err(e);
            },
        };
        let n = comps.len();
        let (dir_fd, dir_owned) = switch walk_dirs(self.fd, &comps, n - 1, IoOp::CreateDir) {
            Ok(p) => p,
            Err(e) => {
                return Err(e);
            },
        };
        let leaf = to_cstr(&comps[n - 1]);
        let rc = unsafe mkdirat(dir_fd, leaf.as_ptr() as *const char, 0o777);
        let err = if rc != 0 {
            perror::last_error(IoOp::CreateDir)
        } else {
            IoError::new(IoErrorKind::Other, IoOp::CreateDir)
        };
        if dir_owned {
            unsafe {
                let _ = unistd::close(dir_fd);
            }
        }
        if rc != 0 {
            return Err(err);
        }
        return Ok(Unit {});
    }

    /// Removes the file at relative path `rel` inside this directory root without following symlinks.
    ///
    /// Errors: Returns [`IoError`] if `rel` escapes the root or unlinking fails.
    pub fn remove_file(self: &Self, rel: str) Result<Unit, IoError> {
        let comps = switch parse_rel_components(rel, IoOp::Unlink) {
            Ok(v) => v,
            Err(e) => {
                return Err(e);
            },
        };
        let n = comps.len();
        let (dir_fd, dir_owned) = switch walk_dirs(self.fd, &comps, n - 1, IoOp::Unlink) {
            Ok(p) => p,
            Err(e) => {
                return Err(e);
            },
        };
        let leaf = to_cstr(&comps[n - 1]);
        let rc = unsafe unlinkat(dir_fd, leaf.as_ptr() as *const char, 0);
        let err = if rc != 0 {
            perror::last_error(IoOp::Unlink)
        } else {
            IoError::new(IoErrorKind::Other, IoOp::Unlink)
        };
        if dir_owned {
            unsafe {
                let _ = unistd::close(dir_fd);
            }
        }
        if rc != 0 {
            return Err(err);
        }
        return Ok(Unit {});
    }

    /// Removes the empty subdirectory at relative path `rel` inside this directory root.
    ///
    /// Errors: Returns [`IoError`] if `rel` escapes the root or removal fails.
    pub fn remove_dir(self: &Self, rel: str) Result<Unit, IoError> {
        let comps = switch parse_rel_components(rel, IoOp::RemoveDir) {
            Ok(v) => v,
            Err(e) => {
                return Err(e);
            },
        };
        let n = comps.len();
        let (dir_fd, dir_owned) = switch walk_dirs(self.fd, &comps, n - 1, IoOp::RemoveDir) {
            Ok(p) => p,
            Err(e) => {
                return Err(e);
            },
        };
        let leaf = to_cstr(&comps[n - 1]);
        let rc = unsafe unlinkat(dir_fd, leaf.as_ptr() as *const char, AT_REMOVEDIR);
        let err = if rc != 0 {
            perror::last_error(IoOp::RemoveDir)
        } else {
            IoError::new(IoErrorKind::Other, IoOp::RemoveDir)
        };
        if dir_owned {
            unsafe {
                let _ = unistd::close(dir_fd);
            }
        }
        if rc != 0 {
            return Err(err);
        }
        return Ok(Unit {});
    }

    /// Returns whether `rel` exists inside this directory root without following escaping symlinks.
    pub fn exists(self: &Self, rel: str) bool {
        let comps = switch parse_rel_components(rel, IoOp::Stat) {
            Ok(v) => v,
            Err(_) => {
                return false;
            },
        };
        let n = comps.len();
        let (dir_fd, dir_owned) = switch walk_dirs(self.fd, &comps, n - 1, IoOp::Stat) {
            Ok(p) => p,
            Err(_) => {
                return false;
            },
        };
        let leaf = to_cstr(&comps[n - 1]);
        let mut st_buf: [u64; 32] = [0; 32];
        let rc = unsafe fstatat(dir_fd, leaf.as_ptr() as *const char, &mut st_buf[0], AT_SYMLINK_NOFOLLOW);
        if dir_owned {
            unsafe {
                let _ = unistd::close(dir_fd);
            }
        }
        return rc == 0;
    }
}

/// Directory capability handle backed by a canonicalized root path prefix.
@platform(windows | wasm)
@no_const
pub struct RawDir {
    root_canon: String,
}

@platform(windows)
const PATH_SEP: u8 = b'\\';
@platform(wasm)
const PATH_SEP: u8 = b'/';

@platform(windows | wasm)
fn win_confined_path(root_canon: str, rel: str, op: IoOp, check_leaf_symlink: bool) Result<String, IoError> {
    let comps = switch parse_rel_components(rel, op) {
        Ok(v) => v,
        Err(e) => {
            return Err(e);
        },
    };
    let mut cur = String::from_str(root_canon);
    for i in 0..comps.len() {
        cur.push_byte(PATH_SEP);
        cur.push_str(&comps[i]);
        let is_last = i + 1 == comps.len();
        if !is_last || check_leaf_symlink {
            switch pfs::lstat(&cur) {
                Ok(md) => {
                    if md.kind == pfs::FileKind::Symlink || md.kind == pfs::FileKind::DirSymlink {
                        return Err(IoError::new(IoErrorKind::InvalidInput, op));
                    }
                    if !is_last && md.kind != pfs::FileKind::Dir {
                        return Err(IoError::new(IoErrorKind::NotFound, op));
                    }
                },
                Err(e) => {
                    if !is_last {
                        return Err(e);
                    }
                },
            }
        }
    }
    return Ok(cur);
}

@platform(windows | wasm)
extend RawDir {
    /// Opens `path` as a confined directory capability root.
    ///
    /// Errors: Returns [`IoError`] if `path` does not exist, is not a directory, or cannot be opened.
    pub fn open_root(path: str) Result<RawDir, IoError> {
        let canon = switch pfs::realpath(path) {
            Ok(s) => s,
            Err(e) => {
                return Err(e);
            },
        };
        let md = switch pfs::stat(&canon) {
            Ok(m) => m,
            Err(e) => {
                return Err(e);
            },
        };
        if md.kind != pfs::FileKind::Dir {
            return Err(IoError::new(IoErrorKind::InvalidInput, IoOp::Open));
        }
        return Ok(RawDir { root_canon: canon });
    }

    /// Opens a file at relative path `rel` strictly inside this directory root.
    ///
    /// Errors: Returns [`IoError`] if `rel` attempts to escape the root, crosses a symlink, or fails to open.
    pub fn open_file(self: &Self, rel: str, write: bool, create: bool, trunc: bool, excl: bool) Result<
        pfs::File,
        IoError
    > {
        let full = switch win_confined_path(&self.root_canon, rel, IoOp::Open, true) {
            Ok(p) => p,
            Err(e) => {
                return Err(e);
            },
        };
        let opts = pfs::OpenOptions {
            read: true,
            write: write,
            append: false,
            create: create,
            create_new: excl,
            truncate: trunc,
            mode: 0o666,
        };
        return pfs::open(&full, opts);
    }

    /// Opens a subdirectory at relative path `rel` as a nested [`RawDir`] capability.
    ///
    /// Errors: Returns [`IoError`] if `rel` escapes the root, crosses a symlink, or is not a directory.
    pub fn open_dir(self: &Self, rel: str) Result<RawDir, IoError> {
        let full = switch win_confined_path(&self.root_canon, rel, IoOp::Open, true) {
            Ok(p) => p,
            Err(e) => {
                return Err(e);
            },
        };
        return RawDir::open_root(&full);
    }

    /// Creates a subdirectory at relative path `rel` inside this directory root.
    ///
    /// Errors: Returns [`IoError`] if `rel` escapes the root, crosses a symlink, or creation fails.
    pub fn create_dir(self: &Self, rel: str) Result<Unit, IoError> {
        let full = switch win_confined_path(&self.root_canon, rel, IoOp::CreateDir, true) {
            Ok(p) => p,
            Err(e) => {
                return Err(e);
            },
        };
        return pfs::mkdir(&full);
    }

    /// Removes the file at relative path `rel` inside this directory root without following symlinks.
    ///
    /// Errors: Returns [`IoError`] if `rel` escapes the root or unlinking fails.
    pub fn remove_file(self: &Self, rel: str) Result<Unit, IoError> {
        let full = switch win_confined_path(&self.root_canon, rel, IoOp::Unlink, false) {
            Ok(p) => p,
            Err(e) => {
                return Err(e);
            },
        };
        return pfs::unlink(&full);
    }

    /// Removes the empty subdirectory at relative path `rel` inside this directory root.
    ///
    /// Errors: Returns [`IoError`] if `rel` escapes the root or removal fails.
    pub fn remove_dir(self: &Self, rel: str) Result<Unit, IoError> {
        let full = switch win_confined_path(&self.root_canon, rel, IoOp::RemoveDir, false) {
            Ok(p) => p,
            Err(e) => {
                return Err(e);
            },
        };
        return pfs::rmdir(&full);
    }

    /// Returns whether `rel` exists inside this directory root without following escaping symlinks.
    pub fn exists(self: &Self, rel: str) bool {
        let full = switch win_confined_path(&self.root_canon, rel, IoOp::Stat, true) {
            Ok(p) => p,
            Err(_) => {
                return false;
            },
        };
        return pfs::lstat(&full).is_ok();
    }
}
