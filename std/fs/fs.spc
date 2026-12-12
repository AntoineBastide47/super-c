// Scoped filesystem capabilities (`DirCap`): every path operation is confined to an opened root
// directory via `openat` + `O_NOFOLLOW` on POSIX/WASI and symlink-free canonical prefix checks on Windows.
// Absolute paths, `..` traversal, NUL bytes, and symbolic links at any depth are rejected.

import std::platform::dircap as pdc;
import std::platform::fs as pfs;

/// An open file handle returned by `DirCap`.
pub type File = pfs::File;

/// A scoped directory capability: grants filesystem access strictly within its root directory tree.
/// Sub-capabilities created via `open_dir` attenuate authority to a subdirectory.
@no_const
pub struct DirCap {
    inner: pdc::RawDir,
}

extend DirCap {
    /// Open a root directory capability at `path`.
    pub fn open(path: str) Result<DirCap, IoError> {
        let d = switch pdc::RawDir::open_root(path) {
            Ok(r) => r,
            Err(e) => {
                return Err(e);
            },
        };
        return Ok(DirCap { inner: d });
    }

    /// Open a file relative to this directory for reading. Rejects symlinks, `..`, and absolute paths.
    pub fn open_read(self: &Self, rel: str) Result<File, IoError> {
        return self.inner.open_file(rel, false, false, false, false);
    }

    /// Open or create a file relative to this directory for writing (truncating existing contents).
    pub fn open_write(self: &Self, rel: str) Result<File, IoError> {
        return self.inner.open_file(rel, true, true, true, false);
    }

    /// Atomically create a new file relative to this directory (`O_CREAT | O_EXCL`); fails if it exists.
    pub fn create_new(self: &Self, rel: str) Result<File, IoError> {
        return self.inner.open_file(rel, true, true, false, true);
    }

    /// Attenuate this capability to a subdirectory `rel`.
    pub fn open_dir(self: &Self, rel: str) Result<DirCap, IoError> {
        let d = switch self.inner.open_dir(rel) {
            Ok(r) => r,
            Err(e) => {
                return Err(e);
            },
        };
        return Ok(DirCap { inner: d });
    }

    /// Create a subdirectory at `rel`.
    pub fn create_dir(self: &Self, rel: str) Result<Unit, IoError> {
        return self.inner.create_dir(rel);
    }

    /// Remove a regular file or symlink at `rel` without following symlinks.
    pub fn remove_file(self: &Self, rel: str) Result<Unit, IoError> {
        return self.inner.remove_file(rel);
    }

    /// Remove an empty subdirectory at `rel`.
    pub fn remove_dir(self: &Self, rel: str) Result<Unit, IoError> {
        return self.inner.remove_dir(rel);
    }

    /// Report whether an entry exists at `rel` (without following a trailing symlink).
    pub fn exists(self: &Self, rel: str) bool {
        return self.inner.exists(rel);
    }

    /// Read the entire contents of file `rel` into a byte vector.
    pub fn read_to_bytes(self: &Self, rel: str) Result<Vector<u8>, IoError> {
        let mut f = switch self.open_read(rel) {
            Ok(file) => file,
            Err(e) => {
                return Err(e);
            },
        };
        let mut out = Vector::<u8>::new();
        let mut buf: [u8; 4096] = [0; 4096];
        loop {
            let n = switch f.read(&mut buf[0..4096]) {
                Ok(k) => k,
                Err(e) => {
                    return Err(e);
                },
            };
            if n == 0 {
                break;
            }
            for i in 0..n {
                out.push(buf[i]);
            }
        }
        return Ok(out);
    }

    /// Read the entire contents of file `rel` as a `String`.
    pub fn read_to_string(self: &Self, rel: str) Result<String, IoError> {
        let bytes = switch self.read_to_bytes(rel) {
            Ok(b) => b,
            Err(e) => {
                return Err(e);
            },
        };
        let mut s = String::new();
        s.reserve(bytes.len());
        for i in 0..bytes.len() {
            s.push_byte(bytes[i]);
        }
        return Ok(s);
    }

    /// Write all bytes of `data` to file `rel`, creating or truncating it.
    pub fn write_all(self: &Self, rel: str, data: []u8) Result<Unit, IoError> {
        let mut f = switch self.open_write(rel) {
            Ok(file) => file,
            Err(e) => {
                return Err(e);
            },
        };
        return f.write_all(data);
    }
}
