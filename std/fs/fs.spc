// Scoped filesystem capabilities (`DirCap`) confining all path operations to an opened root.
// Enforces confinement via `openat` + `O_NOFOLLOW` on POSIX/WASI and symlink-free canonical
// prefix checks on Windows. Rejects absolute paths, `..` traversal, NUL bytes, and symlinks
// at every path component.
import std::platform::dircap as pdc;
import std::platform::fs as pfs;

/// Open file handle returned by [`DirCap`] operations.
pub type File = pfs::File;

/// Capability granting filesystem access confined strictly to its root directory tree.
///
/// Note: derive attenuated sub-capabilities with [`DirCap::open_dir`].
@no_const
pub struct DirCap {
    inner: pdc::RawDir,
}

extend DirCap {
    /// Open a root directory capability anchored at `path`.
    ///
    /// Errors: returns `IoError` if `path` cannot be opened as a directory.
    pub fn open(path: str) Result<DirCap, IoError> {
        let d = switch pdc::RawDir::open_root(path) {
            Ok(r) => r,
            Err(e) => {
                return Err(e);
            },
        };
        return Ok(DirCap { inner: d });
    }

    /// Open file `rel` relative to this capability for reading.
    ///
    /// Errors: rejects absolute paths, `..` segments, NUL bytes, symlinks, and OS open failures.
    pub fn open_read(self: &Self, rel: str) Result<File, IoError> {
        return self.inner.open_file(rel, false, false, false, false);
    }

    /// Open or create file `rel` for writing, truncating any existing contents.
    ///
    /// Errors: rejects confined-path violations, symlinks, and OS open failures.
    pub fn open_write(self: &Self, rel: str) Result<File, IoError> {
        return self.inner.open_file(rel, true, true, true, false);
    }

    /// Atomically create a new file at `rel` (`O_CREAT | O_EXCL`).
    ///
    /// Errors: fails if `rel` already exists, violates confinement, or fails at the OS layer.
    pub fn create_new(self: &Self, rel: str) Result<File, IoError> {
        return self.inner.open_file(rel, true, true, false, true);
    }

    /// Return a new [`DirCap`] attenuated to subdirectory `rel`.
    ///
    /// Errors: rejects confinement violations, symlinks, and missing or non-directory targets.
    pub fn open_dir(self: &Self, rel: str) Result<DirCap, IoError> {
        let d = switch self.inner.open_dir(rel) {
            Ok(r) => r,
            Err(e) => {
                return Err(e);
            },
        };
        return Ok(DirCap { inner: d });
    }

    /// Create subdirectory `rel` within this capability.
    ///
    /// Errors: fails on confinement violations, symlinks, or OS `mkdir` errors.
    pub fn create_dir(self: &Self, rel: str) Result<Unit, IoError> {
        return self.inner.create_dir(rel);
    }

    /// Remove the file or symlink at `rel` without following it.
    ///
    /// Errors: fails on confinement violations or OS unlink errors.
    pub fn remove_file(self: &Self, rel: str) Result<Unit, IoError> {
        return self.inner.remove_file(rel);
    }

    /// Remove the empty subdirectory at `rel`.
    ///
    /// Errors: fails if non-empty, violates confinement, or fails at the OS layer.
    pub fn remove_dir(self: &Self, rel: str) Result<Unit, IoError> {
        return self.inner.remove_dir(rel);
    }

    /// Return `true` if an entry exists at `rel` without following a trailing symlink.
    pub fn exists(self: &Self, rel: str) bool {
        return self.inner.exists(rel);
    }

    /// Read all bytes of file `rel` into a newly allocated vector.
    ///
    /// Errors: returns `IoError` on confinement violation, open failure, or read failure.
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

    /// Read all bytes of file `rel` into a `String`.
    ///
    /// Errors: returns `IoError` on confinement violation, open failure, or read failure.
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
    ///
    /// Errors: returns `IoError` on confinement violation, open failure, or write failure.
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
