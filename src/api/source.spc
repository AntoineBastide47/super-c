// Virtual filesystem providers (`FileProvider`, `DiskFiles`, `MemoryFiles`) and validated byte-range
// text edits (`Edit`, `apply_edits`) for Compiler API sessions.
// `apply_edits` validates UTF-8 boundaries and non-overlap before producing edited text.
import std::platform::fs;
import api::errors as *;

/// Abstract read-only source file and directory provider for compiler sessions.
/// Implementations return `Ok(false)` when a path does not exist and `Err(IoError)` on I/O failures.
pub interface FileProvider {
    fn read(self: &mut Self, path: str, out: &mut String) Result<bool, IoError>;
    fn list(self: &mut Self, dir: str, out: &mut Vector<String>) Result<bool, IoError>;
}

/// `FileProvider` reading files and directories directly from the host filesystem.
pub struct DiskFiles {}

extend DiskFiles as FileProvider {
    /// Read regular file `path` into `out`; returns `Ok(false)` if missing or not a regular file.
    pub fn read(self: &mut Self, path: str, out: &mut String) Result<bool, IoError> {
        let mut f = switch fs::open(path, fs::OpenOptions { read: true }) {
            Ok(f) => f,
            Err(e) => {
                return if e.kind == IoErrorKind::NotFound {
                    Ok(false)
                } else {
                    Err(e)
                };
            },
        };
        let m = f.metadata()?;
        if m.kind != fs::FileKind::File {
            return Ok(false);
        }
        let sz = m.size as usize;
        out.clear();
        out.reserve(sz);
        let n = f.read_full(unsafe SliceMut::<u8> { ptr: out.spare_mut(sz), len: sz })?;
        out.advance_len(n);
        f.close()?;
        return Ok(true);
    }

    /// Append entry names of directory `dir` to `out`; returns `Ok(false)` if `dir` does not exist.
    pub fn list(self: &mut Self, dir: str, out: &mut Vector<String>) Result<bool, IoError> {
        let mut d = switch fs::read_dir(dir) {
            Ok(d) => d,
            Err(e) => {
                return if e.kind == IoErrorKind::NotFound {
                    Ok(false)
                } else {
                    Err(e)
                };
            },
        };
        while let Some(r) = d.next() {
            out.push(String::from_str(r?.name));
        }
        return Ok(true);
    }
}

/// In-memory file overlay table, optionally backed by `DiskFiles` and confined to canonical roots.
pub struct MemoryFiles {
    names: Vector<String>,
    texts: Vector<String>,
    disk: bool,
    roots: Vector<String>,
}

extend MemoryFiles {
    /// Create an empty memory-only provider that never falls back to disk.
    pub fn new() MemoryFiles {
        return MemoryFiles { names: Vector::<String>::new(), texts: Vector::<String>::new(), disk: false };
    }

    /// Create an overlay provider that falls back to `DiskFiles` for paths not stored in memory.
    pub fn over_disk() MemoryFiles {
        return MemoryFiles { names: Vector::<String>::new(), texts: Vector::<String>::new(), disk: true };
    }

    /// Create an overlay provider backed by disk only within the canonicalized `roots` directories.
    /// Errors: returns `IoError` if any root cannot be canonicalized.
    pub fn over_disk_within(roots: Slice<String>) Result<MemoryFiles, IoError> {
        let mut m = MemoryFiles::over_disk();
        for i in 0..roots.len() {
            m.roots.push(fs::realpath(&roots[i])?);
        }
        return Ok(m);
    }

    fn reachable(self: &Self, path: str) bool {
        if self.roots.len() == 0 {
            return true;
        }
        let real = switch fs::realpath(path) {
            Ok(r) => r,
            Err(_) => {
                return false;
            },
        };
        let rp = real.as_str();
        for i in 0..self.roots.len() {
            let r = self.roots[i].as_str();
            if rp.starts_with(r) && (rp.len() == r.len() || rp.byte_at(r.len()) == b'/' || rp.byte_at(r.len()) == b'\\') {
                return true;
            }
        }
        return false;
    }

    /// Insert or replace the in-memory contents of `name` with `text`.
    pub fn set(self: &mut Self, name: str, text: str) {
        for i in 0..self.names.len() {
            if self.names[i].as_str() == name {
                self.texts[i] = String::from_str(text);
                return;
            }
        }
        self.names.push(String::from_str(name));
        self.texts.push(String::from_str(text));
    }

    /// Remove `name` from the in-memory overlay; returns true if an entry existed.
    pub const fn remove(self: &mut Self, name: str) bool {
        for i in 0..self.names.len() {
            if self.names[i].as_str() == name {
                let _ = self.names.swap_remove(i);
                let _ = self.texts.swap_remove(i);
                return true;
            }
        }
        return false;
    }
}

extend MemoryFiles as FileProvider {
    /// Read `path` from the overlay, or from disk when disk fallback is enabled and permitted.
    pub fn read(self: &mut Self, path: str, out: &mut String) Result<bool, IoError> {
        for i in 0..self.names.len() {
            if self.names[i].as_str() == path {
                out.clear();
                out.push_str(&self.texts[i]);
                return Ok(true);
            }
        }
        if self.disk && self.reachable(path) {
            let mut d = DiskFiles {};
            return d.read(path, out);
        }
        return Ok(false);
    }

    /// List deduplicated child entries of `dir` across in-memory overlays and permitted disk fallback.
    pub fn list(self: &mut Self, dir: str, out: &mut Vector<String>) Result<bool, IoError> {
        let base = out.len();
        let mut found = false;
        for i in 0..self.names.len() {
            let n = self.names[i].as_str();
            if n.len() <= dir.len() + 1 || !n.starts_with(dir) || n.byte_at(dir.len()) != b'/' {
                continue;
            }
            found = true;
            let rest = n.slice(dir.len() + 1, n.len());
            let cut = rest.find("/");
            let entry = if cut < 0 {
                rest
            } else {
                rest.slice(0, cut as usize)
            };
            let mut seen = false;
            for k in base..out.len() {
                if out[k].as_str() == entry {
                    seen = true;
                }
            }
            if !seen {
                out.push(String::from_str(entry));
            }
        }
        if self.disk && self.reachable(dir) {
            let mut host = Vector::<String>::new();
            let mut d = DiskFiles {};
            if d.list(dir, &mut host)? {
                found = true;
                let mine = out.len();
                for k in 0..host.len() {
                    let mut seen = false;
                    for j in base..mine {
                        if out[j].as_str() == host[k].as_str() {
                            seen = true;
                        }
                    }
                    if !seen {
                        out.push(replace(host.index_mut(k), String::new()));
                    }
                }
            }
        }
        return Ok(found);
    }
}

/// Replacement of UTF-8 byte range `[start, end)` with `text`.
pub struct Edit {
    /// Inclusive UTF-8 byte offset of the replaced range start; must lie on a codepoint boundary.
    pub start: u32,
    /// Exclusive UTF-8 byte offset of the replaced range end; must satisfy `start <= end <= text.len()`.
    pub end: u32,
    /// Replacement UTF-8 text inserted in place of `[start, end)` (empty for pure deletions).
    pub text: String,
}

/// Apply non-overlapping UTF-8-aligned `edits` to `text` and store the result in `out`.
/// Errors: `InvalidArgument` if any range is out of bounds, splits a UTF-8 codepoint, or overlaps.
pub fn apply_edits(text: str, edits: Slice<Edit>, out: &mut String) Result<Unit, ApiError> {
    let mut order = Vector::<u32>::with_capacity(edits.len());
    for i in 0..edits.len() {
        let e = &edits[i];
        if e.start > e.end || e.end as usize > text.len() || !boundary(text, e.start) || !boundary(text, e.end) {
            return Err(ApiError::new(Code::InvalidArgument, "an edit range is outside the text or splits a character"));
        }
        order.push(i as u32);
    }
    order.sort_stable_by_key(|i: &u32| edits[(*i) as usize].start as u64 << 32 | edits[(*i) as usize].end as u64);
    for k in 1..order.len() {
        if edits[order[k] as usize].start < edits[order[k - 1] as usize].end {
            return Err(ApiError::new(Code::InvalidArgument, "two edits overlap"));
        }
    }
    let mut r = String::with_capacity(text.len());
    let mut at: usize = 0;
    for k in 0..order.len() {
        let e = &edits[order[k] as usize];
        r.push_str(text.slice(at, e.start as usize));
        r.push_str(&e.text);
        at = e.end as usize;
    }
    r.push_str(text.slice(at, text.len()));
    *out = r;
    return Ok(Unit {});
}

const fn boundary(text: str, at: u32) bool {
    return at as usize == text.len() || (text.byte_at(at as usize) & 0xC0) != 0x80;
}
