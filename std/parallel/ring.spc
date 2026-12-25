// Completion-based I/O primitives: asynchronous files (`AsyncFile`), pipelined multi-operation
// batches (`IoBatch`), and dedicated rings (`IoRing`) with fixed buffers, fixed files, provided
// buffer rings (`BufRing`/`RecvBuf`), and multishot accept/recv. Falls back transparently when
// `io_uring` is unavailable.

import std::parallel::io as io;
import std::parallel::proactor as proactor;
import std::parallel::runtime as runtime;
import std::parallel::blocking as blocking;
import std::platform::error as perror;
import std::mem::ptr;

@platform(!windows)
import errno;
@platform(!windows)
import fcntl;
@platform(!windows)
import unistd;

@platform(linux)
import sc_uring;

@platform(windows)
import sc_iocp;

@platform(!windows)
extern "C" "unistd.h" {
    fn pread(fd: i32, buf: *mut void, count: usize, offset: i64) isize;
    fn pwrite(fd: i32, buf: *const void, count: usize, offset: i64) isize;
    fn lseek(fd: i32, offset: i64, whence: i32) i64;
}

@platform(linux | android)
extern "C" "unistd.h" {
    fn fdatasync(fd: i32) i32;
}

@platform(linux)
extern "C" "sys/socket.h" {
    @import("setsockopt")
    fn io_setsockopt(fd: i32, level: i32, name: i32, val: *const void, len: u32) i32;
}

@platform(!windows)
const SEEK_END: i32 = 2;

/// Asynchronous file handle backed by `io_uring` on Linux or blocking-pool fallbacks elsewhere.
///
/// Ownership: Closes the underlying descriptor when dropped.
@platform(!windows)
@no_const
pub struct AsyncFile {
    /// Underlying POSIX file descriptor (`-1` after close).
    pub fd: i32,
    pos: u64,
}

/// Asynchronous file handle backed by IOCP overlapped handles on Windows.
///
/// Ownership: Closes the underlying Win32 handle when dropped.
@platform(windows)
@no_const
pub struct AsyncFile {
    /// Underlying Win32 overlapped `HANDLE` (`null` after close).
    pub handle: *mut void,
    pos: u64,
}

unsafe extend AsyncFile as Send {}

@platform(!windows)
fn posix_open_flags(read: bool, write: bool, create: bool, truncate: bool) i32 {
    let mut f: i32 = if read && write {
        fcntl::O_RDWR
    } else if write {
        fcntl::O_WRONLY
    } else {
        fcntl::O_RDONLY
    };
    if create {
        f = f | fcntl::O_CREAT;
    }
    if truncate {
        f = f | fcntl::O_TRUNC;
    }
    f = f | fcntl::O_CLOEXEC;
    return f;
}

@platform(!windows)
fn posix_open_fallback(cpath: &mut String, flags: i32) Result<AsyncFile, IoError> {
    if runtime::current() != null {
        let paddr = cpath.cstr() as usize;
        let fd = blocking::call(
            fn() i32 {
                let r = unsafe fcntl::open(ptr::from_addr_mut::<char>(paddr), flags, 0o666i32);
                if r < 0 {
                    return -errno::errno();
                }
                return r;
            },
        );
        if fd < 0 {
            return Err(perror::code_error(-fd, IoOp::Open));
        }
        return Ok(AsyncFile { fd: fd, pos: 0 });
    }
    let fd = unsafe fcntl::open(cpath.cstr(), flags, 0o666i32);
    if fd < 0 {
        return Err(perror::last_error(IoOp::Open));
    }
    return Ok(AsyncFile { fd: fd, pos: 0 });
}

@platform(linux)
fn async_open_impl(path: str, read: bool, write: bool, create: bool, truncate: bool) Result<AsyncFile, IoError> {
    let mut cpath = String::from_str(path);
    let flags = posix_open_flags(read, write, create, truncate);
    if runtime::current() != null && proactor::uring_active() {
        let fd = unsafe proactor::uring_openat(cpath.cstr(), flags as u32, 0o666u32);
        if fd < 0 {
            return Err(perror::last_error(IoOp::Open));
        }
        return Ok(AsyncFile { fd: fd, pos: 0 });
    }
    return posix_open_fallback(&mut cpath, flags);
}

@platform(macos | ios | android | wasm)
fn async_open_impl(path: str, read: bool, write: bool, create: bool, truncate: bool) Result<AsyncFile, IoError> {
    let mut cpath = String::from_str(path);
    let flags = posix_open_flags(read, write, create, truncate);
    return posix_open_fallback(&mut cpath, flags);
}

@platform(windows)
fn async_open_impl(path: str, read: bool, write: bool, create: bool, truncate: bool) Result<AsyncFile, IoError> {
    let h = unsafe proactor::iocp_file_open(path, read, write, create, truncate);
    if h == sc_iocp::invalid_handle() {
        return Err(perror::last_error(IoOp::Open));
    }
    return Ok(AsyncFile { handle: h, pos: 0 });
}

extend AsyncFile {
    /// Opens an existing file at `path` for asynchronous reading.
    ///
    /// Errors: Returns [`IoError`] if the path cannot be opened.
    pub fn open_read(path: str) Result<AsyncFile, IoError> {
        return async_open_impl(path, true, false, false, false);
    }

    /// Creates or truncates a file at `path` for asynchronous writing.
    ///
    /// Errors: Returns [`IoError`] if the file cannot be created or truncated.
    pub fn create(path: str) Result<AsyncFile, IoError> {
        return async_open_impl(path, true, true, true, true);
    }

    /// Opens or creates a file at `path` for asynchronous read/write without truncating.
    ///
    /// Errors: Returns [`IoError`] if the file cannot be opened or created.
    pub fn open_rw(path: str) Result<AsyncFile, IoError> {
        return async_open_impl(path, true, true, true, false);
    }

    /// Returns the underlying POSIX file descriptor, or `-1` after close.
    @platform(!windows)
    pub fn raw_fd(self: &AsyncFile) i32 {
        return self.fd;
    }

    /// Returns `-1` on Windows (use `self.handle` for the native handle).
    @platform(windows)
    pub fn raw_fd(self: &AsyncFile) i32 {
        return -1;
    }

    /// Reads bytes starting at `offset` into `buf` without modifying the sequential cursor.
    ///
    /// Errors: Returns [`IoError`] on OS or cancellation failure.
    @platform(linux)
    pub fn read_at(self: &AsyncFile, offset: u64, buf: []mut u8) Result<usize, IoError> {
        if self.fd < 0 {
            return Err(IoError::new(IoErrorKind::InvalidInput, IoOp::Read));
        }
        if buf.len() == 0 {
            return Ok(0);
        }
        if runtime::current() != null && proactor::uring_active() {
            let n = unsafe proactor::uring_read(self.fd, buf.ptr, buf.len(), offset as i64, 0);
            if n < 0 {
                return Err(perror::last_error(IoOp::Read));
            }
            return Ok(n as usize);
        }
        return self.read_at_posix(offset, buf);
    }

    @platform(!windows)
    fn read_at_posix(self: &AsyncFile, offset: u64, buf: []mut u8) Result<usize, IoError> {
        if runtime::current() != null {
            let fd = self.fd;
            let addr = buf.ptr as usize;
            let len = buf.len();
            let off = offset as i64;
            let n = blocking::call(
                fn() isize {
                    let r = unsafe pread(fd, ptr::from_addr_mut::<void>(addr), len, off);
                    if r < 0 {
                        return -(errno::errno() as isize);
                    }
                    return r;
                },
            );
            if n < 0 {
                return Err(perror::code_error((-n) as i32, IoOp::Read));
            }
            return Ok(n as usize);
        }
        let n = unsafe pread(self.fd, buf.ptr, buf.len(), offset as i64);
        if n < 0 {
            return Err(perror::last_error(IoOp::Read));
        }
        return Ok(n as usize);
    }

    /// Reads bytes starting at `offset` into `buf` without modifying the sequential cursor.
    ///
    /// Errors: Returns [`IoError`] on OS failure.
    @platform(macos | ios | android | wasm)
    pub fn read_at(self: &AsyncFile, offset: u64, buf: []mut u8) Result<usize, IoError> {
        if self.fd < 0 {
            return Err(IoError::new(IoErrorKind::InvalidInput, IoOp::Read));
        }
        if buf.len() == 0 {
            return Ok(0);
        }
        return self.read_at_posix(offset, buf);
    }

    /// Reads bytes starting at `offset` into `buf` without modifying the sequential cursor.
    ///
    /// Errors: Returns [`IoError`] on OS or IOCP failure.
    @platform(windows)
    pub fn read_at(self: &AsyncFile, offset: u64, buf: []mut u8) Result<usize, IoError> {
        if self.handle == null || self.handle == sc_iocp::invalid_handle() {
            return Err(IoError::new(IoErrorKind::InvalidInput, IoOp::Read));
        }
        if buf.len() == 0 {
            return Ok(0);
        }
        if runtime::current() != null {
            let n = unsafe proactor::iocp_file_read_at(self.handle, offset, buf.ptr, buf.len(), 0);
            if n < 0 {
                return Err(perror::code_error((-n) as i32, IoOp::Read));
            }
            return Ok(n as usize);
        }
        let len32 = if buf.len() > 0x7FFFFFFFusize {
            0x7FFFFFFFu32
        } else {
            buf.len() as u32
        };
        let got = unsafe sc_iocp::sc_iocp_read_file_sync(self.handle, buf.ptr, len32, offset);
        if got < 0 {
            return Err(perror::code_error((-got) as i32, IoOp::Read));
        }
        return Ok(got as usize);
    }

    /// Writes bytes from `buf` starting at `offset` without modifying the sequential cursor.
    ///
    /// Errors: Returns [`IoError`] on OS or cancellation failure.
    @platform(linux)
    pub fn write_at(self: &AsyncFile, offset: u64, buf: []u8) Result<usize, IoError> {
        if self.fd < 0 {
            return Err(IoError::new(IoErrorKind::InvalidInput, IoOp::Write));
        }
        if buf.len() == 0 {
            return Ok(0);
        }
        if runtime::current() != null && proactor::uring_active() {
            let n = unsafe proactor::uring_write(self.fd, buf.ptr, buf.len(), offset as i64, 0);
            if n < 0 {
                return Err(perror::last_error(IoOp::Write));
            }
            return Ok(n as usize);
        }
        return self.write_at_posix(offset, buf);
    }

    @platform(!windows)
    fn write_at_posix(self: &AsyncFile, offset: u64, buf: []u8) Result<usize, IoError> {
        if runtime::current() != null {
            let fd = self.fd;
            let addr = buf.ptr as usize;
            let len = buf.len();
            let off = offset as i64;
            let n = blocking::call(
                fn() isize {
                    let r = unsafe pwrite(fd, ptr::from_addr_mut::<void>(addr), len, off);
                    if r < 0 {
                        return -(errno::errno() as isize);
                    }
                    return r;
                },
            );
            if n < 0 {
                return Err(perror::code_error((-n) as i32, IoOp::Write));
            }
            return Ok(n as usize);
        }
        let n = unsafe pwrite(self.fd, buf.ptr, buf.len(), offset as i64);
        if n < 0 {
            return Err(perror::last_error(IoOp::Write));
        }
        return Ok(n as usize);
    }

    /// Writes bytes from `buf` starting at `offset` without modifying the sequential cursor.
    ///
    /// Errors: Returns [`IoError`] on OS failure.
    @platform(macos | ios | android | wasm)
    pub fn write_at(self: &AsyncFile, offset: u64, buf: []u8) Result<usize, IoError> {
        if self.fd < 0 {
            return Err(IoError::new(IoErrorKind::InvalidInput, IoOp::Write));
        }
        if buf.len() == 0 {
            return Ok(0);
        }
        return self.write_at_posix(offset, buf);
    }

    /// Writes bytes from `buf` starting at `offset` without modifying the sequential cursor.
    ///
    /// Errors: Returns [`IoError`] on OS or IOCP failure.
    @platform(windows)
    pub fn write_at(self: &AsyncFile, offset: u64, buf: []u8) Result<usize, IoError> {
        if self.handle == null || self.handle == sc_iocp::invalid_handle() {
            return Err(IoError::new(IoErrorKind::InvalidInput, IoOp::Write));
        }
        if buf.len() == 0 {
            return Ok(0);
        }
        if runtime::current() != null {
            let n = unsafe proactor::iocp_file_write_at(self.handle, offset, buf.ptr, buf.len(), 0);
            if n < 0 {
                return Err(perror::code_error((-n) as i32, IoOp::Write));
            }
            return Ok(n as usize);
        }
        let len32 = if buf.len() > 0x7FFFFFFFusize {
            0x7FFFFFFFu32
        } else {
            buf.len() as u32
        };
        let got = unsafe sc_iocp::sc_iocp_write_file_sync(self.handle, buf.ptr, len32, offset);
        if got < 0 {
            return Err(perror::code_error((-got) as i32, IoOp::Write));
        }
        return Ok(got as usize);
    }

    /// Reads bytes sequentially into `buf` and advances the internal cursor.
    ///
    /// Errors: Returns [`IoError`] on OS failure.
    pub fn read(self: &mut AsyncFile, buf: []mut u8) Result<usize, IoError> {
        let n = self.read_at(self.pos, buf)?;
        self.pos = self.pos + n as u64;
        return Ok(n);
    }

    /// Writes bytes sequentially from `buf` and advances the internal cursor.
    ///
    /// Errors: Returns [`IoError`] on OS failure.
    pub fn write(self: &mut AsyncFile, buf: []u8) Result<usize, IoError> {
        let n = self.write_at(self.pos, buf)?;
        self.pos = self.pos + n as u64;
        return Ok(n);
    }

    /// Writes every byte of `buf` starting at `offset`, looping over short writes.
    ///
    /// Errors: Returns [`IoError`] on OS failure or a zero-byte write.
    pub fn write_all_at(self: &AsyncFile, offset: u64, buf: []u8) Result<Unit, IoError> {
        let mut at: usize = 0;
        while at < buf.len() {
            let rem = unsafe Slice::<u8> { ptr: buf.ptr + at, len: buf.len() - at };
            let n = self.write_at(offset + at as u64, rem)?;
            if n == 0 {
                return Err(IoError::new(IoErrorKind::Other, IoOp::Write));
            }
            at = at + n;
        }
        return Ok(Unit {});
    }

    @platform(!windows)
    fn fsync_posix(self: &AsyncFile) Result<Unit, IoError> {
        let fd = self.fd;
        if runtime::current() != null {
            let rc = blocking::call(
                fn() i32 {
                    return if unsafe unistd::fsync(fd) == 0 {
                        0
                    } else {
                        -errno::errno()
                    };
                },
            );
            if rc < 0 {
                return Err(perror::code_error(-rc, IoOp::Sync));
            }
            return Ok(Unit {});
        }
        if unsafe unistd::fsync(fd) != 0 {
            return Err(perror::last_error(IoOp::Sync));
        }
        return Ok(Unit {});
    }

    /// Flushes file data and metadata to storage asynchronously.
    ///
    /// Errors: Returns [`IoError`] if the sync fails.
    @platform(linux)
    pub fn fsync(self: &AsyncFile) Result<Unit, IoError> {
        if self.fd < 0 {
            return Err(IoError::new(IoErrorKind::InvalidInput, IoOp::Sync));
        }
        if runtime::current() != null && proactor::uring_active() {
            if unsafe proactor::uring_fsync(self.fd, false) != 0 {
                return Err(perror::last_error(IoOp::Sync));
            }
            return Ok(Unit {});
        }
        return self.fsync_posix();
    }

    /// Flushes file data (excluding non-essential metadata) to storage asynchronously.
    ///
    /// Errors: Returns [`IoError`] if the sync fails.
    @platform(linux)
    pub fn fdatasync(self: &AsyncFile) Result<Unit, IoError> {
        if self.fd < 0 {
            return Err(IoError::new(IoErrorKind::InvalidInput, IoOp::Sync));
        }
        if runtime::current() != null && proactor::uring_active() {
            if unsafe proactor::uring_fsync(self.fd, true) != 0 {
                return Err(perror::last_error(IoOp::Sync));
            }
            return Ok(Unit {});
        }
        let fd = self.fd;
        if runtime::current() != null {
            let rc = blocking::call(
                fn() i32 {
                    return if unsafe fdatasync(fd) == 0 {
                        0
                    } else {
                        -errno::errno()
                    };
                },
            );
            if rc < 0 {
                return Err(perror::code_error(-rc, IoOp::Sync));
            }
            return Ok(Unit {});
        }
        if unsafe fdatasync(fd) != 0 {
            return Err(perror::last_error(IoOp::Sync));
        }
        return Ok(Unit {});
    }

    /// Flushes file data and metadata to storage.
    ///
    /// Errors: Returns [`IoError`] if the sync fails.
    @platform(macos | ios | android | wasm)
    pub fn fsync(self: &AsyncFile) Result<Unit, IoError> {
        if self.fd < 0 {
            return Err(IoError::new(IoErrorKind::InvalidInput, IoOp::Sync));
        }
        return self.fsync_posix();
    }

    /// Flushes file data to storage.
    ///
    /// Errors: Returns [`IoError`] if the sync fails.
    @platform(macos | ios | android | wasm)
    pub fn fdatasync(self: &AsyncFile) Result<Unit, IoError> {
        return self.fsync();
    }

    /// Flushes file data and metadata to storage via `FlushFileBuffers`.
    ///
    /// Errors: Returns [`IoError`] if the flush fails.
    @platform(windows)
    pub fn fsync(self: &AsyncFile) Result<Unit, IoError> {
        if self.handle == null || self.handle == sc_iocp::invalid_handle() {
            return Err(IoError::new(IoErrorKind::InvalidInput, IoOp::Sync));
        }
        let haddr = self.handle as usize;
        let rc = if runtime::current() != null {
            blocking::call(
                fn() i32 {
                    return unsafe sc_iocp::sc_iocp_file_flush(ptr::from_addr_mut::<void>(haddr));
                },
            )
        } else {
            unsafe sc_iocp::sc_iocp_file_flush(self.handle)
        };
        if rc < 0 {
            return Err(perror::code_error(-rc, IoOp::Sync));
        }
        return Ok(Unit {});
    }

    /// Flushes file data to storage via `FlushFileBuffers`.
    ///
    /// Errors: Returns [`IoError`] if the flush fails.
    @platform(windows)
    pub fn fdatasync(self: &AsyncFile) Result<Unit, IoError> {
        return self.fsync();
    }

    /// Returns the file size in bytes (via `IORING_OP_STATX` when `io_uring` is active).
    ///
    /// Errors: Returns [`IoError`] if the stat query fails.
    @platform(linux)
    pub fn size(self: &AsyncFile) Result<u64, IoError> {
        if self.fd < 0 {
            return Err(IoError::new(IoErrorKind::InvalidInput, IoOp::Stat));
        }
        if runtime::current() != null && proactor::uring_active() {
            let s = unsafe proactor::uring_statx_size(self.fd);
            if s >= 0 {
                return Ok(s as u64);
            }
        }
        let s = unsafe lseek(self.fd, 0, SEEK_END);
        if s < 0 {
            return Err(perror::last_error(IoOp::Stat));
        }
        return Ok(s as u64);
    }

    /// Returns the file size in bytes.
    ///
    /// Errors: Returns [`IoError`] if `fstat` fails.
    @platform(macos | ios | android | wasm)
    pub fn size(self: &AsyncFile) Result<u64, IoError> {
        if self.fd < 0 {
            return Err(IoError::new(IoErrorKind::InvalidInput, IoOp::Stat));
        }
        let s = unsafe lseek(self.fd, 0, SEEK_END);
        if s < 0 {
            return Err(perror::last_error(IoOp::Stat));
        }
        return Ok(s as u64);
    }

    /// Returns the file size in bytes.
    ///
    /// Errors: Returns [`IoError`] if `GetFileSizeEx` fails.
    @platform(windows)
    pub fn size(self: &AsyncFile) Result<u64, IoError> {
        if self.handle == null || self.handle == sc_iocp::invalid_handle() {
            return Err(IoError::new(IoErrorKind::InvalidInput, IoOp::Stat));
        }
        let s = unsafe sc_iocp::sc_iocp_file_size(self.handle);
        if s < 0 {
            return Err(perror::last_error(IoOp::Stat));
        }
        return Ok(s as u64);
    }

    /// Closes the file descriptor explicitly (idempotent).
    @platform(linux)
    pub fn close(self: &mut AsyncFile) {
        if self.fd >= 0 {
            let fd = self.fd;
            self.fd = -1;
            if runtime::current() != null && proactor::uring_active() {
                let _ = unsafe proactor::uring_close(fd);
            } else {
                let _ = unsafe unistd::close(fd);
            }
        }
    }

    /// Closes the file descriptor explicitly (idempotent).
    @platform(macos | ios | android | wasm)
    pub fn close(self: &mut AsyncFile) {
        if self.fd >= 0 {
            let fd = self.fd;
            self.fd = -1;
            let _ = unsafe unistd::close(fd);
        }
    }

    /// Closes the Win32 file handle explicitly (idempotent).
    @platform(windows)
    pub fn close(self: &mut AsyncFile) {
        if self.handle != null && self.handle != sc_iocp::invalid_handle() {
            let h = self.handle;
            self.handle = sc_iocp::invalid_handle();
            let _ = unsafe sc_iocp::sc_iocp_close_file(h);
        }
    }
    @platform(linux)
    fn close_sync(self: &mut AsyncFile) {
        if self.fd >= 0 {
            let fd = self.fd;
            self.fd = -1;
            proactor::cancel_fd(fd);
            let _ = unsafe unistd::close(fd);
        }
    }

    @platform(macos | ios | android | wasm)
    fn close_sync(self: &mut AsyncFile) {
        self.close();
    }

    @platform(windows)
    fn close_sync(self: &mut AsyncFile) {
        self.close();
    }
}

extend AsyncFile as Free {
    pub fn free(self: &mut AsyncFile) {
        self.close_sync();
    }
}

const BATCH_READ_AT: i32 = 1;
const BATCH_WRITE_AT: i32 = 2;
const BATCH_FSYNC: i32 = 3;
const BATCH_READ_FD: i32 = 4;
const BATCH_WRITE_FD: i32 = 5;

// Queued I/O operation descriptor staged in a `RingBatch` before submission to `io_uring` or fallback execution.
@no_const
struct BatchEntry {
    pub kind: i32, // operation opcode (read, write, fsync, send, recv, etc.)
    pub fd: i32,
    pub handle: *mut void, // OS handle on Windows, or null on POSIX
    pub addr: usize, // caller buffer address (must remain valid until batch completes)
    pub len: usize,
    pub offset: u64, // file offset or `-1` for current stream position
    pub flags: u32,
}

/// Multi-operation I/O batch submitted in one `io_uring_enter` and coroutine park on Linux,
/// with portable sequential fallback on other backends.
@no_const
pub struct IoBatch {
    entries: Vector<BatchEntry>,
}

extend IoBatch {
    /// Creates an empty batch.
    pub fn new() IoBatch {
        return IoBatch { entries: Vector::<BatchEntry>::new() };
    }

    /// Creates an empty batch with space reserved for `cap` queued operations.
    pub fn with_capacity(cap: usize) IoBatch {
        return IoBatch { entries: Vector::<BatchEntry>::with_capacity(cap) };
    }

    /// Returns the number of currently queued operations.
    pub fn len(self: &IoBatch) usize {
        return self.entries.len();
    }

    /// Discards all queued operations without executing them.
    pub fn clear(self: &mut IoBatch) {
        self.entries.clear();
    }

    /// Queues a positional read from `file` at `offset` into `buf`.
    ///
    /// Caller must keep `file` and `buf` alive until `submit_and_wait` returns.
    @platform(!windows)
    pub fn push_read_at(self: &mut IoBatch, file: &AsyncFile, offset: u64, buf: []mut u8) {
        self.entries.push(
            BatchEntry {
                kind: BATCH_READ_AT,
                fd: file.fd,
                handle: null,
                addr: buf.ptr as usize,
                len: buf.len(),
                offset: offset,
                flags: 0,
            },
        );
    }

    /// Queues a positional read from `file` at `offset` into `buf`.
    ///
    /// Caller must keep `file` and `buf` alive until `submit_and_wait` returns.
    @platform(windows)
    pub fn push_read_at(self: &mut IoBatch, file: &AsyncFile, offset: u64, buf: []mut u8) {
        self.entries.push(
            BatchEntry {
                kind: BATCH_READ_AT,
                fd: -1,
                handle: file.handle,
                addr: buf.ptr as usize,
                len: buf.len(),
                offset: offset,
                flags: 0,
            },
        );
    }

    /// Queues a positional write to `file` at `offset` from `buf`.
    ///
    /// Caller must keep `file` and `buf` alive until `submit_and_wait` returns.
    @platform(!windows)
    pub fn push_write_at(self: &mut IoBatch, file: &AsyncFile, offset: u64, buf: []u8) {
        self.entries.push(
            BatchEntry {
                kind: BATCH_WRITE_AT,
                fd: file.fd,
                handle: null,
                addr: buf.ptr as usize,
                len: buf.len(),
                offset: offset,
                flags: 0,
            },
        );
    }

    /// Queues a positional write to `file` at `offset` from `buf`.
    ///
    /// Caller must keep `file` and `buf` alive until `submit_and_wait` returns.
    @platform(windows)
    pub fn push_write_at(self: &mut IoBatch, file: &AsyncFile, offset: u64, buf: []u8) {
        self.entries.push(
            BatchEntry {
                kind: BATCH_WRITE_AT,
                fd: -1,
                handle: file.handle,
                addr: buf.ptr as usize,
                len: buf.len(),
                offset: offset,
                flags: 0,
            },
        );
    }

    /// Queues an `fsync` (or `fdatasync` when `datasync` is true) on `file`.
    @platform(!windows)
    pub fn push_fsync(self: &mut IoBatch, file: &AsyncFile, datasync: bool) {
        self.entries.push(
            BatchEntry {
                kind: BATCH_FSYNC,
                fd: file.fd,
                handle: null,
                addr: 0,
                len: 0,
                offset: 0,
                flags: if datasync {
                    1u32
                } else {
                    0u32
                },
            },
        );
    }

    /// Queues a flush on `file`.
    @platform(windows)
    pub fn push_fsync(self: &mut IoBatch, file: &AsyncFile, datasync: bool) {
        self.entries.push(
            BatchEntry {
                kind: BATCH_FSYNC,
                fd: -1,
                handle: file.handle,
                addr: 0,
                len: 0,
                offset: 0,
                flags: if datasync {
                    1u32
                } else {
                    0u32
                },
            },
        );
    }

    /// Queues a stream or socket read from descriptor `fd` into `buf`.
    pub fn push_read_fd(self: &mut IoBatch, fd: i32, buf: []mut u8) {
        self.entries.push(
            BatchEntry {
                kind: BATCH_READ_FD,
                fd: fd,
                handle: null,
                addr: buf.ptr as usize,
                len: buf.len(),
                offset: 0,
                flags: 0,
            },
        );
    }

    /// Queues a stream or socket write to descriptor `fd` from `buf`.
    pub fn push_write_fd(self: &mut IoBatch, fd: i32, buf: []u8) {
        self.entries.push(
            BatchEntry {
                kind: BATCH_WRITE_FD,
                fd: fd,
                handle: null,
                addr: buf.ptr as usize,
                len: buf.len(),
                offset: 0,
                flags: 0,
            },
        );
    }

    /// Submits all queued operations, waits until all finish, and clears the batch for reuse.
    ///
    /// Returns one `isize` per queued operation: bytes transferred or `0` on success, negative
    /// `-errno` on error.
    @platform(linux)
    pub fn submit_and_wait(self: &mut IoBatch) Vector<isize> {
        let n = self.entries.len();
        let mut out = Vector::<isize>::with_capacity(n);
        if n == 0 {
            return out;
        }
        if runtime::current() != null && proactor::uring_active() {
            let mut sqes = Vector::<sc_uring::IoUringSqe>::with_capacity(n);
            let mut raw_res = Vector::<i32>::with_capacity(n);
            for i in 0..n {
                let e = self.entries.at(i);
                let mut s = unsafe Reflect::zeroed::<sc_uring::IoUringSqe>();
                let clen: u32 = if e.len > 0x7FFFFFFFusize {
                    0x7FFFFFFFu32
                } else {
                    e.len as u32
                };
                if e.kind == BATCH_READ_AT {
                    s.opcode = sc_uring::IORING_OP_READ;
                    s.fd = e.fd;
                    s.addr = e.addr as u64;
                    s.len = clen;
                    s.off = e.offset;
                } else if e.kind == BATCH_WRITE_AT {
                    s.opcode = sc_uring::IORING_OP_WRITE;
                    s.fd = e.fd;
                    s.addr = e.addr as u64;
                    s.len = clen;
                    s.off = e.offset;
                } else if e.kind == BATCH_FSYNC {
                    s.opcode = sc_uring::IORING_OP_FSYNC;
                    s.fd = e.fd;
                    s.op_flags = if e.flags != 0 {
                        sc_uring::IORING_FSYNC_DATASYNC
                    } else {
                        0u32
                    };
                } else if e.kind == BATCH_READ_FD {
                    s.opcode = sc_uring::IORING_OP_READ;
                    s.fd = e.fd;
                    s.addr = e.addr as u64;
                    s.len = clen;
                    s.off = (-1i64) as u64;
                } else {
                    s.opcode = sc_uring::IORING_OP_WRITE;
                    s.fd = e.fd;
                    s.addr = e.addr as u64;
                    s.len = clen;
                    s.off = (-1i64) as u64;
                }
                sqes.push(s);
                raw_res.push(-125);
            }
            let _ = unsafe proactor::uring_submit_batch(sqes.as_ptr(), raw_res.as_mut_ptr(), n);
            for i in 0..n {
                out.push((*raw_res.at(i)) as isize);
            }
            self.entries.clear();
            return out;
        }
        return self.submit_fallback();
    }

    /// Executes all queued operations, waits until all finish, and clears the batch for reuse.
    ///
    /// Returns one `isize` per queued operation: bytes transferred or `0` on success, negative on error.
    @platform(!linux)
    pub fn submit_and_wait(self: &mut IoBatch) Vector<isize> {
        return self.submit_fallback();
    }

    @platform(!windows)
    fn submit_fallback(self: &mut IoBatch) Vector<isize> {
        let n = self.entries.len();
        let mut out = Vector::<isize>::with_capacity(n);
        for i in 0..n {
            let e = self.entries.at(i);
            if e.kind == BATCH_READ_AT {
                let fd = e.fd;
                let addr = e.addr;
                let len = e.len;
                let off = e.offset as i64;
                let r = if runtime::current() != null {
                    blocking::call(
                        fn() isize {
                            return unsafe pread(fd, ptr::from_addr_mut::<void>(addr), len, off);
                        },
                    )
                } else {
                    unsafe pread(fd, ptr::from_addr_mut::<void>(addr), len, off)
                };
                out.push(r);
            } else if e.kind == BATCH_WRITE_AT {
                let fd = e.fd;
                let addr = e.addr;
                let len = e.len;
                let off = e.offset as i64;
                let r = if runtime::current() != null {
                    blocking::call(
                        fn() isize {
                            return unsafe pwrite(fd, ptr::from_addr_mut::<void>(addr), len, off);
                        },
                    )
                } else {
                    unsafe pwrite(fd, ptr::from_addr_mut::<void>(addr), len, off)
                };
                out.push(r);
            } else if e.kind == BATCH_FSYNC {
                let fd = e.fd;
                let r = if runtime::current() != null {
                    blocking::call(
                        fn() isize {
                            return (unsafe unistd::fsync(fd)) as isize;
                        },
                    )
                } else {
                    (unsafe unistd::fsync(fd)) as isize
                };
                out.push(r);
            } else if e.kind == BATCH_READ_FD {
                let s = unsafe SliceMut::<u8> { ptr: ptr::from_addr_mut::<u8>(e.addr), len: e.len };
                out.push(io::read(e.fd, s));
            } else {
                let s = unsafe Slice::<u8> { ptr: ptr::from_addr_mut::<u8>(e.addr), len: e.len };
                out.push(io::write(e.fd, s));
            }
        }
        self.entries.clear();
        return out;
    }

    @platform(windows)
    fn submit_fallback(self: &mut IoBatch) Vector<isize> {
        let n = self.entries.len();
        let mut out = Vector::<isize>::with_capacity(n);
        for i in 0..n {
            let e = self.entries.at(i);
            if e.kind == BATCH_READ_AT {
                let r = unsafe proactor::iocp_file_read_at(
                    e.handle,
                    e.offset,
                    ptr::from_addr_mut::<u8>(e.addr),
                    e.len,
                    0,
                );
                out.push(r);
            } else if e.kind == BATCH_WRITE_AT {
                let r = unsafe proactor::iocp_file_write_at(
                    e.handle,
                    e.offset,
                    ptr::from_addr_mut::<u8>(e.addr),
                    e.len,
                    0,
                );
                out.push(r);
            } else if e.kind == BATCH_FSYNC {
                let haddr = e.handle as usize;
                let r = blocking::call(
                    fn() isize {
                        return (unsafe sc_iocp::sc_iocp_file_flush(ptr::from_addr_mut::<void>(haddr))) as isize;
                    },
                );
                out.push(r);
            } else if e.kind == BATCH_READ_FD {
                let s = unsafe SliceMut::<u8> { ptr: ptr::from_addr_mut::<u8>(e.addr), len: e.len };
                out.push(io::read(e.fd, s));
            } else {
                let s = unsafe Slice::<u8> { ptr: ptr::from_addr_mut::<u8>(e.addr), len: e.len };
                out.push(io::write(e.fd, s));
            }
        }
        self.entries.clear();
        return out;
    }
}

// Address/length view of one registered fixed buffer slot returned by `RegBuffers`.
@no_const
struct RegBufView {
    pub addr: usize,
    pub len: usize,
}

// Linux provided-buffer ring (`IORING_REGISTER_PBUF_RING`) state owning the 64-byte-aligned backing
// slab and kernel-shared ring header (`k_ring`), with round-robin fallback when pbuf rings are unavailable.
@platform(linux)
@no_const
struct BufRingState
    invariant self.slab == null && self.slab_bytes == 0 || Global::owns(self.slab, self.slab_bytes, 64)
{
    slab: *mut u8, // contiguous slab holding `count * buf_size` bytes
    slab_bytes: usize,
    pub count: u32, // power-of-two buffer count
    pub mask: u16, // `count - 1` wrap mask for ring indices
    pub bgid: u16, // `io_uring` buffer group ID
    pub buf_size: usize,
    pub tail: u16, // producer tail mirrored into `k_ring->tail` on buffer replenishment
    pub pbuf_active: bool, // true when `k_ring` is registered with kernel `ring_fd`
    pub next_fallback: u32, // round-robin index used when `pbuf_active == false`
    pub k_ring: *mut sc_uring::IoUringBuf, // mmap'd kernel-shared `io_uring_buf_ring`, or null
    pub ring_fd: i32, // `io_uring` fd where `bgid` was registered, or -1
}

// Non-Linux fallback buffer-ring state owning a 64-byte-aligned slab without kernel pbuf registration.
@platform(!linux)
@no_const
struct BufRingState
    invariant self.slab == null && self.slab_bytes == 0 || Global::owns(self.slab, self.slab_bytes, 64)
{
    slab: *mut u8,
    slab_bytes: usize,
    pub count: u32,
    pub mask: u16,
    pub bgid: u16,
    pub buf_size: usize,
    pub tail: u16,
    pub pbuf_active: bool,
    pub next_fallback: u32,
}

/// Provided buffer ring registered with an [`IoRing`] (Linux 5.19+ `IORING_REGISTER_PBUF_RING`),
/// or a reusable buffer slab on other backends.
///
/// Ownership: Must outlive every [`RecvBuf`] borrowed from it.
@no_const
pub struct BufRing
    invariant self.state == null || Global::owns(self.state, sizeof(BufRingState), alignof(BufRingState))
{
    state: *mut BufRingState,
}

/// Received payload slice backed by a [`BufRing`] slot.
///
/// Ownership: Dropping recycles the buffer slot back to the owning [`BufRing`].
@no_const
pub struct RecvBuf {
    state: *mut BufRingState,
    ptr: *mut u8,
    len: usize,
    bid: u16,
    valid: bool,
}

extend RecvBuf {
    /// Returns the received bytes (empty on EOF).
    pub fn as_slice(self: &RecvBuf) []u8 {
        if self.len == 0 || self.ptr == null {
            return unsafe Slice::<u8> { ptr: null, len: 0 };
        }
        return unsafe Slice::<u8> { ptr: self.ptr, len: self.len };
    }

    /// Returns the number of received bytes.
    pub fn len(self: &RecvBuf) usize {
        return self.len;
    }

    /// Returns the buffer slot identifier within the owning [`BufRing`].
    pub fn buffer_id(self: &RecvBuf) u16 {
        return self.bid;
    }
}

@platform(linux)
fn recv_buf_recycle(st: *mut BufRingState, bid: u16) {
    if unsafe (*st).pbuf_active && unsafe (*st).k_ring != null {
        let t = unsafe (*st).tail;
        let base = unsafe ((*st).slab + bid as usize * (*st).buf_size);
        unsafe sc_uring::sc_uring_pbuf_ring_add((*st).k_ring, (*st).mask, t, base, (*st).buf_size as u32, bid);
        let nt = t.wrapping_add(1);
        unsafe (*st).tail = nt;
        unsafe sc_uring::sc_uring_pbuf_ring_advance((*st).k_ring, nt);
    }
}

@platform(!linux)
fn recv_buf_recycle(_st: *mut BufRingState, _bid: u16) {}

extend RecvBuf as Free {
    pub fn free(self: &mut RecvBuf) {
        if !self.valid || self.state == null {
            return;
        }
        self.valid = false;
        recv_buf_recycle(self.state, self.bid);
    }
}

extend BufRing {
    /// Returns whether this ring is backed by a kernel-mapped `IORING_REGISTER_PBUF_RING`.
    pub fn is_kernel_ring(self: &BufRing) bool {
        return self.state != null && unsafe (*self.state).pbuf_active;
    }

    /// Returns the byte capacity of each buffer slot.
    pub fn buf_size(self: &BufRing) usize {
        return if self.state != null {
            unsafe (*self.state).buf_size
        } else {
            0
        };
    }

    /// Returns the number of buffer slots in the ring.
    pub fn count(self: &BufRing) u32 {
        return if self.state != null {
            unsafe (*self.state).count
        } else {
            0
        };
    }

    /// Returns the buffer group identifier registered with the ring.
    pub fn bgid(self: &BufRing) u16 {
        return if self.state != null {
            unsafe (*self.state).bgid
        } else {
            0
        };
    }
}

@platform(linux)
fn make_buf_ring_state(slab: *mut u8, slab_bytes: usize, count: u32, bgid: u16, buf_size: usize) BufRingState
    requires count >= 2 && (slab == null && slab_bytes == 0 || Global::owns(slab, slab_bytes, 64))
{
    return BufRingState {
        slab: slab,
        slab_bytes: slab_bytes,
        count: count,
        mask: (count - 1) as u16,
        bgid: bgid,
        buf_size: buf_size,
        tail: 0,
        pbuf_active: false,
        next_fallback: 0,
        k_ring: null,
        ring_fd: -1,
    };
}

@platform(!linux)
fn make_buf_ring_state(slab: *mut u8, slab_bytes: usize, count: u32, bgid: u16, buf_size: usize) BufRingState
    requires count >= 2 && (slab == null && slab_bytes == 0 || Global::owns(slab, slab_bytes, 64))
{
    return BufRingState {
        slab: slab,
        slab_bytes: slab_bytes,
        count: count,
        mask: (count - 1) as u16,
        bgid: bgid,
        buf_size: buf_size,
        tail: 0,
        pbuf_active: false,
        next_fallback: 0,
    };
}

@platform(linux)
fn buf_ring_unregister(st: *mut BufRingState) {
    if unsafe (*st).pbuf_active && unsafe (*st).k_ring != null {
        let mut tmp = unsafe Reflect::zeroed::<sc_uring::Uring>();
        tmp.ring_fd = unsafe (*st).ring_fd;
        unsafe sc_uring::sc_uring_free_pbuf_ring(&mut tmp, (*st).k_ring, (*st).count, (*st).bgid);
        unsafe (*st).k_ring = null;
    }
}

@platform(!linux)
fn buf_ring_unregister(_st: *mut BufRingState) {}

extend BufRing as Free {
    pub fn free(self: &mut BufRing) {
        if self.state == null {
            return;
        }
        let st = self.state;
        self.state = null;
        buf_ring_unregister(st);
        let (slab, slab_bytes) = unsafe ((*st).slab, (*st).slab_bytes);
        let mut g = Global {};
        unsafe g.dealloc(st, sizeof(BufRingState), alignof(BufRingState));
        if slab != null {
            unsafe g.dealloc(slab, slab_bytes, 64);
        }
    }
}

/// Multishot accept stream backed by `IORING_ACCEPT_MULTISHOT` on Linux 5.19+, or per-call
/// non-blocking accept on other backends.
@no_const
pub struct MultishotAccept {
    listen_fd: i32,
    armed: bool,
    ud: u64,
}

/// Multishot receive stream backed by `IORING_RECV_MULTISHOT | IOSQE_BUFFER_SELECT` on Linux 5.19+,
/// or per-call receive on other backends.
@no_const
pub struct MultishotRecv {
    sock_fd: i32,
    bgid: u16,
    armed: bool,
    ud: u64,
}

/// Dedicated `io_uring` submission/completion ring supporting fixed buffers, fixed files,
/// provided buffer rings, and multishot operations, with portable fallbacks when unavailable.
@platform(linux)
@no_const
pub struct IoRing {
    ring: sc_uring::Uring,
    active: bool,
    bufs_reg: bool,
    files_reg: bool,
    reg_bufs: Vector<RegBufView>,
    reg_files: Vector<i32>,
    pending_cqes: Vector<sc_uring::IoUringCqe>,
    next_ud: u64,
}

/// Portable fallback `IoRing` handle on non-Linux targets.
@platform(!linux)
@no_const
pub struct IoRing {
    reg_bufs: Vector<RegBufView>,
    reg_files: Vector<i32>,
    next_ud: u64,
}

@platform(linux)
fn io_ring_take_pending(self: &mut IoRing, want_ud: u64, out: *mut sc_uring::IoUringCqe) bool {
    let n = self.pending_cqes.len();
    for i in 0usize..n {
        let c = *self.pending_cqes.at(i);
        if c.user_data == want_ud {
            unsafe {
                *out = c;
            }
            let mut j = i;
            while j + 1 < n {
                self.pending_cqes[j] = *self.pending_cqes.at(j + 1);
                j = j + 1;
            }
            let _ = self.pending_cqes.pop();
            return true;
        }
    }
    return false;
}

@platform(linux)
fn io_ring_wait_cqe(self: &mut IoRing, want_ud: u64, out: *mut sc_uring::IoUringCqe) bool {
    if self.ring.pending_sqes > 0 {
        let _ = unsafe sc_uring::sc_uring_submit_and_wait(&mut self.ring, 0, false, 0);
    }
    if io_ring_take_pending(self, want_ud, out) {
        return true;
    }
    let mut tmp = unsafe Reflect::zeroed::<sc_uring::IoUringCqe>();
    loop {
        while unsafe sc_uring::sc_uring_peek_cqe(&mut self.ring, &mut tmp) {
            if tmp.user_data == want_ud {
                unsafe {
                    *out = tmp;
                }
                return true;
            }
            self.pending_cqes.push(tmp);
        }
        if runtime::current() != null && proactor::uring_active() {
            if !unsafe proactor::uring_poll(self.ring.ring_fd, false, 0) {
                return false;
            }
        } else {
            let rc = unsafe sc_uring::sc_uring_submit_and_wait(&mut self.ring, 1, false, 0);
            if rc < 0 {
                return false;
            }
        }
    }
}

extend IoRing {
    /// Creates an [`IoRing`] with submission queue capacity `entries` (rounded up by the kernel
    /// to a power of two).
    ///
    /// Errors: Returns [`IoError`] if ring setup fails unexpectedly.
    @platform(linux)
    pub fn new(entries: u32) Result<IoRing, IoError> {
        let sz = if entries < 8 {
            8u32
        } else {
            entries
        };
        let mut r = IoRing {
            ring: unsafe Reflect::zeroed::<sc_uring::Uring>(),
            active: false,
            bufs_reg: false,
            files_reg: false,
            reg_bufs: Vector::<RegBufView>::new(),
            reg_files: Vector::<i32>::new(),
            pending_cqes: Vector::<sc_uring::IoUringCqe>::new(),
            next_ud: 16,
        };
        r.ring.ring_fd = -1;
        r.ring.wake_efd = -1;
        if proactor::uring_active() {
            if unsafe sc_uring::sc_uring_init(&mut r.ring, sz, sz * 4, 0) == 0 {
                r.active = true;
            }
        }
        return Ok(r);
    }

    /// Creates a fallback [`IoRing`] on non-Linux platforms.
    @platform(!linux)
    pub fn new(_entries: u32) Result<IoRing, IoError> {
        return Ok(IoRing { reg_bufs: Vector::<RegBufView>::new(), reg_files: Vector::<i32>::new(), next_ud: 16 });
    }

    /// Returns whether this ring is backed by a native Linux `io_uring` instance.
    @platform(linux)
    pub fn is_native_uring(self: &IoRing) bool {
        return self.active;
    }

    /// Returns `false` on non-Linux platforms.
    @platform(!linux)
    pub fn is_native_uring(self: &IoRing) bool {
        return false;
    }

    /// Registers pre-allocated slices for zero-pin `read_fixed` and `write_fixed` operations.
    ///
    /// Caller must keep all backing slices alive until `unregister_buffers` or [`IoRing`] drop.
    ///
    /// Errors: Returns [`IoError`] if kernel buffer registration fails.
    @platform(linux)
    pub fn register_buffers(self: &mut IoRing, bufs: [][]mut u8) Result<Unit, IoError> {
        self.unregister_buffers();
        let n = bufs.len();
        self.reg_bufs = Vector::<RegBufView>::with_capacity(n);
        let mut iovs = Vector::<sc_uring::Iovec>::with_capacity(n);
        for i in 0..n {
            let b = bufs[i];
            self.reg_bufs.push(RegBufView { addr: b.ptr as usize, len: b.len() });
            iovs.push(sc_uring::Iovec { iov_base: b.ptr, iov_len: b.len() });
        }
        if self.active && n > 0 {
            if unsafe sc_uring::sc_uring_register_buffers(&mut self.ring, iovs.as_ptr(), n as u32) != 0 {
                return Err(perror::last_error(IoOp::Other));
            }
            self.bufs_reg = true;
        }
        return Ok(Unit {});
    }

    /// Records `bufs` for fallback `read_fixed` and `write_fixed` operations.
    ///
    /// Caller must keep all backing slices alive until `unregister_buffers` or [`IoRing`] drop.
    @platform(!linux)
    pub fn register_buffers(self: &mut IoRing, bufs: [][]mut u8) Result<Unit, IoError> {
        self.reg_bufs.clear();
        for i in 0..bufs.len() {
            let b = bufs[i];
            self.reg_bufs.push(RegBufView { addr: b.ptr as usize, len: b.len() });
        }
        return Ok(Unit {});
    }

    /// Unregisters all fixed buffers from the ring.
    @platform(linux)
    pub fn unregister_buffers(self: &mut IoRing) {
        if self.active && self.bufs_reg {
            let _ = unsafe sc_uring::sc_uring_unregister_buffers(&mut self.ring);
            self.bufs_reg = false;
        }
        self.reg_bufs.clear();
    }

    /// Clears the recorded fixed buffer table.
    @platform(!linux)
    pub fn unregister_buffers(self: &mut IoRing) {
        self.reg_bufs.clear();
    }

    /// Registers file descriptors for fixed-file (`IOSQE_FIXED_FILE`) operations.
    ///
    /// Errors: Returns [`IoError`] if kernel registration fails.
    @platform(linux)
    pub fn register_files(self: &mut IoRing, fds: []i32) Result<Unit, IoError> {
        self.unregister_files();
        let n = fds.len();
        self.reg_files = Vector::<i32>::with_capacity(n);
        for i in 0..n {
            self.reg_files.push(fds[i]);
        }
        if self.active && n > 0 {
            if unsafe sc_uring::sc_uring_register_files(&mut self.ring, self.reg_files.as_ptr(), n as u32) != 0 {
                return Err(perror::last_error(IoOp::Other));
            }
            self.files_reg = true;
        }
        return Ok(Unit {});
    }

    /// Records file descriptors for fallback fixed-file operations.
    @platform(!linux)
    pub fn register_files(self: &mut IoRing, fds: []i32) Result<Unit, IoError> {
        self.reg_files.clear();
        for i in 0..fds.len() {
            self.reg_files.push(fds[i]);
        }
        return Ok(Unit {});
    }

    /// Replaces one descriptor slot in the registered file table (`IORING_REGISTER_FILES_UPDATE`).
    ///
    /// Errors: Returns [`IoError`] if `slot` is out of bounds or kernel update fails.
    @platform(linux)
    pub fn update_file(self: &mut IoRing, slot: u32, fd: i32) Result<Unit, IoError> {
        if slot as usize >= self.reg_files.len() {
            return Err(IoError::new(IoErrorKind::InvalidInput, IoOp::Other));
        }
        self.reg_files[slot as usize] = fd;
        if self.active && self.files_reg {
            let one: i32 = fd;
            if unsafe sc_uring::sc_uring_register_files_update(&mut self.ring, slot, &one, 1) < 0 {
                return Err(perror::last_error(IoOp::Other));
            }
        }
        return Ok(Unit {});
    }

    /// Replaces one descriptor slot in the recorded fixed-file table.
    ///
    /// Errors: Returns [`IoError`] if `slot` is out of bounds.
    @platform(!linux)
    pub fn update_file(self: &mut IoRing, slot: u32, fd: i32) Result<Unit, IoError> {
        if slot as usize >= self.reg_files.len() {
            return Err(IoError::new(IoErrorKind::InvalidInput, IoOp::Other));
        }
        self.reg_files[slot as usize] = fd;
        return Ok(Unit {});
    }

    /// Unregisters the fixed-file table from the ring.
    @platform(linux)
    pub fn unregister_files(self: &mut IoRing) {
        if self.active && self.files_reg {
            let _ = unsafe sc_uring::sc_uring_unregister_files(&mut self.ring);
            self.files_reg = false;
        }
        self.reg_files.clear();
    }

    /// Clears the recorded fixed-file table.
    @platform(!linux)
    pub fn unregister_files(self: &mut IoRing) {
        self.reg_files.clear();
    }

    @platform(linux)
    fn rw_fixed_uring(
        self: &mut IoRing,
        fd: i32,
        bv: RegBufView,
        buf_idx: u16,
        offset: u64,
        want: usize,
        opcode: u8,
        op: IoOp,
    ) Result<usize, IoError> {
        let sqe = unsafe sc_uring::sc_uring_get_sqe(&mut self.ring);
        if sqe == null {
            return Err(IoError::new(IoErrorKind::WouldBlock, op));
        }
        let ud = self.next_ud;
        self.next_ud = ud + 1;
        unsafe {
            (*sqe).opcode = opcode;
            (*sqe).fd = fd;
            (*sqe).addr = bv.addr as u64;
            (*sqe).len = want as u32;
            (*sqe).off = offset;
            (*sqe).buf_index = buf_idx;
            (*sqe).user_data = ud;
        }
        let mut cqe = unsafe Reflect::zeroed::<sc_uring::IoUringCqe>();
        if !io_ring_wait_cqe(self, ud, &mut cqe) {
            return Err(IoError::new(IoErrorKind::Other, op));
        }
        if cqe.res < 0 {
            return Err(perror::code_error(-cqe.res, op));
        }
        return Ok(cqe.res as usize);
    }

    /// Reads up to `len` bytes from `file` at `offset` into registered buffer `buf_idx`.
    ///
    /// Errors: Returns [`IoError`] if `buf_idx` is invalid or the I/O fails.
    @platform(linux)
    pub fn read_fixed(self: &mut IoRing, file: &AsyncFile, buf_idx: u16, offset: u64, len: usize) Result<usize, IoError> {
        if buf_idx as usize >= self.reg_bufs.len() {
            return Err(IoError::new(IoErrorKind::InvalidInput, IoOp::Read));
        }
        let bv = *self.reg_bufs.at(buf_idx as usize);
        let want = len.min(bv.len);
        if self.active && self.bufs_reg {
            return self.rw_fixed_uring(file.fd, bv, buf_idx, offset, want, sc_uring::IORING_OP_READ_FIXED, IoOp::Read);
        }
        let s = unsafe SliceMut::<u8> { ptr: ptr::from_addr_mut::<u8>(bv.addr), len: want };
        return file.read_at(offset, s);
    }

    /// Reads up to `len` bytes from `file` at `offset` into registered buffer `buf_idx`.
    ///
    /// Errors: Returns [`IoError`] if `buf_idx` is invalid or the I/O fails.
    @platform(!linux)
    pub fn read_fixed(self: &mut IoRing, file: &AsyncFile, buf_idx: u16, offset: u64, len: usize) Result<usize, IoError> {
        if buf_idx as usize >= self.reg_bufs.len() {
            return Err(IoError::new(IoErrorKind::InvalidInput, IoOp::Read));
        }
        let bv = *self.reg_bufs.at(buf_idx as usize);
        let want = len.min(bv.len);
        let s = unsafe SliceMut::<u8> { ptr: ptr::from_addr_mut::<u8>(bv.addr), len: want };
        return file.read_at(offset, s);
    }

    /// Writes up to `len` bytes to `file` at `offset` from registered buffer `buf_idx`.
    ///
    /// Errors: Returns [`IoError`] if `buf_idx` is invalid or the I/O fails.
    @platform(linux)
    pub fn write_fixed(self: &mut IoRing, file: &AsyncFile, buf_idx: u16, offset: u64, len: usize) Result<
        usize,
        IoError
    > {
        if buf_idx as usize >= self.reg_bufs.len() {
            return Err(IoError::new(IoErrorKind::InvalidInput, IoOp::Write));
        }
        let bv = *self.reg_bufs.at(buf_idx as usize);
        let want = len.min(bv.len);
        if self.active && self.bufs_reg {
            return self.rw_fixed_uring(file.fd, bv, buf_idx, offset, want, sc_uring::IORING_OP_WRITE_FIXED, IoOp::Write);
        }
        let s = unsafe Slice::<u8> { ptr: ptr::from_addr_mut::<u8>(bv.addr), len: want };
        return file.write_at(offset, s);
    }

    /// Writes up to `len` bytes to `file` at `offset` from registered buffer `buf_idx`.
    ///
    /// Errors: Returns [`IoError`] if `buf_idx` is invalid or the I/O fails.
    @platform(!linux)
    pub fn write_fixed(self: &mut IoRing, file: &AsyncFile, buf_idx: u16, offset: u64, len: usize) Result<
        usize,
        IoError
    > {
        if buf_idx as usize >= self.reg_bufs.len() {
            return Err(IoError::new(IoErrorKind::InvalidInput, IoOp::Write));
        }
        let bv = *self.reg_bufs.at(buf_idx as usize);
        let want = if len < bv.len {
            len
        } else {
            bv.len
        };
        let s = unsafe Slice::<u8> { ptr: ptr::from_addr_mut::<u8>(bv.addr), len: want };
        return file.write_at(offset, s);
    }

    /// Reads from registered file `file_slot` at `offset` into registered buffer `buf_idx`
    /// (`IORING_OP_READ_FIXED` with `IOSQE_FIXED_FILE`).
    ///
    /// Errors: Returns [`IoError`] if either index is invalid or the I/O fails.
    @platform(linux)
    pub fn read_fixed_both(self: &mut IoRing, file_slot: u32, buf_idx: u16, offset: u64, len: usize) Result<
        usize,
        IoError
    > {
        if file_slot as usize >= self.reg_files.len() || buf_idx as usize >= self.reg_bufs.len() {
            return Err(IoError::new(IoErrorKind::InvalidInput, IoOp::Read));
        }
        let bv = *self.reg_bufs.at(buf_idx as usize);
        let want = if len < bv.len {
            len
        } else {
            bv.len
        };
        if self.active && self.bufs_reg && self.files_reg {
            let sqe = unsafe sc_uring::sc_uring_get_sqe(&mut self.ring);
            if sqe == null {
                return Err(IoError::new(IoErrorKind::WouldBlock, IoOp::Read));
            }
            let ud = self.next_ud;
            self.next_ud = ud + 1;
            unsafe {
                (*sqe).opcode = sc_uring::IORING_OP_READ_FIXED;
                (*sqe).flags = sc_uring::IOSQE_FIXED_FILE;
                (*sqe).fd = file_slot as i32;
                (*sqe).addr = bv.addr as u64;
                (*sqe).len = want as u32;
                (*sqe).off = offset;
                (*sqe).buf_index = buf_idx;
                (*sqe).user_data = ud;
            }
            let mut cqe = unsafe Reflect::zeroed::<sc_uring::IoUringCqe>();
            if !io_ring_wait_cqe(self, ud, &mut cqe) {
                return Err(IoError::new(IoErrorKind::Other, IoOp::Read));
            }
            if cqe.res < 0 {
                return Err(perror::code_error(-cqe.res, IoOp::Read));
            }
            return Ok(cqe.res as usize);
        }
        return self.pread_fixed_both_posix(file_slot, bv, offset, want);
    }

    /// Reads from registered file `file_slot` into registered buffer `buf_idx`.
    ///
    /// Errors: Returns [`IoError`] if either index is invalid or the I/O fails.
    @platform(windows)
    pub fn read_fixed_both(self: &mut IoRing, file_slot: u32, buf_idx: u16, _offset: u64, len: usize) Result<
        usize,
        IoError
    > {
        if file_slot as usize >= self.reg_files.len() || buf_idx as usize >= self.reg_bufs.len() {
            return Err(IoError::new(IoErrorKind::InvalidInput, IoOp::Read));
        }
        let bv = *self.reg_bufs.at(buf_idx as usize);
        let want = if len < bv.len {
            len
        } else {
            bv.len
        };
        let fd = *self.reg_files.at(file_slot as usize);
        let s = unsafe SliceMut::<u8> { ptr: ptr::from_addr_mut::<u8>(bv.addr), len: want };
        let n = io::read(fd, s);
        if n < 0 {
            return Err(IoError::new(IoErrorKind::Other, IoOp::Read));
        }
        return Ok(n as usize);
    }

    @platform(!windows)
    fn pread_fixed_both_posix(self: &IoRing, file_slot: u32, bv: RegBufView, offset: u64, want: usize) Result<
        usize,
        IoError
    > {
        let fd = *self.reg_files.at(file_slot as usize);
        let n = unsafe pread(fd, ptr::from_addr_mut::<void>(bv.addr), want, offset as i64);
        if n < 0 {
            return Err(perror::last_error(IoOp::Read));
        }
        return Ok(n as usize);
    }

    /// Reads from registered file `file_slot` at `offset` into registered buffer `buf_idx`.
    ///
    /// Errors: Returns [`IoError`] if either index is invalid or the I/O fails.
    @platform(macos | ios | android | wasm)
    pub fn read_fixed_both(self: &mut IoRing, file_slot: u32, buf_idx: u16, offset: u64, len: usize) Result<
        usize,
        IoError
    > {
        if file_slot as usize >= self.reg_files.len() || buf_idx as usize >= self.reg_bufs.len() {
            return Err(IoError::new(IoErrorKind::InvalidInput, IoOp::Read));
        }
        let bv = *self.reg_bufs.at(buf_idx as usize);
        let want = len.min(bv.len);
        return self.pread_fixed_both_posix(file_slot, bv, offset, want);
    }

    /// Allocates and registers a provided buffer ring (`count` must be a power of two >= 2).
    ///
    /// Errors: Returns [`IoError`] on invalid parameters or allocation failure.
    pub fn create_buf_ring(self: &mut IoRing, bgid: u16, count: u32, buf_size: usize) Result<BufRing, IoError> {
        if count < 2 || (count & count - 1) != 0 || buf_size == 0 {
            return Err(IoError::new(IoErrorKind::InvalidInput, IoOp::Other));
        }
        if count as usize > isize::MAX as usize / buf_size {
            return Err(IoError::new(IoErrorKind::InvalidInput, IoOp::Other));
        }
        let slab_bytes = count as usize * buf_size;
        let mut g = Global {};
        let slab = (unsafe g.alloc(slab_bytes, 64)) as *mut u8;
        let init_state = make_buf_ring_state(slab, slab_bytes, count, bgid, buf_size);
        let st = (unsafe g.alloc(sizeof(BufRingState), alignof(BufRingState))) as *mut BufRingState;
        unsafe st[0] = init_state;
        let mut br = BufRing { state: st };
        io_ring_attach_pbuf(self, &mut br, slab, count, buf_size, bgid);
        return Ok(br);
    }

    /// Receives from socket `fd` into a buffer selected from `br` (`IOSQE_BUFFER_SELECT`).
    ///
    /// Errors: Returns [`IoError`] on socket failure or buffer ring exhaustion.
    @platform(linux)
    pub fn recv_provided(self: &mut IoRing, fd: i32, br: &mut BufRing) Result<RecvBuf, IoError> {
        let st = br.state;
        if st == null {
            return Err(IoError::new(IoErrorKind::InvalidInput, IoOp::Recv));
        }
        if self.active && unsafe (*st).pbuf_active {
            let sqe = unsafe sc_uring::sc_uring_get_sqe(&mut self.ring);
            if sqe == null {
                return Err(IoError::new(IoErrorKind::WouldBlock, IoOp::Recv));
            }
            let ud = self.next_ud;
            self.next_ud = ud + 1;
            unsafe {
                (*sqe).opcode = sc_uring::IORING_OP_RECV;
                (*sqe).flags = sc_uring::IOSQE_BUFFER_SELECT;
                (*sqe).fd = fd;
                (*sqe).len = (*st).buf_size as u32;
                (*sqe).buf_index = (*st).bgid;
                (*sqe).user_data = ud;
            }
            let mut cqe = unsafe Reflect::zeroed::<sc_uring::IoUringCqe>();
            if !io_ring_wait_cqe(self, ud, &mut cqe) {
                return Err(IoError::new(IoErrorKind::Other, IoOp::Recv));
            }
            if cqe.res < 0 {
                return Err(perror::code_error(-cqe.res, IoOp::Recv));
            }
            let has_buf = (cqe.flags & sc_uring::IORING_CQE_F_BUFFER) != 0;
            let bid = if has_buf {
                (cqe.flags >> sc_uring::IORING_CQE_BUFFER_SHIFT) as u16
            } else {
                0u16
            };
            let base = unsafe ((*st).slab + bid as usize * (*st).buf_size);
            return Ok(RecvBuf { state: st, ptr: base, len: cqe.res as usize, bid: bid, valid: has_buf });
        }
        return recv_provided_fallback(fd, st);
    }

    /// Receives from socket `fd` into a buffer allocated from `br`.
    ///
    /// Errors: Returns [`IoError`] on socket failure.
    @platform(!linux)
    pub fn recv_provided(self: &mut IoRing, fd: i32, br: &mut BufRing) Result<RecvBuf, IoError> {
        let st = br.state;
        if st == null {
            return Err(IoError::new(IoErrorKind::InvalidInput, IoOp::Recv));
        }
        return recv_provided_fallback(fd, st);
    }

    /// Creates a [`MultishotAccept`] stream on listening descriptor `listen_fd`.
    pub fn accept_multishot(self: &mut IoRing, listen_fd: i32) MultishotAccept {
        let ud = self.next_ud;
        self.next_ud = ud + 1;
        return MultishotAccept { listen_fd: listen_fd, armed: false, ud: ud };
    }

    /// Creates a [`MultishotRecv`] stream on socket `sock_fd` backed by `br`.
    pub fn recv_multishot(self: &mut IoRing, sock_fd: i32, br: &BufRing) MultishotRecv {
        let ud = self.next_ud;
        self.next_ud = ud + 1;
        return MultishotRecv { sock_fd: sock_fd, bgid: br.bgid(), armed: false, ud: ud };
    }
}

fn recv_provided_fallback(fd: i32, st: *mut BufRingState) Result<RecvBuf, IoError> {
    let idx = unsafe (*st).next_fallback % unsafe (*st).count;
    unsafe (*st).next_fallback = idx + 1;
    let base = unsafe ((*st).slab + idx as usize * (*st).buf_size);
    let s = unsafe SliceMut::<u8> { ptr: base, len: (*st).buf_size };
    let n = io::read(fd, s);
    if n < 0 {
        return Err(IoError::new(IoErrorKind::Other, IoOp::Recv));
    }
    return Ok(RecvBuf { state: st, ptr: base, len: n as usize, bid: idx as u16, valid: false });
}

extend MultishotAccept {
    /// Yields the next accepted non-blocking client descriptor using `IORING_ACCEPT_MULTISHOT`
    /// when available.
    ///
    /// Errors: Returns [`IoError`] on accept failure or cancellation.
    @platform(linux)
    pub fn next(self: &mut MultishotAccept, ring: &mut IoRing) Result<i32, IoError> {
        if ring.active && (proactor::uring_caps() & sc_uring::CAP_MULTISHOT) != 0 {
            loop {
                if !self.armed {
                    let mut sqe = unsafe sc_uring::sc_uring_get_sqe(&mut ring.ring);
                    if sqe == null {
                        let _ = unsafe sc_uring::sc_uring_submit_and_wait(&mut ring.ring, 0, false, 0);
                        sqe = unsafe sc_uring::sc_uring_get_sqe(&mut ring.ring);
                        if sqe == null {
                            return Err(IoError::new(IoErrorKind::WouldBlock, IoOp::Accept));
                        }
                    }
                    unsafe {
                        (*sqe).opcode = sc_uring::IORING_OP_ACCEPT;
                        (*sqe).ioprio = sc_uring::IORING_ACCEPT_MULTISHOT;
                        (*sqe).fd = self.listen_fd;
                        (*sqe).op_flags = sc_uring::SOCK_NONBLOCK | sc_uring::SOCK_CLOEXEC;
                        (*sqe).user_data = self.ud;
                    }
                    self.armed = true;
                }
                let mut cqe = unsafe Reflect::zeroed::<sc_uring::IoUringCqe>();
                if !io_ring_wait_cqe(ring, self.ud, &mut cqe) {
                    self.armed = false;
                    return Err(IoError::new(IoErrorKind::Other, IoOp::Accept));
                }
                if (cqe.flags & sc_uring::IORING_CQE_F_MORE) == 0 {
                    self.armed = false;
                }
                if cqe.res == -11 {
                    let _ = unsafe proactor::uring_poll(self.listen_fd, false, 0);
                    continue;
                }
                if cqe.res < 0 {
                    return Err(perror::code_error(-cqe.res, IoOp::Accept));
                }
                let one: i32 = 1;
                let _ = unsafe io_setsockopt(cqe.res, 6, 1, (&one) as *const i32, sizeof(i32) as u32);
                return Ok(cqe.res);
            }
        }
        let fd = io::accept(self.listen_fd, 0);
        if fd < 0 {
            return Err(IoError::new(IoErrorKind::Other, IoOp::Accept));
        }
        return Ok(fd);
    }

    /// Yields the next accepted non-blocking client descriptor.
    ///
    /// Errors: Returns [`IoError`] on accept failure or cancellation.
    @platform(!linux)
    pub fn next(self: &mut MultishotAccept, _ring: &mut IoRing) Result<i32, IoError> {
        let fd = io::accept(self.listen_fd, 0);
        if fd < 0 {
            return Err(IoError::new(IoErrorKind::Other, IoOp::Accept));
        }
        return Ok(fd);
    }
}

extend MultishotRecv {
    /// Yields the next received chunk in a buffer from `br` (empty slice on EOF).
    ///
    /// Errors: Returns [`IoError`] on socket failure or cancellation.
    @platform(linux)
    pub fn next(self: &mut MultishotRecv, ring: &mut IoRing, br: &mut BufRing) Result<RecvBuf, IoError> {
        let st = br.state;
        if st == null {
            return Err(IoError::new(IoErrorKind::InvalidInput, IoOp::Recv));
        }
        if ring.active && unsafe (*st).pbuf_active && (proactor::uring_caps() & sc_uring::CAP_MULTISHOT) != 0 {
            let mut enobufs_retries: i32 = 0;
            loop {
                if !self.armed {
                    let mut sqe = unsafe sc_uring::sc_uring_get_sqe(&mut ring.ring);
                    if sqe == null {
                        let _ = unsafe sc_uring::sc_uring_submit_and_wait(&mut ring.ring, 0, false, 0);
                        sqe = unsafe sc_uring::sc_uring_get_sqe(&mut ring.ring);
                    }
                    if sqe == null {
                        return Err(IoError::new(IoErrorKind::WouldBlock, IoOp::Recv));
                    }
                    unsafe {
                        (*sqe).opcode = sc_uring::IORING_OP_RECV;
                        (*sqe).flags = sc_uring::IOSQE_BUFFER_SELECT;
                        (*sqe).ioprio = sc_uring::IORING_RECV_MULTISHOT;
                        (*sqe).fd = self.sock_fd;
                        (*sqe).buf_index = self.bgid;
                        (*sqe).user_data = self.ud;
                    }
                    self.armed = true;
                }
                let mut cqe = unsafe Reflect::zeroed::<sc_uring::IoUringCqe>();
                if !io_ring_wait_cqe(ring, self.ud, &mut cqe) {
                    self.armed = false;
                    return Err(IoError::new(IoErrorKind::Other, IoOp::Recv));
                }
                if (cqe.flags & sc_uring::IORING_CQE_F_MORE) == 0 {
                    self.armed = false;
                }
                if cqe.res == -105 && enobufs_retries < 4 {
                    enobufs_retries = enobufs_retries + 1;
                    continue;
                }
                if cqe.res == -11 {
                    let _ = unsafe proactor::uring_poll(self.sock_fd, false, 0);
                    continue;
                }
                if cqe.res < 0 {
                    return Err(perror::code_error(-cqe.res, IoOp::Recv));
                }
                let has_buf = (cqe.flags & sc_uring::IORING_CQE_F_BUFFER) != 0;
                let bid = if has_buf {
                    (cqe.flags >> sc_uring::IORING_CQE_BUFFER_SHIFT) as u16
                } else {
                    0u16
                };
                let base = unsafe ((*st).slab + bid as usize * (*st).buf_size);
                return Ok(RecvBuf { state: st, ptr: base, len: cqe.res as usize, bid: bid, valid: has_buf });
            }
        }
        return recv_provided_fallback(self.sock_fd, st);
    }

    /// Yields the next received chunk in a buffer from `br` (empty slice on EOF).
    ///
    /// Errors: Returns [`IoError`] on socket failure or cancellation.
    @platform(!linux)
    pub fn next(self: &mut MultishotRecv, _ring: &mut IoRing, br: &mut BufRing) Result<RecvBuf, IoError> {
        let st = br.state;
        if st == null {
            return Err(IoError::new(IoErrorKind::InvalidInput, IoOp::Recv));
        }
        return recv_provided_fallback(self.sock_fd, st);
    }
}

@platform(linux)
fn io_ring_attach_pbuf(self: &mut IoRing, br: &mut BufRing, slab: *mut u8, count: u32, buf_size: usize, bgid: u16) {
    let st = br.state;
    if self.active && (proactor::uring_caps() & sc_uring::CAP_PBUF_RING) != 0 {
        let kr = unsafe sc_uring::sc_uring_setup_pbuf_ring(&mut self.ring, count, bgid);
        if kr != null {
            for i in 0u32..count {
                let base = unsafe (slab + i as usize * buf_size);
                unsafe sc_uring::sc_uring_pbuf_ring_add(
                    kr,
                    (count - 1) as u16,
                    i as u16,
                    base,
                    buf_size as u32,
                    i as u16,
                );
            }
            unsafe {
                (*st).k_ring = kr;
                (*st).ring_fd = self.ring.ring_fd;
                (*st).tail = count as u16;
                (*st).pbuf_active = true;
                sc_uring::sc_uring_pbuf_ring_advance(kr, count as u16);
            }
        }
    }
}

@platform(!linux)
fn io_ring_attach_pbuf(_self: &mut IoRing, _br: &mut BufRing, _slab: *mut u8, _count: u32, _buf_size: usize, _bgid: u16) {}

@platform(linux)
fn io_ring_drop_native(self: &mut IoRing) {
    if self.active {
        unsafe sc_uring::sc_uring_destroy(&mut self.ring);
        self.active = false;
    }
}

@platform(!linux)
fn io_ring_drop_native(_self: &mut IoRing) {}

extend IoRing as Free {
    pub fn free(self: &mut IoRing) {
        self.unregister_buffers();
        self.unregister_files();
        io_ring_drop_native(self);
    }
}
