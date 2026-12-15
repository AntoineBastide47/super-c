// High-throughput completion I/O: asynchronous files (`AsyncFile`), pipelined multi-operation batches
// (`IoBatch`), and dedicated submission/completion rings (`IoRing`) with fixed buffers, fixed files,
// kernel-managed provided buffer rings (`BufRing`/`RecvBuf`), and multishot accept/recv.
// Import with `import std::parallel::ring as ring;`.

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

// ==========================================================================================================
// Async File I/O (`AsyncFile`), Pipelined Batches (`IoBatch`), and Zero-Copy Rings (`IoRing`, `BufRing`,
// `RecvBuf`, `MultishotAccept`, `MultishotRecv`)
// ==========================================================================================================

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

/// An asynchronous file handle: uses `io_uring` on Linux, overlapped IOCP (`FILE_FLAG_OVERLAPPED`)
/// on Windows, and the blocking pool on macOS/iOS/Android/epoll so scheduler workers never block on
/// disk I/O.
@platform(!windows)
@no_const
pub struct AsyncFile {
    pub fd: i32,
    pos: u64,
}

@platform(windows)
@no_const
pub struct AsyncFile {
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

@platform(macos | ios | android | wasm)
fn async_open_impl(path: str, read: bool, write: bool, create: bool, truncate: bool) Result<AsyncFile, IoError> {
    let mut cpath = String::from_str(path);
    let flags = posix_open_flags(read, write, create, truncate);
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

@platform(windows)
fn async_open_impl(path: str, read: bool, write: bool, create: bool, truncate: bool) Result<AsyncFile, IoError> {
    let h = unsafe proactor::iocp_file_open(path, read, write, create, truncate);
    if h == sc_iocp::invalid_handle() {
        return Err(perror::last_error(IoOp::Open));
    }
    return Ok(AsyncFile { handle: h, pos: 0 });
}

extend AsyncFile {
    /// Open an existing file for asynchronous reading.
    pub fn open_read(path: str) Result<AsyncFile, IoError> {
        return async_open_impl(path, true, false, false, false);
    }

    /// Open or create a file for asynchronous writing (truncating existing contents).
    pub fn create(path: str) Result<AsyncFile, IoError> {
        return async_open_impl(path, true, true, true, true);
    }

    /// Open or create a file for asynchronous read/write without truncating.
    pub fn open_rw(path: str) Result<AsyncFile, IoError> {
        return async_open_impl(path, true, true, true, false);
    }

    /// Underlying POSIX file descriptor (`-1` on Windows).
    @platform(!windows)
    pub fn raw_fd(self: &AsyncFile) i32 {
        return self.fd;
    }

    /// Underlying POSIX file descriptor (`-1` on Windows).
    @platform(windows)
    pub fn raw_fd(self: &AsyncFile) i32 {
        return -1;
    }

    /// Positional asynchronous read at `offset` into `buf`.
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

    /// Positional asynchronous read at `offset` into `buf`.
    @platform(macos | ios | android | wasm)
    pub fn read_at(self: &AsyncFile, offset: u64, buf: []mut u8) Result<usize, IoError> {
        if self.fd < 0 {
            return Err(IoError::new(IoErrorKind::InvalidInput, IoOp::Read));
        }
        if buf.len() == 0 {
            return Ok(0);
        }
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

    /// Positional asynchronous read at `offset` into `buf`.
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
        // Plain-thread synchronous overlapped fallback (suppresses IOCP posting via hEvent | 1).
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

    /// Positional asynchronous write at `offset` from `buf`.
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

    /// Positional asynchronous write at `offset` from `buf`.
    @platform(macos | ios | android | wasm)
    pub fn write_at(self: &AsyncFile, offset: u64, buf: []u8) Result<usize, IoError> {
        if self.fd < 0 {
            return Err(IoError::new(IoErrorKind::InvalidInput, IoOp::Write));
        }
        if buf.len() == 0 {
            return Ok(0);
        }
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

    /// Positional asynchronous write at `offset` from `buf`.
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

    /// Sequential asynchronous read advancing the internal cursor.
    pub fn read(self: &mut AsyncFile, buf: []mut u8) Result<usize, IoError> {
        let n = self.read_at(self.pos, buf)?;
        self.pos = self.pos + n as u64;
        return Ok(n);
    }

    /// Sequential asynchronous write advancing the internal cursor.
    pub fn write(self: &mut AsyncFile, buf: []u8) Result<usize, IoError> {
        let n = self.write_at(self.pos, buf)?;
        self.pos = self.pos + n as u64;
        return Ok(n);
    }

    /// Write all bytes of `buf` starting at `offset`.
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

    /// Flush file data and metadata to storage asynchronously.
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

    /// Flush file data to storage asynchronously (`IORING_FSYNC_DATASYNC` on Linux).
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

    @platform(macos | ios | android | wasm)
    pub fn fsync(self: &AsyncFile) Result<Unit, IoError> {
        if self.fd < 0 {
            return Err(IoError::new(IoErrorKind::InvalidInput, IoOp::Sync));
        }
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

    @platform(macos | ios | android | wasm)
    pub fn fdatasync(self: &AsyncFile) Result<Unit, IoError> {
        return self.fsync();
    }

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

    @platform(windows)
    pub fn fdatasync(self: &AsyncFile) Result<Unit, IoError> {
        return self.fsync();
    }

    /// Return the current file size in bytes (uses `IORING_OP_STATX` on Linux `io_uring`).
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

    /// Close the file handle explicitly (`IORING_OP_CLOSE` on Linux `io_uring`).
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

    @platform(macos | ios | android | wasm)
    pub fn close(self: &mut AsyncFile) {
        if self.fd >= 0 {
            let fd = self.fd;
            self.fd = -1;
            let _ = unsafe unistd::close(fd);
        }
    }

    @platform(windows)
    pub fn close(self: &mut AsyncFile) {
        if self.handle != null && self.handle != sc_iocp::invalid_handle() {
            let h = self.handle;
            self.handle = sc_iocp::invalid_handle();
            let _ = unsafe sc_iocp::sc_iocp_close_file(h);
        }
    }
    /// Synchronous close safe to call from `Free::free` destructors (never parks a coroutine).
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

// ---- IoBatch: pipelined multi-operation submission -------------------------------------------------------

const BATCH_READ_AT: i32 = 1;
const BATCH_WRITE_AT: i32 = 2;
const BATCH_FSYNC: i32 = 3;
const BATCH_READ_FD: i32 = 4;
const BATCH_WRITE_FD: i32 = 5;

@no_const
struct BatchEntry {
    pub kind: i32,
    pub fd: i32,
    pub handle: *mut void,
    pub addr: usize,
    pub len: usize,
    pub offset: u64,
    pub flags: u32,
}

/// Pipelined I/O batch: queues multiple independent operations and submits them together in one
/// `io_uring_enter` + one coroutine park on Linux `io_uring`, with transparent portable execution on
/// other backends.
@no_const
pub struct IoBatch {
    entries: Vector<BatchEntry>,
}

extend IoBatch {
    pub fn new() IoBatch {
        return IoBatch { entries: Vector::<BatchEntry>::new() };
    }

    pub fn with_capacity(cap: usize) IoBatch {
        return IoBatch { entries: Vector::<BatchEntry>::with_capacity(cap) };
    }

    pub fn len(self: &IoBatch) usize {
        return self.entries.len();
    }

    pub fn clear(self: &mut IoBatch) {
        self.entries.clear();
    }

    /// Queue a positional read from `file` at `offset` into `buf`. The caller must keep `file` and
    /// `buf` alive until `submit_and_wait` returns.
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

    /// Queue a positional write to `file` at `offset` from `buf`.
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

    /// Queue an `fsync` (or `fdatasync` when `datasync` is true) on `file`.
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

    /// Queue a socket/stream read from `fd` into `buf`.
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

    /// Queue a socket/stream write to `fd` from `buf`.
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

    /// Submit all queued operations and wait until every one finishes. Returns one `isize` result
    /// per queued operation (bytes transferred or 0 on success, negative on error), then clears
    /// the batch for reuse.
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

// ---- IoRing: owned ring for fixed buffers, fixed files, provided buffer rings, and multishot ops ---------

@no_const
struct RegBufView {
    pub addr: usize,
    pub len: usize,
}

/// Shared state for a provided buffer ring (`IORING_REGISTER_PBUF_RING` on Linux 5.19+, portable
/// backing slab elsewhere). Heap-owned by `BufRing` so `RecvBuf` can safely return its slot on drop.
@platform(linux)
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
    pub k_ring: *mut sc_uring::IoUringBuf,
    pub ring_fd: i32,
}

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

/// A provided buffer ring registered with an `IoRing` (Linux 5.19+ `IORING_REGISTER_PBUF_RING`), or
/// a reusable buffer slab on other backends. Must outlive every `RecvBuf` borrowed from it.
@no_const
pub struct BufRing
    invariant self.state == null || Global::owns(self.state, sizeof(BufRingState), alignof(BufRingState))
{
    state: *mut BufRingState,
}

/// A received payload view handed out by `BufRing` (`recv_provided` or `MultishotRecv::next`).
/// Dropping it automatically recycles the buffer slot back to the kernel's provided buffer ring.
@no_const
pub struct RecvBuf {
    state: *mut BufRingState,
    ptr: *mut u8,
    len: usize,
    bid: u16,
    valid: bool,
}

extend RecvBuf {
    /// Bytes received in this buffer (empty on EOF).
    pub fn as_slice(self: &RecvBuf) []u8 {
        if self.len == 0 || self.ptr == null {
            return unsafe Slice::<u8> { ptr: null, len: 0 };
        }
        return unsafe Slice::<u8> { ptr: self.ptr, len: self.len };
    }

    pub fn len(self: &RecvBuf) usize {
        return self.len;
    }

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
    pub fn is_kernel_ring(self: &BufRing) bool {
        return self.state != null && unsafe (*self.state).pbuf_active;
    }

    pub fn buf_size(self: &BufRing) usize {
        return if self.state != null {
            unsafe (*self.state).buf_size
        } else {
            0
        };
    }

    pub fn count(self: &BufRing) u32 {
        return if self.state != null {
            unsafe (*self.state).count
        } else {
            0
        };
    }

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

/// Multishot accept handle: on Linux 5.19+ `io_uring`, keeps one `IORING_OP_ACCEPT`
/// (`IORING_ACCEPT_MULTISHOT`) armed across connections with zero per-accept SQE submission.
@no_const
pub struct MultishotAccept {
    listen_fd: i32,
    armed: bool,
    ud: u64,
}

/// Multishot receive handle: on Linux 5.19+ `io_uring`, keeps one `IORING_OP_RECV`
/// (`IORING_RECV_MULTISHOT | IOSQE_BUFFER_SELECT`) armed against a `BufRing`.
@no_const
pub struct MultishotRecv {
    sock_fd: i32,
    bgid: u16,
    armed: bool,
    ud: u64,
}

/// Owned completion ring for registered fixed buffers (`IORING_REGISTER_BUFFERS`), fixed files
/// (`IORING_REGISTER_FILES`), provided buffer rings (`IORING_REGISTER_PBUF_RING`), and multishot
/// accept/recv streams. Parks cooperatively on its own `ring_fd` inside coroutines without blocking
/// scheduler worker threads; provides transparent portable fallbacks on non-`io_uring` targets.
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
    /// Create a new `IoRing` with `entries` SQ capacity (rounded up by the kernel to a power of two).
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
            // Omit SINGLE_ISSUER/DEFER_TASKRUN so the owning coroutine can move across workers and
            // wait cooperatively on `ring_fd` readiness.
            if unsafe sc_uring::sc_uring_init(&mut r.ring, sz, sz * 4, 0) == 0 {
                r.active = true;
            }
        }
        return Ok(r);
    }

    @platform(!linux)
    pub fn new(_entries: u32) Result<IoRing, IoError> {
        return Ok(IoRing { reg_bufs: Vector::<RegBufView>::new(), reg_files: Vector::<i32>::new(), next_ud: 16 });
    }

    @platform(linux)
    pub fn is_native_uring(self: &IoRing) bool {
        return self.active;
    }

    @platform(!linux)
    pub fn is_native_uring(self: &IoRing) bool {
        return false;
    }

    /// Register pre-allocated buffers for zero-pin `read_fixed` / `write_fixed`. Callers must keep
    /// the backing slices alive until `unregister_buffers` or `IoRing` drop.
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

    @platform(!linux)
    pub fn register_buffers(self: &mut IoRing, bufs: [][]mut u8) Result<Unit, IoError> {
        self.reg_bufs.clear();
        for i in 0..bufs.len() {
            let b = bufs[i];
            self.reg_bufs.push(RegBufView { addr: b.ptr as usize, len: b.len() });
        }
        return Ok(Unit {});
    }

    @platform(linux)
    pub fn unregister_buffers(self: &mut IoRing) {
        if self.active && self.bufs_reg {
            let _ = unsafe sc_uring::sc_uring_unregister_buffers(&mut self.ring);
            self.bufs_reg = false;
        }
        self.reg_bufs.clear();
    }

    @platform(!linux)
    pub fn unregister_buffers(self: &mut IoRing) {
        self.reg_bufs.clear();
    }

    /// Register file descriptors for zero-lookup `IOSQE_FIXED_FILE` operations.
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

    @platform(!linux)
    pub fn register_files(self: &mut IoRing, fds: []i32) Result<Unit, IoError> {
        self.reg_files.clear();
        for i in 0..fds.len() {
            self.reg_files.push(fds[i]);
        }
        return Ok(Unit {});
    }

    /// Update one registered file table slot (`IORING_REGISTER_FILES_UPDATE`).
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

    @platform(!linux)
    pub fn update_file(self: &mut IoRing, slot: u32, fd: i32) Result<Unit, IoError> {
        if slot as usize >= self.reg_files.len() {
            return Err(IoError::new(IoErrorKind::InvalidInput, IoOp::Other));
        }
        self.reg_files[slot as usize] = fd;
        return Ok(Unit {});
    }

    @platform(linux)
    pub fn unregister_files(self: &mut IoRing) {
        if self.active && self.files_reg {
            let _ = unsafe sc_uring::sc_uring_unregister_files(&mut self.ring);
            self.files_reg = false;
        }
        self.reg_files.clear();
    }

    @platform(!linux)
    pub fn unregister_files(self: &mut IoRing) {
        self.reg_files.clear();
    }

    /// Read from `file` at `offset` into registered buffer `buf_idx` (`IORING_OP_READ_FIXED`).
    @platform(linux)
    pub fn read_fixed(self: &mut IoRing, file: &AsyncFile, buf_idx: u16, offset: u64, len: usize) Result<usize, IoError> {
        if buf_idx as usize >= self.reg_bufs.len() {
            return Err(IoError::new(IoErrorKind::InvalidInput, IoOp::Read));
        }
        let bv = *self.reg_bufs.at(buf_idx as usize);
        let want = if len < bv.len {
            len
        } else {
            bv.len
        };
        if self.active && self.bufs_reg {
            let sqe = unsafe sc_uring::sc_uring_get_sqe(&mut self.ring);
            if sqe == null {
                return Err(IoError::new(IoErrorKind::WouldBlock, IoOp::Read));
            }
            let ud = self.next_ud;
            self.next_ud = ud + 1;
            unsafe {
                (*sqe).opcode = sc_uring::IORING_OP_READ_FIXED;
                (*sqe).fd = file.fd;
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
        let s = unsafe SliceMut::<u8> { ptr: ptr::from_addr_mut::<u8>(bv.addr), len: want };
        return file.read_at(offset, s);
    }

    @platform(!linux)
    pub fn read_fixed(self: &mut IoRing, file: &AsyncFile, buf_idx: u16, offset: u64, len: usize) Result<usize, IoError> {
        if buf_idx as usize >= self.reg_bufs.len() {
            return Err(IoError::new(IoErrorKind::InvalidInput, IoOp::Read));
        }
        let bv = *self.reg_bufs.at(buf_idx as usize);
        let want = if len < bv.len {
            len
        } else {
            bv.len
        };
        let s = unsafe SliceMut::<u8> { ptr: ptr::from_addr_mut::<u8>(bv.addr), len: want };
        return file.read_at(offset, s);
    }

    /// Write to `file` at `offset` from registered buffer `buf_idx` (`IORING_OP_WRITE_FIXED`).
    @platform(linux)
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
        if self.active && self.bufs_reg {
            let sqe = unsafe sc_uring::sc_uring_get_sqe(&mut self.ring);
            if sqe == null {
                return Err(IoError::new(IoErrorKind::WouldBlock, IoOp::Write));
            }
            let ud = self.next_ud;
            self.next_ud = ud + 1;
            unsafe {
                (*sqe).opcode = sc_uring::IORING_OP_WRITE_FIXED;
                (*sqe).fd = file.fd;
                (*sqe).addr = bv.addr as u64;
                (*sqe).len = want as u32;
                (*sqe).off = offset;
                (*sqe).buf_index = buf_idx;
                (*sqe).user_data = ud;
            }
            let mut cqe = unsafe Reflect::zeroed::<sc_uring::IoUringCqe>();
            if !io_ring_wait_cqe(self, ud, &mut cqe) {
                return Err(IoError::new(IoErrorKind::Other, IoOp::Write));
            }
            if cqe.res < 0 {
                return Err(perror::code_error(-cqe.res, IoOp::Write));
            }
            return Ok(cqe.res as usize);
        }
        let s = unsafe Slice::<u8> { ptr: ptr::from_addr_mut::<u8>(bv.addr), len: want };
        return file.write_at(offset, s);
    }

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

    /// Read from registered file `file_slot` into registered buffer `buf_idx` (`IORING_OP_READ_FIXED`
    /// + `IOSQE_FIXED_FILE` on Linux: zero fd-table lookup and zero per-op page pinning).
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
        let fd = *self.reg_files.at(file_slot as usize);
        let n = unsafe pread(fd, ptr::from_addr_mut::<void>(bv.addr), want, offset as i64);
        if n < 0 {
            return Err(perror::last_error(IoOp::Read));
        }
        return Ok(n as usize);
    }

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

    @platform(macos | ios | android | wasm)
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
        let fd = *self.reg_files.at(file_slot as usize);
        let n = unsafe pread(fd, ptr::from_addr_mut::<void>(bv.addr), want, offset as i64);
        if n < 0 {
            return Err(perror::last_error(IoOp::Read));
        }
        return Ok(n as usize);
    }

    /// Allocate and register a provided buffer ring (`count` must be a power of two, >= 2).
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

    /// Receive from socket `fd` selecting a buffer from `br` (`IOSQE_BUFFER_SELECT` on Linux 5.19+).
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

    @platform(!linux)
    pub fn recv_provided(self: &mut IoRing, fd: i32, br: &mut BufRing) Result<RecvBuf, IoError> {
        let st = br.state;
        if st == null {
            return Err(IoError::new(IoErrorKind::InvalidInput, IoOp::Recv));
        }
        return recv_provided_fallback(fd, st);
    }

    /// Create a multishot accept stream on `listen_fd`.
    pub fn accept_multishot(self: &mut IoRing, listen_fd: i32) MultishotAccept {
        let ud = self.next_ud;
        self.next_ud = ud + 1;
        return MultishotAccept { listen_fd: listen_fd, armed: false, ud: ud };
    }

    /// Create a multishot receive stream on `sock_fd` backed by `br`.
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
    /// Yield the next accepted non-blocking client descriptor. On Linux 5.19+ `io_uring`, reuses a
    /// single armed `IORING_ACCEPT_MULTISHOT` SQE across connections.
    @platform(linux)
    pub fn next(self: &mut MultishotAccept, ring: &mut IoRing) Result<i32, IoError> {
        if ring.active && (proactor::uring_caps() & sc_uring::CAP_MULTISHOT) != 0 {
            loop {
                if !self.armed {
                    let sqe = unsafe sc_uring::sc_uring_get_sqe(&mut ring.ring);
                    if sqe == null {
                        let _ = unsafe sc_uring::sc_uring_submit_and_wait(&mut ring.ring, 0, false, 0);
                        let sqe2 = unsafe sc_uring::sc_uring_get_sqe(&mut ring.ring);
                        if sqe2 == null {
                            return Err(IoError::new(IoErrorKind::WouldBlock, IoOp::Accept));
                        }
                        unsafe {
                            (*sqe2).opcode = sc_uring::IORING_OP_ACCEPT;
                            (*sqe2).ioprio = sc_uring::IORING_ACCEPT_MULTISHOT;
                            (*sqe2).fd = self.listen_fd;
                            (*sqe2).op_flags = sc_uring::SOCK_NONBLOCK | sc_uring::SOCK_CLOEXEC;
                            (*sqe2).user_data = self.ud;
                        }
                    } else {
                        unsafe {
                            (*sqe).opcode = sc_uring::IORING_OP_ACCEPT;
                            (*sqe).ioprio = sc_uring::IORING_ACCEPT_MULTISHOT;
                            (*sqe).fd = self.listen_fd;
                            (*sqe).op_flags = sc_uring::SOCK_NONBLOCK | sc_uring::SOCK_CLOEXEC;
                            (*sqe).user_data = self.ud;
                        }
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
    /// Yield the next received chunk in a buffer from `br` (empty slice on EOF). On Linux 5.19+
    /// `io_uring`, keeps a single `IORING_RECV_MULTISHOT | IOSQE_BUFFER_SELECT` SQE armed.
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
                    // -ENOBUFS: provided buffer ring temporarily drained during a kernel burst;
                    // previous RecvBuf drops have recycled slots, so re-arm and continue.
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
    if st == null {
        return;
    }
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
