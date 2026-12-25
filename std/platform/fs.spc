// Filesystem handles, metadata, directory iteration, symlinks, file locks, and path operations
// across POSIX (`libc`), Windows (Win32 UTF-16 API), and WASI (`std::rt::libc`).
// All operations return `Result<_, IoError>` and retry `EINTR`; WASI lacks permission bits and locks.

import errno;
import fcntl;
import sc_io;
import stdio;
import stdlib;
import string as cstring;
import unistd;
import std::platform::clock;
import std::platform::error;
import std::platform::path;

@platform(macos | ios)
type mode_t = u16;
@platform(linux | android | wasm)
type mode_t = u32;

@platform(!windows)
extern "C" "time.h" {
    struct timespec {
        pub tv_sec: i64,
        pub tv_nsec: stdlib::c_long,
    }
}

@platform(macos | ios)
extern "C" "sys/stat.h" {
    struct stat {
        pub st_dev: i32,
        pub st_mode: u16,
        pub st_nlink: u16,
        pub st_ino: u64,
        pub st_uid: u32,
        pub st_gid: u32,
        pub st_rdev: i32,
        pub st_atime: i64,
        pub st_atimensec: stdlib::c_long,
        pub st_mtime: i64,
        pub st_mtimensec: stdlib::c_long,
        pub st_ctime: i64,
        pub st_ctimensec: stdlib::c_long,
        pub st_birthtime: i64,
        pub st_birthtimensec: stdlib::c_long,
        pub st_size: i64,
        pub st_blocks: i64,
        pub st_blksize: i32,
        pub st_flags: u32,
        pub st_gen: u32,
        pub st_lspare: i32,
        pub st_qspare: [i64; 2],
    }
}
@platform(linux)
@arch(x86_64)
extern "C" "sys/stat.h" {
    struct stat {
        pub st_dev: u64,
        pub st_ino: u64,
        pub st_nlink: u64,
        pub st_mode: u32,
        pub st_uid: u32,
        pub st_gid: u32,
        @import("__pad0")
        pub pad0: i32,
        pub st_rdev: u64,
        pub st_size: i64,
        pub st_blksize: i64,
        pub st_blocks: i64,
        pub st_atim: timespec,
        pub st_mtim: timespec,
        pub st_ctim: timespec,
        @import("__glibc_reserved")
        pub reserved: [i64; 3],
    }
}
@platform(android)
@arch(x86_64)
extern "C" "sys/stat.h" {
    struct stat {
        pub st_dev: u64,
        pub st_ino: u64,
        pub st_nlink: u64,
        pub st_mode: u32,
        pub st_uid: u32,
        pub st_gid: u32,
        @import("__pad0")
        pub pad0: u32,
        pub st_rdev: u64,
        pub st_size: i64,
        pub st_blksize: i64,
        pub st_blocks: i64,
        pub st_atim: timespec,
        pub st_mtim: timespec,
        pub st_ctim: timespec,
        @import("__pad3")
        pub pad3: [i64; 3],
    }
}
@platform(linux)
@arch(aarch64)
extern "C" "sys/stat.h" {
    struct stat {
        pub st_dev: u64,
        pub st_ino: u64,
        pub st_mode: u32,
        pub st_nlink: u32,
        pub st_uid: u32,
        pub st_gid: u32,
        pub st_rdev: u64,
        @import("__pad1")
        pub pad1: u64,
        pub st_size: i64,
        pub st_blksize: i32,
        @import("__pad2")
        pub pad2: i32,
        pub st_blocks: i64,
        pub st_atim: timespec,
        pub st_mtim: timespec,
        pub st_ctim: timespec,
        @import("__glibc_reserved")
        pub reserved: [i32; 2],
    }
}
@platform(android)
@arch(aarch64)
extern "C" "sys/stat.h" {
    struct stat {
        pub st_dev: u64,
        pub st_ino: u64,
        pub st_mode: u32,
        pub st_nlink: u32,
        pub st_uid: u32,
        pub st_gid: u32,
        pub st_rdev: u64,
        @import("__pad1")
        pub pad1: u64,
        pub st_size: i64,
        pub st_blksize: i32,
        @import("__pad2")
        pub pad2: i32,
        pub st_blocks: i64,
        pub st_atim: timespec,
        pub st_mtim: timespec,
        pub st_ctim: timespec,
        @import("__unused4")
        pub unused4: u32,
        @import("__unused5")
        pub unused5: u32,
    }
}
@platform(wasm)
extern "C" "sys/stat.h" {
    struct stat {
        pub st_dev: u64,
        pub st_ino: u64,
        pub st_nlink: u64,
        pub st_mode: u32,
        pub st_uid: u32,
        pub st_gid: u32,
        @import("__pad0")
        pub pad0: u32,
        pub st_rdev: u64,
        pub st_size: i64,
        pub st_blksize: stdlib::c_long,
        pub st_blocks: i64,
        pub st_atim: timespec,
        pub st_mtim: timespec,
        pub st_ctim: timespec,
        @import("__reserved")
        pub reserved: [i64; 3],
    }
}

@platform(!windows)
extern "C" "sys/stat.h" {
    @import("stat")
    fn c_stat(path: *const char, buf: *mut stat) i32;
    @import("lstat")
    fn c_lstat(path: *const char, buf: *mut stat) i32;
    fn fstat(fd: i32, buf: *mut stat) i32;
    @import("mkdir")
    fn c_mkdir(path: *const char, mode: mode_t) i32;
    fn utimensat(dirfd: i32, path: *const char, times: *const timespec, flags: i32) i32;
    const S_IFMT: u32;
    const S_IFDIR: u32;
    const S_IFREG: u32;
    const S_IFLNK: u32;
    const UTIME_NOW: stdlib::c_long;
    const UTIME_OMIT: stdlib::c_long;
}

@platform(macos | ios | linux | android)
extern "C" "sys/stat.h" {
    @import("chmod")
    fn c_chmod(path: *const char, mode: mode_t) i32;
}

@platform(!windows)
extern "C" "unistd.h" {
    @import("readlink")
    fn c_readlink(path: *const char, buf: *mut char, size: usize) isize;
    @import("rmdir")
    fn c_rmdir(path: *const char) i32;
    @import("unlink")
    fn c_unlink(path: *const char) i32;
    @import("link")
    fn c_link(from: *const char, to: *const char) i32;
    @import("symlink")
    fn c_symlink(target: *const char, link: *const char) i32;
    fn lseek(fd: i32, offset: i64, whence: i32) i64;
    const SEEK_CUR: i32;
    const SEEK_END: i32;
}

@platform(!windows)
extern "C" "stdlib.h" {
    @import("realpath")
    fn c_realpath(path: *const char, resolved: *mut char) *mut char;
    @import("getenv")
    fn c_getenv(name: *const char) *const char;
}

@platform(!windows)
extern "C" "fcntl.h" {
    const AT_FDCWD: i32;
}

@platform(macos | ios)
const D_NAME_LEN: usize = 1024;
@platform(linux | android)
const D_NAME_LEN: usize = 256;
@platform(wasm)
const D_NAME_LEN: usize = 0;
@platform(macos | ios)
extern "C" "dirent.h" {
    struct dirent {
        pub d_ino: u64,
        pub d_seekoff: u64,
        pub d_reclen: u16,
        pub d_namlen: u16,
        pub d_type: u8,
        pub d_name: [char; D_NAME_LEN],
    }
}
@platform(linux | android)
extern "C" "dirent.h" {
    struct dirent {
        pub d_ino: u64,
        pub d_off: i64,
        pub d_reclen: u16,
        pub d_type: u8,
        pub d_name: [char; D_NAME_LEN],
    }
}
@platform(macos | ios | linux | android)
const DT_DIR: u8 = 4;
@platform(macos | ios | linux | android)
const DT_REG: u8 = 8;
@platform(macos | ios | linux | android)
const DT_LNK: u8 = 10;
@platform(wasm)
extern "C" "dirent.h" {
    struct dirent {
        pub d_ino: u64,
        pub d_type: u8,
        pub d_name: [char; D_NAME_LEN],
    }
    const DT_DIR: u8 = 3;
    const DT_REG: u8 = 4;
    const DT_LNK: u8 = 7;
}
@platform(!windows)
extern "C" "dirent.h" {
    type DIR;
    fn opendir(path: *const char) *mut DIR;
    fn readdir(dir: *mut DIR) *mut dirent;
    fn closedir(dir: *mut DIR) i32;
}
@platform(!windows)
const DT_UNKNOWN: u8 = 0;

@platform(macos | ios)
extern "C" "fcntl.h" {
    struct flock {
        pub l_start: i64,
        pub l_len: i64,
        pub l_pid: i32,
        pub l_type: i16,
        pub l_whence: i16,
    }
}
@platform(linux | android)
extern "C" "fcntl.h" {
    struct flock {
        pub l_type: i16,
        pub l_whence: i16,
        pub l_start: i64,
        pub l_len: i64,
        pub l_pid: i32,
    }
}
@platform(macos | ios | linux | android)
extern "C" "fcntl.h" {
    const F_SETLK: i32;
    const F_WRLCK: i32;
    const F_UNLCK: i32;
}

@platform(windows)
extern "C" "windows.h" {
    @import("FILETIME")
    struct FILETIME {
        pub dwLowDateTime: u32,
        pub dwHighDateTime: u32,
    }
    @import("BY_HANDLE_FILE_INFORMATION")
    struct BY_HANDLE_FILE_INFORMATION {
        pub dwFileAttributes: u32,
        pub ftCreationTime: FILETIME,
        pub ftLastAccessTime: FILETIME,
        pub ftLastWriteTime: FILETIME,
        pub dwVolumeSerialNumber: u32,
        pub nFileSizeHigh: u32,
        pub nFileSizeLow: u32,
        pub nNumberOfLinks: u32,
        pub nFileIndexHigh: u32,
        pub nFileIndexLow: u32,
    }
    @import("FILE_ATTRIBUTE_TAG_INFO")
    struct FILE_ATTRIBUTE_TAG_INFO {
        pub FileAttributes: u32,
        pub ReparseTag: u32,
    }
    @import("WIN32_FIND_DATAW")
    struct WIN32_FIND_DATAW {
        pub dwFileAttributes: u32,
        pub ftCreationTime: FILETIME,
        pub ftLastAccessTime: FILETIME,
        pub ftLastWriteTime: FILETIME,
        pub nFileSizeHigh: u32,
        pub nFileSizeLow: u32,
        pub dwReserved0: u32,
        pub dwReserved1: u32,
        pub cFileName: [u16; 260],
        pub cAlternateFileName: [u16; 14],
    }
    @import("OVERLAPPED")
    struct OVERLAPPED {
        pub Internal: usize,
        pub InternalHigh: usize,
        pub Offset: u32,
        pub OffsetHigh: u32,
        pub hEvent: *mut void,
    }
    @import("LARGE_INTEGER")
    union LARGE_INTEGER {
        @import("QuadPart")
        pub quad: i64,
    }

    fn CreateFileW(
        path: *const u16,
        access: u32,
        share: u32,
        security: *mut void,
        disposition: u32,
        flags: u32,
        template: *mut void,
    ) *mut void;
    @trusted
    fn ReadFile(h: *mut void, buf: *mut void, n: u32, done: *mut void, ov: *mut OVERLAPPED) i32
        ensures |r| r == 0 || unsafe *(done as *mut u32) <= n;
    fn WriteFile(h: *mut void, buf: *const void, n: u32, done: *mut void, ov: *mut OVERLAPPED) i32;
    fn SetFilePointerEx(h: *mut void, distance: LARGE_INTEGER, pos: *mut LARGE_INTEGER, method: u32) i32;
    fn FlushFileBuffers(h: *mut void) i32;
    fn GetFileInformationByHandle(h: *mut void, info: *mut BY_HANDLE_FILE_INFORMATION) i32;
    fn GetFileInformationByHandleEx(h: *mut void, class: i32, info: *mut void, size: u32) i32;
    fn CloseHandle(h: *mut void) i32;
    fn CreateDirectoryW(path: *const u16, security: *mut void) i32;
    fn RemoveDirectoryW(path: *const u16) i32;
    fn DeleteFileW(path: *const u16) i32;
    fn MoveFileExW(from: *const u16, to: *const u16, flags: u32) i32;
    fn CreateHardLinkW(link: *const u16, existing: *const u16, security: *mut void) i32;
    fn CreateSymbolicLinkW(link: *const u16, target: *const u16, flags: u32) u8;
    fn GetFileAttributesW(path: *const u16) u32;
    fn SetFileAttributesW(path: *const u16, attributes: u32) i32;
    fn GetFinalPathNameByHandleW(h: *mut void, buf: *mut u16, size: u32, flags: u32) u32;
    fn GetLongPathNameW(short: *const u16, long: *mut u16, size: u32) u32;
    fn SetFileTime(h: *mut void, created: *const FILETIME, accessed: *const FILETIME, written: *const FILETIME) i32;
    fn GetSystemTimeAsFileTime(ft: *mut FILETIME);
    fn LockFileEx(h: *mut void, flags: u32, reserved: u32, low: u32, high: u32, ov: *mut OVERLAPPED) i32;
    fn UnlockFileEx(h: *mut void, reserved: u32, low: u32, high: u32, ov: *mut OVERLAPPED) i32;
    fn FindFirstFileW(path: *const u16, data: *mut WIN32_FIND_DATAW) *mut void;
    fn FindNextFileW(h: *mut void, data: *mut WIN32_FIND_DATAW) i32;
    fn FindClose(h: *mut void) i32;
    fn DeviceIoControl(
        h: *mut void,
        code: u32,
        inbuf: *mut void,
        insize: u32,
        outbuf: *mut void,
        outsize: u32,
        returned: *mut void,
        ov: *mut OVERLAPPED,
    ) i32;
    fn GetTempPathW(size: u32, buf: *mut u16) u32;
    fn GetFileType(h: *mut void) u32;
    fn PeekNamedPipe(h: *mut void, buf: *mut void, size: u32, read: *mut void, avail: *mut void, left: *mut void) i32;
    fn WaitForSingleObject(h: *mut void, ms: u32) u32;
    fn GetStdHandle(which: u32) *mut void;
    fn GetLastError() u32;

    const INVALID_HANDLE_VALUE: *mut void;
    const INVALID_FILE_ATTRIBUTES: u32 = 0xFFFFFFFF;
    const FILE_ATTRIBUTE_READONLY: u32 = 0x1;
    const FILE_ATTRIBUTE_DIRECTORY: u32 = 0x10;
    const FILE_ATTRIBUTE_REPARSE_POINT: u32 = 0x400;
    const FILE_FLAG_BACKUP_SEMANTICS: u32 = 0x02000000;
    const FILE_FLAG_OPEN_REPARSE_POINT: u32 = 0x00200000;
    const FILE_SHARE_READ: u32 = 1;
    const FILE_SHARE_WRITE: u32 = 2;
    const FILE_SHARE_DELETE: u32 = 4;
    const GENERIC_READ: u32 = 0x80000000;
    const GENERIC_WRITE: u32 = 0x40000000;
    const FILE_APPEND_DATA: u32 = 4;
    const FILE_WRITE_ATTRIBUTES: u32 = 0x100;
    const SYNCHRONIZE: u32 = 0x00100000;
    const CREATE_NEW: u32 = 1;
    const CREATE_ALWAYS: u32 = 2;
    const OPEN_EXISTING: u32 = 3;
    const OPEN_ALWAYS: u32 = 4;
    const TRUNCATE_EXISTING: u32 = 5;
    const FILE_BEGIN: u32 = 0;
    const FILE_CURRENT: u32 = 1;
    const FILE_END: u32 = 2;
    const MOVEFILE_REPLACE_EXISTING: u32 = 1;
    const SYMBOLIC_LINK_FLAG_DIRECTORY: u32 = 1;
    const SYMBOLIC_LINK_FLAG_ALLOW_UNPRIVILEGED_CREATE: u32 = 2;
    const LOCKFILE_FAIL_IMMEDIATELY: u32 = 1;
    const LOCKFILE_EXCLUSIVE_LOCK: u32 = 2;
    const FILE_TYPE_PIPE: u32 = 3;
    const WAIT_OBJECT_0: u32 = 0;
    const STD_INPUT_HANDLE: u32 = 0xFFFFFFF6;
    const STD_OUTPUT_HANDLE: u32 = 0xFFFFFFF5;
    const STD_ERROR_HANDLE: u32 = 0xFFFFFFF4;
    const ERROR_FILE_NOT_FOUND: u32 = 2;
    const ERROR_ACCESS_DENIED: u32 = 5;
    const ERROR_HANDLE_EOF: u32 = 38;
    const ERROR_BROKEN_PIPE: u32 = 109;
    const ERROR_NO_MORE_FILES: u32 = 18;
    const ERROR_LOCK_VIOLATION: u32 = 33;
    const IO_REPARSE_TAG_MOUNT_POINT: u32 = 0xA0000003;
    const IO_REPARSE_TAG_SYMLINK: u32 = 0xA000000C;
    const FSCTL_GET_REPARSE_POINT: u32 = 0x000900A8;
}

@platform(windows)
const FILE_ATTRIBUTE_TAG_INFO_CLASS: i32 = 9;

/// Native OS file handle (`i32` file descriptor on POSIX and WASI).
@platform(!windows)
pub type RawHandle = i32;
/// Native OS file handle (Win32 `HANDLE` on Windows).
@platform(windows)
pub type RawHandle = *mut void;

/// Options controlling how [`open`] opens or creates a file (all flags default to `false`/`0`).
pub struct OpenOptions {
    /// Open the file for reading.
    pub read: bool,
    /// Open the file for writing.
    pub write: bool,
    /// Append every write atomically to the end of the file.
    pub append: bool,
    /// Truncate an existing file to zero length on open.
    pub truncate: bool,
    /// Create the file if it does not already exist.
    pub create: bool,
    /// Create a new file, failing with `AlreadyExists` if the path exists.
    pub create_new: bool,
    /// POSIX permission mode before umask (`0` defaults to `0o666`; ignored on Windows and WASI).
    pub mode: u32,
}

/// Owned open file, directory, or pipe handle (`O_CLOEXEC` / non-inheritable).
///
/// Ownership: Closes the handle and releases any held file lock on drop.
@no_const
pub struct File {
    raw: RawHandle,
}

/// Origin offset for [`File::seek`].
pub enum SeekFrom {
    /// Byte offset forward from the start of the file.
    Start(u64),
    /// Signed byte offset relative to the current cursor position.
    Current(i64),
    /// Signed byte offset relative to the end of the file.
    End(i64),
}

/// Category of a filesystem entry returned in [`Metadata`] and [`DirEntry`].
@derive(Eq, Format)
pub enum FileKind {
    /// Regular file.
    File,
    /// Directory.
    Dir,
    /// Symbolic link.
    Symlink,
    /// Windows directory symbolic link or junction (removed via [`rmdir`] without touching target).
    DirSymlink,
    /// Special entry (FIFO, socket, device node, or unknown type).
    Other,
}

/// File metadata returned by [`stat`], [`lstat`], and [`File::metadata`].
pub struct Metadata {
    /// Filesystem entry category.
    pub kind: FileKind,
    /// Logical file size in bytes.
    pub size: u64,
    /// POSIX permission bits (`0o7777` mask; `0o444` read-only or `0o666` writable on Windows).
    pub permissions: u32,
    /// Last modification time in nanoseconds since the Unix epoch (UTC).
    pub modified_ns: i64,
    /// Last access time in nanoseconds since the Unix epoch (UTC).
    pub accessed_ns: i64,
    /// Creation time in nanoseconds since the Unix epoch, or `None` when unsupported (Linux/WASI).
    pub created_ns: Option<i64>,
    /// Device or volume identifier paired with `ino` to test file identity.
    pub dev: u64,
    /// Inode or file-index identifier paired with `dev` to test file identity.
    pub ino: u64,
    /// Hard-link count referencing this file.
    pub links: u64,
}

/// Timestamp specification passed to [`set_times`].
@derive(Eq)
pub enum FileTime {
    /// Set timestamp to the current system time.
    Now,
    /// Leave the existing timestamp unchanged.
    Keep,
    /// Set timestamp to exact nanoseconds since the Unix epoch (UTC).
    At(i64),
}

/// Standard process stream selector for [`std_handle`].
@derive(Eq)
pub enum StdStream {
    /// Standard input (`stdin`).
    Input,
    /// Standard output (`stdout`).
    Output,
    /// Standard error (`stderr`).
    Error,
}

/// Open directory listing iterator yielding entries excluding `.` and `..`.
///
/// Ownership: Closes the directory handle on drop.
@no_const
pub struct ReadDir {
    state: DirState,
}

// POSIX directory stream wrapper holding the `opendir` handle (null once closed).
@platform(!windows)
struct DirState {
    pub dir: *mut DIR,
}
// Win32 directory search wrapper holding `FindFirstFileW` state and the UTF-8 decoded current name.
@platform(windows)
struct DirState {
    pub find: *mut void, // `FindFirstFileW` handle (`INVALID_HANDLE_VALUE` when exhausted/closed)
    pub data: WIN32_FIND_DATAW, // buffered Win32 entry returned by `FindFirstFileW` / `FindNextFileW`
    pub pending: bool, // true before the first entry from `FindFirstFileW` has been yielded
    pub name: String, // UTF-8 scratch buffer borrowed by `DirEntry.name` until the next `next()` call
}

/// Borrowed directory entry returned by [`ReadDir::next`], valid until the next iteration.
pub struct DirEntry<'a> {
    /// Entry filename relative to the listed directory.
    pub name: str<'a>,
    /// Entry type when provided by the directory stream, or `None` (caller may call [`lstat`]).
    pub kind: Option<FileKind>,
}

/// Opens or creates `path` according to `opts` with close-on-exec / non-inheritable handle.
///
/// Errors: Returns [`IoError`] on invalid path, permissions, or OS open failure.
@platform(!windows)
pub fn open(path: str, opts: OpenOptions) Result<File, IoError> {
    let np = path::native(path, IoOp::Open)?;
    let mut flags = if opts.read && (opts.write || opts.append) {
        fcntl::O_RDWR
    } else if opts.write || opts.append {
        fcntl::O_WRONLY
    } else {
        fcntl::O_RDONLY
    };
    if opts.append {
        flags = flags | fcntl::O_APPEND;
    }
    if opts.truncate {
        flags = flags | fcntl::O_TRUNC;
    }
    if opts.create_new {
        flags = flags | fcntl::O_CREAT | fcntl::O_EXCL;
    } else if opts.create {
        flags = flags | fcntl::O_CREAT;
    }
    let mode = if opts.mode == 0 {
        0o666
    } else {
        opts.mode
    };
    loop {
        let fd = unsafe fcntl::open(np.ptr(), flags | fcntl::O_CLOEXEC, mode);
        if fd >= 0 {
            return Ok(File::adopt(fd));
        }
        if !error::interrupted() {
            return fail::<File>(IoOp::Open);
        }
    }
}
/// Opens or creates `path` according to `opts` via Win32 `CreateFileW`.
///
/// Errors: Returns [`IoError`] on invalid path, permissions, or OS open failure.
@platform(windows)
pub fn open(path: str, opts: OpenOptions) Result<File, IoError> {
    let np = path::native(path, IoOp::Open)?;
    let mut access: u32 = 0;
    if opts.read {
        access = access | GENERIC_READ;
    }
    if opts.append {
        access = access | FILE_APPEND_DATA | FILE_WRITE_ATTRIBUTES | SYNCHRONIZE;
    } else if opts.write {
        access = access | GENERIC_WRITE;
    }
    let disposition = if opts.create_new {
        CREATE_NEW
    } else if opts.create && opts.truncate {
        CREATE_ALWAYS
    } else if opts.create {
        OPEN_ALWAYS
    } else if opts.truncate {
        TRUNCATE_EXISTING
    } else {
        OPEN_EXISTING
    };
    let h = unsafe CreateFileW(np.ptr(), access, SHARE_ALL, null, disposition, FILE_FLAG_BACKUP_SEMANTICS, null);
    if h == INVALID_HANDLE_VALUE {
        return fail::<File>(IoOp::Open);
    }
    return Ok(File::adopt(h));
}

@platform(windows)
const SHARE_ALL: u32 = FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE;

/// Returns the process-owned native handle for standard stream `s`.
///
/// If wrapped via [`File::from_raw`], callers must release it with [`File::into_raw`] rather
/// than closing the standard descriptor.
@platform(!windows)
pub const fn std_handle(s: StdStream) Result<RawHandle, IoError> {
    return Ok(
        switch s {
            Input => 0,
            Output => 1,
            Error => 2,
        },
    );
}
/// Returns the process-owned Win32 handle for standard stream `s`, or `NotFound` if detached.
@platform(windows)
pub fn std_handle(s: StdStream) Result<RawHandle, IoError> {
    let which = switch s {
        Input => STD_INPUT_HANDLE,
        Output => STD_OUTPUT_HANDLE,
        Error => STD_ERROR_HANDLE,
    };
    let h = unsafe GetStdHandle(which);
    if h == INVALID_HANDLE_VALUE {
        return fail::<RawHandle>(IoOp::Open);
    }
    if h == null {
        return Err(IoError::new(IoErrorKind::NotFound, IoOp::Open));
    }
    return Ok(h);
}

/// Returns [`Metadata`] for `path`, following symbolic links.
///
/// Errors: Returns [`IoError`] if `path` does not exist or cannot be inspected.
@platform(!windows)
pub fn stat(path: str) Result<Metadata, IoError> {
    let np = path::native(path, IoOp::Stat)?;
    let mut st = unsafe zeroed::<stat>();
    if unsafe c_stat(np.ptr(), &mut st) != 0 {
        return fail::<Metadata>(IoOp::Stat);
    }
    return Ok(metadata_of(&st));
}
/// Returns [`Metadata`] for `path`, following symbolic links.
///
/// Errors: Returns [`IoError`] if `path` does not exist or cannot be inspected.
@platform(windows)
pub fn stat(path: str) Result<Metadata, IoError> {
    return stat_windows(path, false);
}

/// Returns [`Metadata`] for `path` without following a final symbolic link.
///
/// Errors: Returns [`IoError`] if `path` does not exist or cannot be inspected.
@platform(!windows)
pub fn lstat(path: str) Result<Metadata, IoError> {
    let np = path::native(path, IoOp::Stat)?;
    let mut st = unsafe zeroed::<stat>();
    if unsafe c_lstat(np.ptr(), &mut st) != 0 {
        return fail::<Metadata>(IoOp::Stat);
    }
    return Ok(metadata_of(&st));
}
/// Returns [`Metadata`] for `path` without following a final symbolic link or junction.
///
/// Errors: Returns [`IoError`] if `path` does not exist or cannot be inspected.
@platform(windows)
pub fn lstat(path: str) Result<Metadata, IoError> {
    return stat_windows(path, true);
}

@platform(windows)
fn stat_windows(path: str, link: bool) Result<Metadata, IoError> {
    let np = path::native(path, IoOp::Stat)?;
    let mut flags = FILE_FLAG_BACKUP_SEMANTICS;
    if link {
        flags = flags | FILE_FLAG_OPEN_REPARSE_POINT;
    }
    let h = unsafe CreateFileW(np.ptr(), 0, SHARE_ALL, null, OPEN_EXISTING, flags, null);
    if h == INVALID_HANDLE_VALUE {
        return fail::<Metadata>(IoOp::Stat);
    }
    let f = File::adopt(h);
    return f.metadata();
}

@platform(!windows)
const fn metadata_of(st: &stat) Metadata {
    let mode: u32 = st.st_mode;
    let fmt = mode & S_IFMT;
    let kind = if fmt == S_IFREG {
        FileKind::File
    } else if fmt == S_IFDIR {
        FileKind::Dir
    } else if fmt == S_IFLNK {
        FileKind::Symlink
    } else {
        FileKind::Other
    };
    let (m, a, c) = times_of(st);
    let dev: u64 = (st.st_dev as i64) as u64;
    let links: u64 = st.st_nlink;
    return Metadata {
        kind: kind,
        size: st.st_size as u64,
        permissions: mode & 0o7777,
        modified_ns: m,
        accessed_ns: a,
        created_ns: c,
        dev: dev,
        ino: st.st_ino,
        links: links,
    };
}

@platform(macos | ios)
const fn times_of(st: &stat) (i64, i64, Option<i64>) {
    return (
        ns_of(st.st_mtime, st.st_mtimensec as i64),
        ns_of(st.st_atime, st.st_atimensec as i64),
        Option::<i64>::Some(ns_of(st.st_birthtime, st.st_birthtimensec as i64))
    );
}
@platform(linux | android | wasm)
fn times_of(st: &stat) (i64, i64, Option<i64>) {
    return (
        ns_of(st.st_mtim.tv_sec, st.st_mtim.tv_nsec as i64),
        ns_of(st.st_atim.tv_sec, st.st_atim.tv_nsec as i64),
        Option::<i64>::None
    );
}

@platform(!windows)
const fn ns_of(s: i64, ns: i64) i64 {
    return s * 1000000000 + ns;
}

@platform(windows)
fn ft_ns(ft: FILETIME) i64 {
    return clock::filetime_unix_ns(ft.dwHighDateTime as u64 << 32 | ft.dwLowDateTime as u64);
}

@platform(windows)
fn kind_of_attributes(attributes: u32, tag: u32) FileKind {
    let dir = (attributes & FILE_ATTRIBUTE_DIRECTORY) != 0;
    if (attributes & FILE_ATTRIBUTE_REPARSE_POINT) != 0 && (tag == IO_REPARSE_TAG_SYMLINK || tag == IO_REPARSE_TAG_MOUNT_POINT) {
        if dir {
            return DirSymlink;
        }
        return Symlink;
    }
    if dir {
        return Dir;
    }
    return File;
}

/// Opens directory `path` for entry iteration via [`ReadDir`].
///
/// Errors: Returns [`IoError`] if `path` is missing, not a directory, or unreadable.
@platform(!windows)
pub fn read_dir(path: str) Result<ReadDir, IoError> {
    let np = path::native(path, IoOp::ReadDir)?;
    let d = unsafe opendir(np.ptr());
    if d == null {
        return fail::<ReadDir>(IoOp::ReadDir);
    }
    return Ok(ReadDir::adopt(DirState { dir: d }));
}
/// Opens directory `path` for entry iteration via [`ReadDir`].
///
/// Errors: Returns [`IoError`] if `path` is missing, not a directory, or unreadable.
@platform(windows)
pub fn read_dir(path: str) Result<ReadDir, IoError> {
    let mut pattern = String::with_capacity(path.len() + 2);
    pattern.push_str(path);
    if pattern.len() == 0 || !path::is_separator(pattern.byte(pattern.len() - 1)) {
        pattern.push_byte(b'\\');
    }
    pattern.push_byte(b'*');
    let np = path::native(&pattern, IoOp::ReadDir)?;
    let mut st = DirState {
        find: INVALID_HANDLE_VALUE,
        data: unsafe zeroed::<WIN32_FIND_DATAW>(),
        pending: false,
        name: String::new(),
    };
    st.find = unsafe FindFirstFileW(np.ptr(), &mut st.data);
    if st.find == INVALID_HANDLE_VALUE {
        if unsafe GetLastError() != ERROR_FILE_NOT_FOUND {
            return fail::<ReadDir>(IoOp::ReadDir);
        }
    } else {
        st.pending = true;
    }
    return Ok(ReadDir::adopt(st));
}

/// Creates directory `path` (mode `0o775` before umask on POSIX).
///
/// Errors: Returns `AlreadyExists` if any entry already exists at `path`.
@platform(!windows)
pub fn mkdir(path: str) Result<Unit, IoError> {
    let np = path::native(path, IoOp::CreateDir)?;
    if unsafe c_mkdir(np.ptr(), 0o775) != 0 {
        return fail::<Unit>(IoOp::CreateDir);
    }
    return done();
}
/// Creates directory `path`.
///
/// Errors: Returns `AlreadyExists` if any entry already exists at `path`.
@platform(windows)
pub fn mkdir(path: str) Result<Unit, IoError> {
    let np = path::native(path, IoOp::CreateDir)?;
    if unsafe CreateDirectoryW(np.ptr(), null) == 0 {
        return fail::<Unit>(IoOp::CreateDir);
    }
    return done();
}

/// Creates directory `path` and any missing parent directories (`mkdir -p`).
///
/// Succeeds if `path` already exists as a directory; returns `AlreadyExists` for non-directories.
pub fn mkdir_all(path: str) Result<Unit, IoError> {
    let r = mkdir(path);
    if r.is_ok() {
        return r;
    }
    let e = r.unwrap_err();
    if e.kind == IoErrorKind::AlreadyExists || e.kind == IoErrorKind::PermissionDenied {
        if let Ok(m) = stat(path) {
            if m.kind == FileKind::Dir {
                return done();
            }
        }
        return Err(e);
    }
    let cut = parent_len(path);
    if e.kind != IoErrorKind::NotFound || cut == 0 {
        return Err(e);
    }
    mkdir_all(path.slice(0, cut))?;
    let again = mkdir(path);
    if again.is_err() && stat(path).map(|m: Metadata| m.kind == FileKind::Dir).unwrap_or(false) {
        return done();
    }
    return again;
}

const fn parent_len(p: str) usize {
    let mut k = p.len();
    while k > 0 && path::is_separator(p.byte_at(k - 1)) {
        k -= 1;
    }
    while k > 0 && !path::is_separator(p.byte_at(k - 1)) {
        k -= 1;
    }
    while k > 1 && path::is_separator(p.byte_at(k - 1)) {
        k -= 1;
    }
    if k == 1 && path::is_separator(p.byte_at(0)) {
        return 0;
    }
    return k;
}

/// Removes the empty directory at `path`.
///
/// Errors: Returns [`IoError`] if `path` is missing, non-empty, or not a directory.
@platform(!windows)
pub fn rmdir(path: str) Result<Unit, IoError> {
    let np = path::native(path, IoOp::RemoveDir)?;
    if unsafe c_rmdir(np.ptr()) != 0 {
        return fail::<Unit>(IoOp::RemoveDir);
    }
    return done();
}
/// Removes the empty directory, directory symlink, or junction at `path`.
///
/// Errors: Returns [`IoError`] if `path` is missing, non-empty, or cannot be removed.
@platform(windows)
pub fn rmdir(path: str) Result<Unit, IoError> {
    let np = path::native(path, IoOp::RemoveDir)?;
    if unsafe RemoveDirectoryW(np.ptr()) == 0 {
        return fail::<Unit>(IoOp::RemoveDir);
    }
    return done();
}

/// Unlinks the file or symbolic link at `path` without touching any symlink target.
///
/// Errors: Returns [`IoError`] on missing path or permission failure.
@platform(!windows)
pub fn unlink(path: str) Result<Unit, IoError> {
    let np = path::native(path, IoOp::Unlink)?;
    if unsafe c_unlink(np.ptr()) != 0 {
        return fail::<Unit>(IoOp::Unlink);
    }
    return done();
}
/// Deletes the file or file symlink at `path` (fails with `PermissionDenied` on read-only files).
///
/// Errors: Returns [`IoError`] on missing path or permission failure.
@platform(windows)
pub fn unlink(path: str) Result<Unit, IoError> {
    let np = path::native(path, IoOp::Unlink)?;
    if unsafe DeleteFileW(np.ptr()) == 0 {
        return fail::<Unit>(IoOp::Unlink);
    }
    return done();
}

/// Recursively removes `path` without following symlinks (succeeds if `path` is already missing).
///
/// Errors: Continues past per-entry failures and returns the first [`IoError`] encountered.
pub fn remove_all(path: str) Result<Unit, IoError> {
    let m = lstat(path);
    if m.is_err() {
        let e = m.unwrap_err();
        if e.kind == IoErrorKind::NotFound {
            return done();
        }
        return Err(e);
    }
    let mut buf = String::from_str(path);
    return remove_tree(&mut buf, Option::<FileKind>::Some(m.unwrap().kind));
}

fn remove_tree(p: &mut String, kind: Option<FileKind>) Result<Unit, IoError> {
    let k = if let Some(x) = kind {
        x
    } else {
        let m = lstat(p.as_str());
        if m.is_err() {
            return Err(m.unwrap_err());
        }
        m.unwrap().kind
    };
    if k != FileKind::Dir {
        if k == FileKind::DirSymlink {
            return remove_writable(p.as_str(), true);
        }
        return remove_writable(p.as_str(), false);
    }
    let mut first = Result::<Unit, IoError>::Ok(Unit {});
    let base = p.len();
    {
        let opened = read_dir(p.as_str());
        if opened.is_err() {
            return Err(opened.unwrap_err());
        }
        let mut d = opened.unwrap();
        loop {
            let mut child_kind = Option::<FileKind>::None;
            {
                let next = d.next();
                if next.is_none() {
                    break;
                }
                let r = next.unwrap();
                if r.is_err() {
                    if first.is_ok() {
                        first = Err(r.unwrap_err());
                    }
                    break;
                }
                let e = r.unwrap();
                p.push_byte(b'/');
                p.push_str(e.name);
                child_kind = e.kind;
            }
            let r = remove_tree(p, child_kind);
            if r.is_err() && first.is_ok() {
                first = r;
            }
            p.truncate(base);
        }
    }
    let r = remove_writable(p.as_str(), true);
    if first.is_ok() {
        return r;
    }
    return first;
}

@platform(!windows)
fn remove_writable(p: str, dir: bool) Result<Unit, IoError> {
    if dir {
        return rmdir(p);
    }
    return unlink(p);
}
@platform(windows)
fn remove_writable(p: str, dir: bool) Result<Unit, IoError> {
    let mut r = if dir {
        rmdir(p)
    } else {
        unlink(p)
    };
    if r.is_ok() || r.unwrap_err().code != ERROR_ACCESS_DENIED as i32 {
        return r;
    }
    let np = path::native(p, IoOp::Unlink)?;
    let a = unsafe GetFileAttributesW(np.ptr());
    if a == INVALID_FILE_ATTRIBUTES || (a & FILE_ATTRIBUTE_READONLY) == 0 {
        return r;
    }
    if unsafe SetFileAttributesW(np.ptr(), a & ~FILE_ATTRIBUTE_READONLY) == 0 {
        return r;
    }
    r = if dir {
        rmdir(p)
    } else {
        unlink(p)
    };
    return r;
}

/// Atomically renames `from` to `to`, replacing an existing destination file.
///
/// Errors: Returns [`IoError`] on missing source, cross-device move, or permission failure.
@platform(!windows)
pub fn rename(from: str, to: str) Result<Unit, IoError> {
    let a = path::native(from, IoOp::Rename)?;
    let b = path::native(to, IoOp::Rename)?;
    if unsafe stdio::rename(a.ptr(), b.ptr()) != 0 {
        return fail::<Unit>(IoOp::Rename);
    }
    return done();
}
/// Renames `from` to `to`, moving a locked running executable aside to `<to>.old` if needed.
///
/// Errors: Returns [`IoError`] on missing source or OS rename failure.
@platform(windows)
pub fn rename(from: str, to: str) Result<Unit, IoError> {
    let a = path::native(from, IoOp::Rename)?;
    let b = path::native(to, IoOp::Rename)?;
    if unsafe MoveFileExW(a.ptr(), b.ptr(), MOVEFILE_REPLACE_EXISTING) != 0 {
        return done();
    }
    let e = error::last_error(IoOp::Rename);
    let mut side = String::from_str(to);
    side.push_str(".old");
    let s = path::native(&side, IoOp::Rename)?;
    unsafe DeleteFileW(s.ptr());
    if unsafe MoveFileExW(b.ptr(), s.ptr(), MOVEFILE_REPLACE_EXISTING) == 0 {
        return Err(e);
    }
    if unsafe MoveFileExW(a.ptr(), b.ptr(), MOVEFILE_REPLACE_EXISTING) != 0 {
        return done();
    }
    let e2 = error::last_error(IoOp::Rename);
    unsafe MoveFileExW(s.ptr(), b.ptr(), MOVEFILE_REPLACE_EXISTING);
    return Err(e2);
}

/// Creates a hard link at `to` referencing the same underlying file as `from`.
///
/// Errors: Returns [`IoError`] on missing source, existing destination, or cross-device failure.
@platform(!windows)
pub fn link(from: str, to: str) Result<Unit, IoError> {
    let a = path::native(from, IoOp::Link)?;
    let b = path::native(to, IoOp::Link)?;
    if unsafe c_link(a.ptr(), b.ptr()) != 0 {
        return fail::<Unit>(IoOp::Link);
    }
    return done();
}
/// Creates a hard link at `to` referencing the same underlying file as `from`.
///
/// Errors: Returns [`IoError`] on missing source, existing destination, or OS failure.
@platform(windows)
pub fn link(from: str, to: str) Result<Unit, IoError> {
    let a = path::native(from, IoOp::Link)?;
    let b = path::native(to, IoOp::Link)?;
    if unsafe CreateHardLinkW(b.ptr(), a.ptr(), null) == 0 {
        return fail::<Unit>(IoOp::Link);
    }
    return done();
}

/// Creates a symbolic link at `link` pointing to `target`.
///
/// Errors: Returns [`IoError`] if `link` already exists or creation fails.
@platform(!windows)
pub fn symlink(target: str, link: str) Result<Unit, IoError> {
    let a = path::native(target, IoOp::Symlink)?;
    let b = path::native(link, IoOp::Symlink)?;
    if unsafe c_symlink(a.ptr(), b.ptr()) != 0 {
        return fail::<Unit>(IoOp::Symlink);
    }
    return done();
}
/// Creates a symbolic link at `link` pointing to `target` (requires developer mode or privilege).
///
/// Errors: Returns `PermissionDenied` without symlink privilege or [`IoError`] on OS failure.
@platform(windows)
pub fn symlink(target: str, link: str) Result<Unit, IoError> {
    let a = path::native(target, IoOp::Symlink)?;
    let b = path::native(link, IoOp::Symlink)?;
    let mut flags = SYMBOLIC_LINK_FLAG_ALLOW_UNPRIVILEGED_CREATE;
    let mut probe = String::new();
    if !path::is_absolute(target) {
        probe.push_str(link.slice(0, parent_len(link)));
        if probe.len() != 0 {
            probe.push_byte(b'/');
        }
    }
    probe.push_str(target);
    if let Ok(m) = stat(&probe) {
        if m.kind == FileKind::Dir {
            flags = flags | SYMBOLIC_LINK_FLAG_DIRECTORY;
        }
    }
    if unsafe CreateSymbolicLinkW(b.ptr(), a.ptr(), flags) == 0 {
        return fail::<Unit>(IoOp::Symlink);
    }
    return done();
}

/// Reads the target path stored in symbolic link `path`.
///
/// Errors: Returns `InvalidInput` if `path` is not a symbolic link or [`IoError`] on failure.
@platform(!windows)
pub fn readlink(path: str) Result<String, IoError> {
    let np = path::native(path, IoOp::ReadLink)?;
    let mut small: [char; 1024] = [0 as char; 1024];
    let n = unsafe c_readlink(np.ptr(), &mut small[0], 1024);
    if n < 0 {
        return fail::<String>(IoOp::ReadLink);
    }
    if n as usize < 1024 {
        let mut out = String::new();
        out.push_bytes(unsafe Slice::<u8> { ptr: ((&small[0]) as *const char) as *const u8, len: n as usize });
        return Ok(out);
    }
    let mut cap: usize = 4096;
    while cap <= 1 << 20 {
        let mut out = String::with_capacity(cap);
        let m = unsafe c_readlink(np.ptr(), out.spare_mut(cap) as *mut char, cap);
        if m < 0 {
            return fail::<String>(IoOp::ReadLink);
        }
        if m as usize < cap {
            out.advance_len(m as usize);
            return Ok(out);
        }
        cap = cap * 2;
    }
    return Err(IoError::new(IoErrorKind::LimitExceeded, IoOp::ReadLink));
}
/// Reads the target path stored in symbolic link or reparse point `path`.
///
/// Errors: Returns `InvalidInput` if `path` is not a link or [`IoError`] on failure.
@platform(windows)
pub fn readlink(path: str) Result<String, IoError> {
    let np = path::native(path, IoOp::ReadLink)?;
    let flags = FILE_FLAG_BACKUP_SEMANTICS | FILE_FLAG_OPEN_REPARSE_POINT;
    let h = unsafe CreateFileW(np.ptr(), 0, SHARE_ALL, null, OPEN_EXISTING, flags, null);
    if h == INVALID_HANDLE_VALUE {
        return fail::<String>(IoOp::ReadLink);
    }
    let f = File::adopt(h);
    let mut buf = Vector::<u8>::new();
    buf.resize_default(16384);
    let mut got: u32 = 0;
    let p = buf.index_range_mut(0..16384).as_mut_ptr();
    if unsafe DeviceIoControl(f.raw(), FSCTL_GET_REPARSE_POINT, null, 0, p, 16384, &mut got, null) == 0 {
        return fail::<String>(IoOp::ReadLink);
    }
    return reparse_text(buf[0..got as usize]);
}

@platform(windows)
fn reparse_text(b: []u8) Result<String, IoError> {
    let bad = Result::<String, IoError>::Err(IoError::new(IoErrorKind::InvalidInput, IoOp::ReadLink));
    if b.len() < 16 {
        return bad;
    }
    let tag = le32(b, 0);
    let names: usize = if tag == IO_REPARSE_TAG_SYMLINK {
        20
    } else if tag == IO_REPARSE_TAG_MOUNT_POINT {
        16
    } else {
        return bad;
    };
    let mut off = le16(b, 12) as usize;
    let mut len = le16(b, 14) as usize;
    let use_sub = len == 0;
    if use_sub {
        off = le16(b, 8) as usize;
        len = le16(b, 10) as usize;
    }
    if names > b.len() || off > b.len() - names || len > b.len() - names - off || len % 2 != 0 {
        return bad;
    }
    let mut strip: usize = 0;
    if use_sub && len >= 8 && le16(b, names + off) == b'\\' as u16 && le16(b, names + off + 2) == b'?' as u16 {
        strip = 8;
    }
    let mut units = Vector::<u16>::with_capacity(len / 2);
    let mut i = strip;
    while i < len {
        units.push(le16(b, names + off + i));
        i += 2;
    }
    let mut out = String::new();
    path::push_wide(&mut out, units[0..units.len()], false, IoOp::ReadLink)?;
    return Ok(out);
}

@platform(windows)
fn le16(b: []u8, i: usize) u16 {
    return b[i] as u16 | b[i + 1] as u16 << 8;
}

@platform(windows)
fn le32(b: []u8, i: usize) u32 {
    return le16(b, i) as u32 | le16(b, i + 2) as u32 << 16;
}

@platform(macos | ios)
const F_GETPATH: i32 = 50;

/// Resolves `path` to its canonical absolute path, expanding all symlinks and `..`.
///
/// Errors: Returns [`IoError`] if `path` does not exist or cannot be resolved.
@platform(macos | ios)
pub fn realpath(path: str) Result<String, IoError> {
    let np = path::native(path, IoOp::RealPath)?;
    let mut out = String::with_capacity(4096);
    let r = unsafe c_realpath(np.ptr(), out.spare_mut(4096) as *mut char);
    if r == null {
        let err = error::last_error(IoOp::RealPath);
        let fd = unsafe fcntl::open(np.ptr(), fcntl::O_RDONLY | fcntl::O_CLOEXEC, 0);
        if fd >= 0 {
            let ok = unsafe fcntl::fcntl(fd, F_GETPATH, out.spare_mut(4096) as *mut char) != -1;
            let _ = unsafe unistd::close(fd);
            if ok {
                out.advance_len(unsafe cstring::strnlen(out.as_ptr() as *const char, 4096));
                return Ok(out);
            }
        }
        return Err(err);
    }
    out.advance_len(unsafe cstring::strnlen(r, 4096));
    return Ok(out);
}
/// Resolves `path` to its canonical absolute path, expanding all symlinks and `..`.
///
/// Errors: Returns [`IoError`] if `path` does not exist or cannot be resolved.
@platform(linux | android | wasm)
pub fn realpath(path: str) Result<String, IoError> {
    let np = path::native(path, IoOp::RealPath)?;
    let mut out = String::with_capacity(4096);
    let r = unsafe c_realpath(np.ptr(), out.spare_mut(4096) as *mut char);
    if r == null {
        return fail::<String>(IoOp::RealPath);
    }
    out.advance_len(unsafe cstring::strnlen(r, 4096));
    return Ok(out);
}
/// Resolves `path` to its final long-name absolute path with `'/'` separators and no `\\?\` prefix.
///
/// Errors: Returns [`IoError`] if `path` does not exist or cannot be opened.
@platform(windows)
pub fn realpath(path: str) Result<String, IoError> {
    let np = path::native(path, IoOp::RealPath)?;
    let h = unsafe CreateFileW(np.ptr(), 0, SHARE_ALL, null, OPEN_EXISTING, FILE_FLAG_BACKUP_SEMANTICS, null);
    if h == INVALID_HANDLE_VALUE {
        return fail::<String>(IoOp::RealPath);
    }
    let f = File::adopt(h);
    let mut buf = Vector::<u16>::new();
    let mut cap: u32 = 512;
    for _ in 0..3 {
        buf.clear();
        buf.resize_default(cap as usize);
        let n = unsafe GetFinalPathNameByHandleW(f.raw(), buf.index_range_mut(0..cap as usize).as_mut_ptr(), cap, 0);
        if n == 0 {
            return fail::<String>(IoOp::RealPath);
        }
        if n < cap {
            let w = buf[0..n as usize];
            let mut out = String::new();
            if wide_prefix(w, "\\\\?\\UNC\\") {
                out.push_str("//");
                path::push_wide(&mut out, w[8..w.len()], true, IoOp::RealPath)?;
            } else if wide_prefix(w, "\\\\?\\") {
                path::push_wide(&mut out, w[4..w.len()], true, IoOp::RealPath)?;
            } else {
                path::push_wide(&mut out, w, true, IoOp::RealPath)?;
            }
            return Ok(out);
        }
        cap = n;
    }
    return Err(IoError::new(IoErrorKind::Other, IoOp::RealPath));
}

@platform(windows)
const fn wide_prefix(w: []u16, p: str) bool {
    if w.len() < p.len() {
        return false;
    }
    for i in 0..p.len() {
        if w[i] != p.byte_at(i) as u16 {
            return false;
        }
    }
    return true;
}

/// Sets POSIX permission bits (`mode & 0o7777`) on `path`, following symbolic links.
///
/// Errors: Returns [`IoError`] if `chmod` fails.
@platform(macos | ios | linux | android)
pub fn set_permissions(path: str, mode: u32) Result<Unit, IoError> {
    let np = path::native(path, IoOp::SetPermissions)?;
    if unsafe c_chmod(np.ptr(), (mode & 0o7777) as mode_t) != 0 {
        return fail::<Unit>(IoOp::SetPermissions);
    }
    return done();
}
/// Updates the Windows read-only attribute on `path` from the owner-write bit of `mode`.
///
/// Errors: Returns [`IoError`] if attribute update fails.
@platform(windows)
pub fn set_permissions(path: str, mode: u32) Result<Unit, IoError> {
    let np = path::native(path, IoOp::SetPermissions)?;
    let a = unsafe GetFileAttributesW(np.ptr());
    if a == INVALID_FILE_ATTRIBUTES {
        return fail::<Unit>(IoOp::SetPermissions);
    }
    let b = if (mode & 0o200) == 0 {
        a | FILE_ATTRIBUTE_READONLY
    } else {
        a & ~FILE_ATTRIBUTE_READONLY
    };
    if b != a && unsafe SetFileAttributesW(np.ptr(), b) == 0 {
        return fail::<Unit>(IoOp::SetPermissions);
    }
    return done();
}
/// Always returns `Unsupported` on WASI.
@platform(wasm)
pub fn set_permissions(_path: str, _mode: u32) Result<Unit, IoError> {
    return Err(error::unsupported(IoOp::SetPermissions));
}

/// Sets access and modification timestamps on `path`, following symbolic links.
///
/// Errors: Returns [`IoError`] if `utimensat` fails.
@platform(!windows)
pub fn set_times(path: str, accessed: FileTime, modified: FileTime) Result<Unit, IoError> {
    let np = path::native(path, IoOp::SetTimes)?;
    let ts: [timespec; 2] = [timespec_of(accessed), timespec_of(modified)];
    if unsafe utimensat(AT_FDCWD, np.ptr(), &ts[0], 0) != 0 {
        return fail::<Unit>(IoOp::SetTimes);
    }
    return done();
}
/// Sets access and modification timestamps on `path`, following symbolic links.
///
/// Errors: Returns [`IoError`] if `SetFileTime` fails.
@platform(windows)
pub fn set_times(path: str, accessed: FileTime, modified: FileTime) Result<Unit, IoError> {
    let np = path::native(path, IoOp::SetTimes)?;
    let h = unsafe CreateFileW(
        np.ptr(),
        FILE_WRITE_ATTRIBUTES,
        SHARE_ALL,
        null,
        OPEN_EXISTING,
        FILE_FLAG_BACKUP_SEMANTICS,
        null,
    );
    if h == INVALID_HANDLE_VALUE {
        return fail::<Unit>(IoOp::SetTimes);
    }
    let f = File::adopt(h);
    let mut now = FILETIME { dwLowDateTime: 0, dwHighDateTime: 0 };
    unsafe GetSystemTimeAsFileTime(&mut now);
    let a = filetime_of(accessed, now);
    let m = filetime_of(modified, now);
    let pa: *const FILETIME = if accessed == FileTime::Keep {
        null
    } else {
        &a
    };
    let pm: *const FILETIME = if modified == FileTime::Keep {
        null
    } else {
        &m
    };
    if unsafe SetFileTime(f.raw(), null, pa, pm) == 0 {
        return fail::<Unit>(IoOp::SetTimes);
    }
    return done();
}

@platform(!windows)
const fn timespec_of(t: FileTime) timespec {
    return switch t {
        Now => timespec { tv_sec: 0, tv_nsec: UTIME_NOW },
        Keep => timespec { tv_sec: 0, tv_nsec: UTIME_OMIT },
        At(ns) => {
            let (sec, sub) = split_ns(ns);
            timespec { tv_sec: sec, tv_nsec: sub as stdlib::c_long }
        },
    };
}

@platform(!windows)
const fn split_ns(ns: i64) (i64, i64) {
    let sec = ns / 1000000000;
    let sub = ns % 1000000000;
    if sub < 0 {
        return (sec - 1, sub + 1000000000);
    }
    return (sec, sub);
}

@platform(windows)
fn filetime_of(t: FileTime, now: FILETIME) FILETIME {
    return switch t {
        At(ns) => {
            let ticks = if ns < 0 && ns % 100 != 0 {
                ns / 100 - 1
            } else {
                ns / 100
            };
            let v = (ticks + 116444736000000000) as u64;
            FILETIME { dwLowDateTime: v as u32, dwHighDateTime: (v >> 32) as u32 }
        },
        _ => now,
    };
}

/// Writes `bytes` to `path` only if the existing contents differ, returning `true` when written.
///
/// Preserves mtime when unchanged; overwrites in place via truncation when changed.
///
/// Errors: Returns [`IoError`] on read or write failure.
pub fn publish(path: str, bytes: []u8) Result<bool, IoError> {
    if let Ok(mut f) = open(path, OpenOptions { read: true }) {
        if f.holds(bytes)? {
            return Ok(false);
        }
    }
    let w = OpenOptions { write: true, create: true, truncate: true };
    let first = open(path, w);
    let mut f = if first.is_ok() {
        first.unwrap()
    } else {
        let e = first.unwrap_err();
        let cut = parent_len(path);
        if e.kind != IoErrorKind::NotFound || cut == 0 {
            return Err(e);
        }
        mkdir_all(path.slice(0, cut))?;
        open(path, w)?
    };
    f.write_all(bytes)?;
    f.close()?;
    return Ok(true);
}

/// Returns the system temporary directory path without a trailing separator (`TMPDIR` or `/tmp`).
@platform(!windows)
pub fn temp_dir() Result<String, IoError> {
    let t = unsafe c_getenv("TMPDIR".ptr() as *const char);
    let mut out = if t == null || unsafe *t == 0 as char {
        String::from_str("/tmp")
    } else {
        unsafe String::from_cstr(t)
    };
    while out.len() > 1 && out.byte(out.len() - 1) == b'/' {
        out.truncate(out.len() - 1);
    }
    return Ok(out);
}
/// Returns the long-name Windows temporary directory path with `'/'` separators.
@platform(windows)
pub fn temp_dir() Result<String, IoError> {
    let mut short: [u16; 261] = [0; 261];
    let s = unsafe GetTempPathW(261, &mut short[0]);
    if s == 0 || s > 261 {
        return fail::<String>(IoOp::TempDir);
    }
    let mut buf = Vector::<u16>::new();
    buf.resize_default(32768);
    let n = unsafe GetLongPathNameW(&short[0], buf.index_range_mut(0..32768).as_mut_ptr(), 32768);
    if n == 0 || n >= 32768 {
        return fail::<String>(IoOp::TempDir);
    }
    let mut out = String::new();
    path::push_wide(&mut out, buf[0..n as usize], true, IoOp::TempDir)?;
    while out.len() > 1 && out.byte(out.len() - 1) == b'/' {
        out.truncate(out.len() - 1);
    }
    return Ok(out);
}

const fn done() Result<Unit, IoError> {
    return Ok(Unit {});
}

fn fail<T>(op: IoOp) Result<T, IoError> {
    return Err(error::last_error(op));
}

/// Specification predicate stating that `r` is either an error or a read count `<= n`.
pub spec fn read_at_most(r: Result<usize, IoError>, n: usize) bool {
    return switch r {
        Ok(k) => k <= n,
        Err(_) => true,
    };
}

extend File {
    fn adopt(raw: RawHandle) File {
        return File { raw: raw };
    }

    /// Wraps an already-open native handle into an owning [`File`].
    ///
    /// Safety: `raw` must be a valid open handle not owned or closed by any other owner.
    pub unsafe fn from_raw(raw: RawHandle) File {
        return File::adopt(raw);
    }
    /// Releases ownership of the underlying native handle without closing it.
    pub fn into_raw(self: File) RawHandle {
        let r = self.raw;
        forget(self);
        return r;
    }
    /// Borrows the underlying native handle while `self` retains ownership.
    pub fn raw(self: &File) RawHandle {
        return self.raw;
    }

    /// Closes the file descriptor and surfaces any close-time error ignored by `Drop`.
    ///
    /// Errors: Returns [`IoError`] if `close` fails.
    @platform(!windows)
    pub fn close(self: File) Result<Unit, IoError> {
        let r = self.into_raw();
        if unsafe unistd::close(r) != 0 {
            return fail::<Unit>(IoOp::Close);
        }
        return done();
    }
    /// Closes the Win32 handle and surfaces any close-time error ignored by `Drop`.
    ///
    /// Errors: Returns [`IoError`] if `CloseHandle` fails.
    @platform(windows)
    pub fn close(self: File) Result<Unit, IoError> {
        let r = self.into_raw();
        if unsafe CloseHandle(r) == 0 {
            return fail::<Unit>(IoOp::Close);
        }
        return done();
    }

    /// Reads until `buf` is full or EOF is reached, returning total bytes read.
    ///
    /// Errors: Returns [`IoError`] if any underlying read fails.
    pub fn read_full(self: &mut File, mut buf: []mut u8) Result<usize, IoError>
        ensures |r| read_at_most(r, buf.len())
    {
        let mut got: usize = 0;
        while got < buf.len()
            invariant got <= buf.len()
        {
            let n = self.read(buf.index_range_mut(got..buf.len()))?;
            if n == 0 {
                break;
            }
            got += n;
        }
        return Ok(got);
    }

    /// Writes every byte of `bytes`, looping over short writes.
    ///
    /// Errors: Returns `Other` on a zero-byte write or [`IoError`] on write failure.
    pub fn write_all(self: &mut File, bytes: []u8) Result<Unit, IoError> {
        let mut off: usize = 0;
        while off < bytes.len() {
            let n = self.write(bytes[off..bytes.len()])?;
            if n == 0 {
                return Err(IoError::new(IoErrorKind::Other, IoOp::Write));
            }
            off += n;
        }
        return done();
    }

    fn holds(self: &mut File, want: []u8) Result<bool, IoError> {
        let m = self.metadata()?;
        if m.kind != FileKind::File || m.size != want.len() as u64 {
            return Ok(false);
        }
        let mut buf: [u8; 16384] = [0; 16384];
        let mut off: usize = 0;
        loop {
            let n = self.read(buf)?;
            if n == 0 {
                return Ok(off == want.len());
            }
            if n > want.len() - off || unsafe cstring::memcmp(&buf[0], want.ptr + off, n) != 0 {
                return Ok(false);
            }
            off += n;
        }
    }

    /// Moves the file cursor to `to` and returns the new byte offset from the start.
    ///
    /// Errors: Returns [`IoError`] if `lseek` fails.
    @platform(!windows)
    pub fn seek(self: &mut File, to: SeekFrom) Result<u64, IoError> {
        let (off, whence) = switch to {
            Start(n) => (n as i64, stdio::SEEK_SET),
            Current(n) => (n, SEEK_CUR),
            End(n) => (n, SEEK_END),
        };
        let r = unsafe lseek(self.raw, off, whence);
        if r < 0 {
            return fail::<u64>(IoOp::Seek);
        }
        return Ok(r as u64);
    }
    /// Moves the file cursor to `to` and returns the new byte offset from the start.
    ///
    /// Errors: Returns [`IoError`] if `SetFilePointerEx` fails.
    @platform(windows)
    pub fn seek(self: &mut File, to: SeekFrom) Result<u64, IoError> {
        let (off, method) = switch to {
            Start(n) => (n as i64, FILE_BEGIN),
            Current(n) => (n, FILE_CURRENT),
            End(n) => (n, FILE_END),
        };
        let mut pos = LARGE_INTEGER { quad: 0 };
        if unsafe SetFilePointerEx(self.raw, LARGE_INTEGER { quad: off }, &mut pos, method) == 0 {
            return fail::<u64>(IoOp::Seek);
        }
        return Ok(pos.quad as u64);
    }

    /// Flushes file data and metadata to persistent storage (`fsync`).
    ///
    /// Errors: Returns [`IoError`] if synchronization fails.
    @platform(!windows)
    pub fn sync(self: &mut File) Result<Unit, IoError> {
        if unsafe unistd::fsync(self.raw) != 0 {
            return fail::<Unit>(IoOp::Sync);
        }
        return done();
    }
    /// Flushes file data and metadata to persistent storage (`FlushFileBuffers`).
    ///
    /// Errors: Returns [`IoError`] if synchronization fails.
    @platform(windows)
    pub fn sync(self: &mut File) Result<Unit, IoError> {
        if unsafe FlushFileBuffers(self.raw) == 0 {
            return fail::<Unit>(IoOp::Sync);
        }
        return done();
    }

    /// Returns [`Metadata`] for this open file descriptor (`fstat`).
    ///
    /// Errors: Returns [`IoError`] if `fstat` fails.
    @platform(!windows)
    pub fn metadata(self: &File) Result<Metadata, IoError> {
        let mut st = unsafe zeroed::<stat>();
        if unsafe fstat(self.raw, &mut st) != 0 {
            return fail::<Metadata>(IoOp::Stat);
        }
        return Ok(metadata_of(&st));
    }
    /// Returns [`Metadata`] for this open Win32 handle.
    ///
    /// Errors: Returns [`IoError`] if handle inspection fails.
    @platform(windows)
    pub fn metadata(self: &File) Result<Metadata, IoError> {
        let mut fi = unsafe zeroed::<BY_HANDLE_FILE_INFORMATION>();
        if unsafe GetFileInformationByHandle(self.raw, &mut fi) == 0 {
            return fail::<Metadata>(IoOp::Stat);
        }
        let mut tag: u32 = 0;
        if (fi.dwFileAttributes & FILE_ATTRIBUTE_REPARSE_POINT) != 0 {
            let mut ti = FILE_ATTRIBUTE_TAG_INFO { FileAttributes: 0, ReparseTag: 0 };
            let size = sizeof(FILE_ATTRIBUTE_TAG_INFO) as u32;
            if unsafe GetFileInformationByHandleEx(self.raw, FILE_ATTRIBUTE_TAG_INFO_CLASS, &mut ti, size) == 0 {
                return fail::<Metadata>(IoOp::Stat);
            }
            tag = ti.ReparseTag;
        }
        let perms: u32 = if (fi.dwFileAttributes & FILE_ATTRIBUTE_READONLY) != 0 {
            0o444
        } else {
            0o666
        };
        return Ok(
            Metadata {
                kind: kind_of_attributes(fi.dwFileAttributes, tag),
                size: fi.nFileSizeHigh as u64 << 32 | fi.nFileSizeLow as u64,
                permissions: perms,
                modified_ns: ft_ns(fi.ftLastWriteTime),
                accessed_ns: ft_ns(fi.ftLastAccessTime),
                created_ns: Some(ft_ns(fi.ftCreationTime)),
                dev: fi.dwVolumeSerialNumber,
                ino: fi.nFileIndexHigh as u64 << 32 | fi.nFileIndexLow as u64,
                links: fi.nNumberOfLinks,
            },
        );
    }

    /// Acquires an exclusive advisory lock on this file, retrying up to `timeout_ns` (`0` = try once).
    ///
    /// Errors: Returns `TimedOut` if held past `timeout_ns`, or `Unsupported` on WASI.
    pub fn lock_exclusive(self: &mut File, timeout_ns: u64) Result<Unit, IoError> {
        let until = clock::monotonic_ns().saturating_add(timeout_ns);
        loop {
            if self.try_lock()? {
                return done();
            }
            if clock::monotonic_ns() >= until {
                return Err(IoError::new(IoErrorKind::TimedOut, IoOp::Lock));
            }
            clock::sleep_ns(100000000);
        }
    }

    @platform(macos | ios | linux | android)
    fn try_lock(self: &mut File) Result<bool, IoError> {
        let mut fl = unsafe zeroed::<flock>();
        fl.l_type = F_WRLCK as i16;
        fl.l_whence = stdio::SEEK_SET as i16;
        loop {
            if unsafe fcntl::fcntl(self.raw, F_SETLK, &mut fl) == 0 {
                return Ok(true);
            }
            if !error::interrupted() {
                break;
            }
        }
        let e = error::last_error(IoOp::Lock);
        if e.kind == IoErrorKind::WouldBlock || e.kind == IoErrorKind::PermissionDenied {
            return Ok(false);
        }
        return Err(e);
    }
    @platform(windows)
    fn try_lock(self: &mut File) Result<bool, IoError> {
        let mut ov = unsafe zeroed::<OVERLAPPED>();
        if unsafe LockFileEx(self.raw, LOCKFILE_EXCLUSIVE_LOCK | LOCKFILE_FAIL_IMMEDIATELY, 0, 1, 0, &mut ov) != 0 {
            return Ok(true);
        }
        if unsafe GetLastError() == ERROR_LOCK_VIOLATION {
            return Ok(false);
        }
        return fail::<bool>(IoOp::Lock);
    }
    @platform(wasm)
    fn try_lock(self: &mut File) Result<bool, IoError> {
        return Err(error::unsupported(IoOp::Lock));
    }

    /// Releases the exclusive lock previously acquired via [`File::lock_exclusive`].
    ///
    /// Errors: Returns [`IoError`] if unlocking fails.
    @platform(macos | ios | linux | android)
    pub fn unlock(self: &mut File) Result<Unit, IoError> {
        let mut fl = unsafe zeroed::<flock>();
        fl.l_type = F_UNLCK as i16;
        fl.l_whence = stdio::SEEK_SET as i16;
        if unsafe fcntl::fcntl(self.raw, F_SETLK, &mut fl) != 0 {
            return fail::<Unit>(IoOp::Unlock);
        }
        return done();
    }
    /// Releases the exclusive lock previously acquired via [`File::lock_exclusive`].
    ///
    /// Errors: Returns [`IoError`] if `UnlockFileEx` fails.
    @platform(windows)
    pub fn unlock(self: &mut File) Result<Unit, IoError> {
        let mut ov = unsafe zeroed::<OVERLAPPED>();
        if unsafe UnlockFileEx(self.raw, 0, 1, 0, &mut ov) == 0 {
            return fail::<Unit>(IoOp::Unlock);
        }
        return done();
    }
    /// Always returns `Unsupported` on WASI.
    @platform(wasm)
    pub fn unlock(self: &mut File) Result<Unit, IoError> {
        return Err(error::unsupported(IoOp::Unlock));
    }

    /// Reports whether a read on this descriptor will return immediately without blocking.
    ///
    /// Errors: Returns [`IoError`] if polling fails.
    @platform(!windows)
    pub fn pending(self: &File) Result<bool, IoError> {
        let r = unsafe sc_io::sc_io_wait_fd(self.raw, 0, 0);
        if r < 0 {
            return fail::<bool>(IoOp::Poll);
        }
        return Ok(r > 0);
    }
    /// Reports whether bytes or EOF are immediately available on this pipe or file handle.
    ///
    /// Errors: Returns [`IoError`] if probing fails.
    @platform(windows)
    pub fn pending(self: &File) Result<bool, IoError> {
        if unsafe GetFileType(self.raw) == FILE_TYPE_PIPE {
            let mut avail: u32 = 0;
            if unsafe PeekNamedPipe(self.raw, null, 0, null, &mut avail, null) == 0 {
                return Ok(true);
            }
            return Ok(avail > 0);
        }
        return Ok(unsafe WaitForSingleObject(self.raw, 0) == WAIT_OBJECT_0);
    }
}

extend File as Reader {
    @platform(!windows)
    pub fn read(self: &mut File, buf: []mut u8) Result<usize, IoError>
        ensures |r| read_at_most(r, buf.len())
    {
        loop {
            let n = unsafe unistd::read(self.raw, buf.as_mut_ptr(), buf.len().min(1 << 30));
            if n >= 0 {
                return Ok(n as usize);
            }
            if !error::interrupted() {
                return Err(error::last_error(IoOp::Read));
            }
        }
    }
    @platform(windows)
    pub fn read(self: &mut File, buf: []mut u8) Result<usize, IoError>
        ensures |r| read_at_most(r, buf.len())
    {
        let mut got: u32 = 0;
        let n = buf.len().min(1 << 30) as u32;
        if unsafe ReadFile(self.raw, buf.as_mut_ptr(), n, &mut got, null) == 0 {
            let e = unsafe GetLastError();
            if e == ERROR_BROKEN_PIPE || e == ERROR_HANDLE_EOF {
                return Ok(0);
            }
            return Err(error::code_error(e as i32, IoOp::Read));
        }
        return Ok(got as usize);
    }
}

extend File as Writer {
    @platform(!windows)
    pub fn write(self: &mut File, bytes: []u8) Result<usize, IoError> {
        loop {
            let n = unsafe unistd::write(self.raw, bytes.ptr, bytes.len().min(1 << 30));
            if n >= 0 {
                return Ok(n as usize);
            }
            if !error::interrupted() {
                return fail::<usize>(IoOp::Write);
            }
        }
    }
    @platform(windows)
    pub fn write(self: &mut File, bytes: []u8) Result<usize, IoError> {
        let mut put: u32 = 0;
        let n = bytes.len().min(1 << 30) as u32;
        if unsafe WriteFile(self.raw, bytes.ptr, n, &mut put, null) == 0 {
            return fail::<usize>(IoOp::Write);
        }
        return Ok(put as usize);
    }
}

extend File as Free {
    @platform(!windows)
    pub fn free(self: &mut File) {
        let _ = unsafe unistd::close(self.raw);
    }
    @platform(windows)
    pub fn free(self: &mut File) {
        let _ = unsafe CloseHandle(self.raw);
    }
}

extend ReadDir {
    fn adopt(state: DirState) ReadDir {
        return ReadDir { state: state };
    }

    /// Yields the next directory entry, or `None` after the final entry.
    ///
    /// Errors: Yields `Some(Err(IoError))` if reading the directory stream fails.
    @platform(!windows)
    pub fn next(self: &mut ReadDir) Option<Result<DirEntry, IoError>> {
        loop {
            errno::set_errno(0);
            let e = unsafe readdir(self.state.dir);
            if e == null {
                if errno::errno() != 0 {
                    return Some(fail::<DirEntry>(IoOp::ReadDir));
                }
                return None;
            }
            let p = ((unsafe &(*e).d_name) as *const [char; D_NAME_LEN]) as *const u8;
            let name = unsafe str::from_raw(p, cstring::strlen(p as *const char));
            if name == "." || name == ".." {
                continue;
            }
            let t = unsafe (*e).d_type;
            let kind = if t == DT_UNKNOWN {
                Option::<FileKind>::None
            } else if t == DT_DIR {
                Option::<FileKind>::Some(Dir)
            } else if t == DT_REG {
                Option::<FileKind>::Some(File)
            } else if t == DT_LNK {
                Option::<FileKind>::Some(Symlink)
            } else {
                Option::<FileKind>::Some(Other)
            };
            return Some(Ok(DirEntry { name: name, kind: kind }));
        }
    }
    /// Yields the next directory entry, or `None` after the final entry.
    ///
    /// Errors: Yields `Some(Err(IoError))` if `FindNextFileW` or UTF-16 decoding fails.
    @platform(windows)
    pub fn next(self: &mut ReadDir) Option<Result<DirEntry, IoError>> {
        loop {
            if !self.state.pending {
                if self.state.find == INVALID_HANDLE_VALUE {
                    return None;
                }
                if unsafe FindNextFileW(self.state.find, &mut self.state.data) == 0 {
                    if unsafe GetLastError() == ERROR_NO_MORE_FILES {
                        return None;
                    }
                    return Some(fail::<DirEntry>(IoOp::ReadDir));
                }
            }
            self.state.pending = false;
            let units = unsafe path::wide_view(&self.state.data.cFileName[0]);
            let dots = units.len() == 1 && units[0] == 0x2E || units.len() == 2 && units[0] == 0x2E && units[1] == 0x2E;
            if dots {
                continue;
            }
            self.state.name.clear();
            if let Err(e) = path::push_wide(&mut self.state.name, units, false, IoOp::ReadDir) {
                return Some(Err(e));
            }
            let kind = kind_of_attributes(self.state.data.dwFileAttributes, self.state.data.dwReserved0);
            let entry = DirEntry { name: self.state.name.as_str(), kind: Some(kind) };
            return Some(Ok(entry));
        }
    }
}

extend ReadDir as Free {
    @platform(!windows)
    pub fn free(self: &mut ReadDir) {
        let _ = unsafe closedir(self.state.dir);
    }
    @platform(windows)
    pub fn free(self: &mut ReadDir) {
        if self.state.find != INVALID_HANDLE_VALUE {
            let _ = unsafe FindClose(self.state.find);
        }
        self.state.name.free();
    }
}

extend Metadata {
    /// Returns `true` when `self` and `other` identify the same underlying file (`dev` and `ino` match).
    pub const fn same_file(self: &Metadata, other: &Metadata) bool {
        return self.dev == other.dev && self.ino == other.ino;
    }
}
