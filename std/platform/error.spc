// Platform OS error translation mapping thread-local `errno` (POSIX/WASI) or `GetLastError`
// (Windows, including Winsock codes) into structured `IoError` and `IoErrorKind` values.

import errno;

@platform(!windows)
extern "C" "errno.h" {
    const ENOENT: i32;
    const ENOTDIR: i32;
    const EPERM: i32;
    const EACCES: i32;
    const EROFS: i32;
    const EEXIST: i32;
    const EINVAL: i32;
    const ENAMETOOLONG: i32;
    const ELOOP: i32;
    const EISDIR: i32;
    const EBADF: i32;
    const EINTR: i32;
    const EAGAIN: i32;
    const EWOULDBLOCK: i32;
    const EINPROGRESS: i32;
    const ETIMEDOUT: i32;
    const ENOMEM: i32;
    const EMFILE: i32;
    const ENFILE: i32;
    const ENOSPC: i32;
    const EFBIG: i32;
    const E2BIG: i32;
    const EMLINK: i32;
    const ENOSYS: i32;
    const ENOTSUP: i32;
    const EOPNOTSUPP: i32;
    const EAFNOSUPPORT: i32;
    const ECONNREFUSED: i32;
    const ECONNRESET: i32;
    const ECONNABORTED: i32;
    const EADDRINUSE: i32;
    const EADDRNOTAVAIL: i32;
    const ENETUNREACH: i32;
    const EHOSTUNREACH: i32;
    const EPIPE: i32;
    const ENOTCONN: i32;
    const ECANCELED: i32;
    const ESRCH: i32;
    const ECHILD: i32;
    const EXDEV: i32;
}

@platform(windows)
extern "C" "windows.h" {
    fn GetLastError() u32;
}

/// Captures the calling thread's current `errno` as an [`IoError`] for `op`.
@platform(!windows)
pub fn last_error(op: IoOp) IoError {
    return code_error(errno::errno(), op);
}
/// Captures the calling thread's `GetLastError()` code as an [`IoError`] for `op`.
@platform(windows)
pub fn last_error(op: IoOp) IoError {
    return code_error((unsafe GetLastError()) as i32, op);
}

/// Constructs an [`IoError`] for `op` from explicit native OS error code `code`.
pub const fn code_error(code: i32, op: IoOp) IoError {
    return IoError { kind: kind_of(code), code: code, op: op };
}

/// Constructs an `IoErrorKind::Unsupported` error for `op`.
pub const fn unsupported(op: IoOp) IoError {
    return IoError::new(IoErrorKind::Unsupported, op);
}

/// Returns `true` if the calling thread's current `errno` equals `EINTR`.
@platform(!windows)
pub fn interrupted() bool {
    return errno::errno() == EINTR;
}

/// Maps POSIX/WASI `errno` value `e` to its [`IoErrorKind`] category.
@platform(!windows)
pub const fn kind_of(e: i32) IoErrorKind {
    if e == ENOENT || e == ENOTDIR || e == ESRCH {
        return NotFound;
    }
    if e == EPERM || e == EACCES || e == EROFS {
        return PermissionDenied;
    }
    if e == EEXIST {
        return AlreadyExists;
    }
    if e == EINVAL || e == ENAMETOOLONG || e == ELOOP || e == EISDIR || e == EBADF || e == EXDEV || e == ECHILD {
        return InvalidInput;
    }
    if e == EAGAIN || e == EWOULDBLOCK || e == EINPROGRESS {
        return WouldBlock;
    }
    if e == EINTR {
        return Interrupted;
    }
    if e == ETIMEDOUT {
        return TimedOut;
    }
    if e == ENOMEM {
        return OutOfMemory;
    }
    if e == EMFILE || e == ENFILE || e == ENOSPC || e == EFBIG || e == E2BIG || e == EMLINK {
        return LimitExceeded;
    }
    if e == ENOSYS || e == ENOTSUP || e == EOPNOTSUPP || e == EAFNOSUPPORT {
        return Unsupported;
    }
    if e == ECONNREFUSED {
        return Refused;
    }
    if e == ECONNRESET || e == ECONNABORTED {
        return Reset;
    }
    if e == EADDRINUSE || e == EADDRNOTAVAIL {
        return AddressInUse;
    }
    if e == ENETUNREACH || e == EHOSTUNREACH {
        return Unreachable;
    }
    if e == EPIPE || e == ENOTCONN {
        return Closed;
    }
    if e == ECANCELED {
        return Cancelled;
    }
    return Other;
}

/// Maps Win32 or Winsock error code `e` to its [`IoErrorKind`] category.
@platform(windows)
pub fn kind_of(e: i32) IoErrorKind {
    return switch e {
        2 | 3 | 15 | 53 | 67 | 126 | 127 | 161 | 267 => NotFound,
        5 | 19 | 32 | 33 | 1314 | 10013 => PermissionDenied,
        80 | 183 => AlreadyExists,
        6 | 17 | 87 | 123 | 206 | 4390 | 10022 => InvalidInput,
        8 | 14 => OutOfMemory,
        4 | 112 | 1450 | 10024 | 10055 => LimitExceeded,
        50 | 120 | 10043 | 10045 | 10047 => Unsupported,
        258 | 1460 | 10060 => TimedOut,
        995 | 1223 => Cancelled,
        10004 => Interrupted,
        232 | 10035 | 10036 => WouldBlock,
        10061 => Refused,
        10053 | 10054 => Reset,
        10048 | 10049 => AddressInUse,
        10051 | 10065 | 11001 => Unreachable,
        109 | 10057 | 10058 => Closed,
        _ => Other,
    };
}
