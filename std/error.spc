// Owned error values (`Error`), causal chains (`ErrorSource`, `ErrorSources`), and shared I/O
// failure types (`Unit`, `IoError`, `IoErrorKind`, `IoOp`, `Caller`).
// Causal chains walk nearest-cause-first in O(1) per step; callers branch on `Error.code` or
// `IoError.kind` rather than formatted error text.

/// Owned error holding an integer code, message string, and optional wrapped cause.
pub struct Error {
    pub code: i32, /// numeric error code
    message: String,
    source: Option<Box<Error>>,
}

/// Interface for errors that may wrap a lower-level [`Error`] cause.
///
/// [`ErrorSource::source`] defaults to `None`, so leaf errors conform via `@derive(ErrorSource)`.
pub interface ErrorSource: Format {
    /// Return the directly wrapped cause error, or `None` for a leaf error.
    fn source(self: &Self) Option<&Error> {
        return None;
    }

    /// Return an iterator over wrapped causes below `self`, nearest first (excluding `self`).
    fn sources(self: &Self) ErrorSources {
        return ErrorSources { next: self.source() };
    }
}

/// Iterator over the causal chain returned by [`ErrorSource::sources`], nearest cause first.
pub struct ErrorSources<'a> {
    pub(package) next: Option<&'a Error>,
}

extend Error {
    /// Create an error with `code` and a copy of `message`.
    pub fn new(code: i32, message: str) Error {
        return Error { code: code, message: String::from_str(message), source: None };
    }

    /// Create an error taking ownership of `message` without copying bytes.
    pub const fn from_string(code: i32, message: String) Error {
        return Error { code: code, message: message, source: None };
    }

    /// Create an error wrapping `source` as its causal error (boxes `source` on the heap).
    pub fn with_source(code: i32, message: str, source: Error) Error {
        return Error { code: code, message: String::from_str(message), source: Some(Box::new(source)) };
    }

    /// Borrow the error message text.
    pub const fn message(self: &Error) &String {
        return &self.message;
    }
}

extend Error as Clone {
    pub fn clone(self: &Error) Error {
        return Error { code: self.code, message: self.message.clone(), source: self.source.clone() };
    }
}

extend Error as Format {
    pub fn fmt(self: &Error) String {
        let mut out = String::from_str("Error(");
        out.push_i64(self.code);
        out.push_str(": ");
        out.push_string(&self.message);
        out.push_str(")");
        return out;
    }
}

extend Error as ErrorSource {
    pub fn source(self: &Error) Option<&Error> {
        return switch &self.source {
            Some(b) => Some(b),
            None => Option::<&Error>::None,
        };
    }
}

extend<'a> ErrorSources<'a> as Iterator<&'a Error> {
    pub fn next(self: &mut ErrorSources<'a>) Option<&'a Error> {
        let cur = self.next;
        if let Some(e) = cur {
            self.next = e.source();
        }
        return cur;
    }
}

/// Zero-sized success value for operations that produce no data (e.g. `Result<Unit, IoError>`).
pub struct Unit {}

/// Platform-independent category of an I/O or OS failure; branch on this rather than [`IoError::code`].
@derive(Eq, Format)
pub enum IoErrorKind {
    Refused, /// connection refused by peer
    Unreachable, /// network unreachable or name resolution failed
    Reset, /// connection reset by peer
    AddressInUse, /// address or port already bound
    Closed, /// peer closed connection or handle is closed
    Other, /// unclassified OS error
    NotFound, /// path, file, or entity does not exist
    PermissionDenied, /// insufficient permissions
    AlreadyExists, /// target already exists
    InvalidInput, /// invalid argument rejected by operation
    InvalidData, /// malformed or undecodable input bytes
    UnexpectedEnd, /// stream ended before completing required read
    TimedOut, /// operation exceeded deadline
    Interrupted, /// signal interrupted call (retried internally by platform layer)
    WouldBlock, /// non-blocking operation cannot make immediate progress
    Unsupported, /// operation unavailable on this target
    OutOfMemory, /// memory allocation failed
    Cancelled, /// operation was cancelled
    LimitExceeded, /// size, count, or descriptor limit exceeded
}

/// Operating-system or I/O operation that produced an [`IoError`].
@derive(Eq, Format)
pub enum IoOp {
    Other, /// unclassified operation
    Open, /// open file or handle
    Close, /// close file or handle
    Read, /// read bytes
    Write, /// write bytes
    Seek, /// reposition stream offset
    Sync, /// flush file data or metadata
    Stat, /// query file metadata
    ReadDir, /// read directory entries
    CreateDir, /// create directory
    RemoveDir, /// remove directory
    Unlink, /// remove file or link
    Rename, /// rename or move path
    Link, /// create hard link
    Symlink, /// create symbolic link
    ReadLink, /// read symbolic link target
    RealPath, /// canonicalize path
    SetPermissions, /// change file permissions
    SetTimes, /// change file timestamps
    Lock, /// acquire file lock
    Unlock, /// release file lock
    Spawn, /// spawn child process
    Wait, /// wait for child process
    Kill, /// signal or terminate process
    Pipe, /// create pipe
    ExePath, /// query current executable path
    CurrentDir, /// query current working directory
    SetCurrentDir, /// change current working directory
    TempDir, /// query temporary directory path
    SetEnv, /// set environment variable
    UnsetEnv, /// remove environment variable
    Entropy, /// read OS cryptographic entropy
    Reserve, /// reserve virtual memory range
    Commit, /// commit virtual memory pages
    Protect, /// change virtual memory protection
    Release, /// release virtual memory range
    Advise, /// issue virtual memory advice
    ThreadCreate, /// create OS thread
    ThreadJoin, /// join OS thread
    Signal, /// configure or send OS signal
    Socket, /// create network socket
    Connect, /// connect socket
    Bind, /// bind socket address
    Listen, /// listen for incoming connections
    Accept, /// accept incoming connection
    Send, /// send socket data
    Recv, /// receive socket data
    Resolve, /// resolve network address or host
    Poll, /// poll readiness events
    LoadLibrary, /// load shared library
    Symbol, /// resolve dynamic library symbol
    GetEnv, /// read environment variable
    ThreadLocal, /// access thread-local storage
    ProcessId, /// query process identifier
    ResourceUsage, /// query process resource usage
    SetLimit, /// configure process resource limit
}

/// Structured I/O or OS error combining a portable [`IoErrorKind`], native error code, and [`IoOp`].
@derive(Eq, Format, ErrorSource)
pub struct IoError {
    pub kind: IoErrorKind, /// portable failure category
    pub code: i32, /// native `errno`, Win32, or Winsock code (0 if none)
    pub op: IoOp, /// operation that failed
}

extend IoError {
    /// Construct an [`IoError`] with `code` set to 0.
    pub const fn new(kind: IoErrorKind, op: IoOp) IoError {
        return IoError { kind: kind, code: 0, op: op };
    }

    /// Return the portable [`IoErrorKind`].
    pub const fn kind(self: &IoError) IoErrorKind {
        return self.kind;
    }
}

/// Call-site source location supplied implicitly to a trailing parameter of `@caller_location` functions.
@derive(Copy, Eq)
pub struct Caller {
    pub file: str<'static>, /// source file path
    pub line: u32, /// 1-based line number
    pub col: u32, /// 1-based column number
}

extend Caller as Clone {
    pub const fn clone(self: &Caller) Caller {
        return *self;
    }
}

extend Caller {
    /// Construct a [`Caller`] from explicit file path, line, and column.
    pub const fn new(file: str<'static>, line: u32, col: u32) Caller {
        return Caller { file: file, line: line, col: col };
    }
}

extend Caller as Format {
    pub fn fmt(self: &Caller) String {
        let mut out = String::from_str(self.file);
        out.push_byte(b':');
        out.push_u64(self.line);
        out.push_byte(b':');
        out.push_u64(self.col);
        return out;
    }
}
