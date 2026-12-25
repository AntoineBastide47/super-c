// Shared version constant and error types for the public Compiler API (`api::*`).
// Every fallible API operation returns `Result<T, ApiError>` with a stable `Code` and optional span.

/// Packed `(major << 16) | minor` version of the Compiler API.
pub const API_VERSION: u32 = 0 << 16 | 1;

/// Machine-readable error category returned by Compiler API operations.
@derive(Eq, Format)
pub enum Code {
    InvalidArgument,
    StaleHandle,
    WrongWorkspace,
    Cancelled,
    Deadline,
    Limit,
    Io,
    ParseFailed,
    SemanticFailed,
    VerificationFailed,
    PluginFailed,
    ProtocolFailed,
    ReentrantCall,
    NotChecked,
    UnsupportedCapability,
    VersionMismatch,
    Internal,
}

/// Structured error returned by Compiler API calls, optionally pinned to a file byte range or `IoError`.
pub struct ApiError {
    pub code: Code,
    pub message: String,
    pub file: String,
    pub start: u32,
    pub end: u32,
    pub io: Option<IoError>,
}

extend ApiError {
    /// Construct an unlocated error with category `code` and diagnostic `message`.
    pub fn new(code: Code, message: str) ApiError {
        return ApiError { code: code, message: String::from_str(message), io: None };
    }

    /// Construct an error pinned to byte range `[start, end)` in `file`.
    pub fn at(code: Code, message: str, file: str, start: u32, end: u32) ApiError {
        return ApiError {
            code: code,
            message: String::from_str(message),
            file: String::from_str(file),
            start: start,
            end: end,
            io: None,
        };
    }

    /// Wrap a file provider `IoError` for `file` under `Code::Io`.
    pub fn io(cause: IoError, file: str) ApiError {
        return ApiError {
            code: Io,
            message: String::from_str("the file provider failed"),
            file: String::from_str(file),
            io: Some(cause),
        };
    }
}
