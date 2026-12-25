// Shared version constant and error types for the public Compiler API (`api::*`).
// Every fallible API operation returns `Result<T, ApiError>` with a stable `Code` and optional span.

/// Packed `(major << 16) | minor` version of the Compiler API.
pub const API_VERSION: u32 = 0 << 16 | 1;

/// Machine-readable error category returned by Compiler API operations.
@derive(Eq, Format)
pub enum Code {
    /// Caller supplied an out-of-range, malformed, or unknown argument or path.
    InvalidArgument,
    /// Handle references a module, symbol, or workspace revision superseded by a later edit or close.
    StaleHandle,
    /// Handle belongs to a different session or workspace than the target of the call.
    WrongWorkspace,
    /// Operation stopped because the caller's `CancelToken` was triggered.
    Cancelled,
    /// Operation exceeded its wall-clock `deadline_ns` budget.
    Deadline,
    /// Result or input exceeded a configured size, frame, or page limit.
    Limit,
    /// Underlying `FileProvider` or host filesystem operation returned an `IoError`.
    Io,
    /// Source text failed lexing or parsing.
    ParseFailed,
    /// Type checking, name resolution, or borrow/ownership checking failed.
    SemanticFailed,
    /// Post-lowering IR, LIR, or backend artifact verification failed.
    VerificationFailed,
    /// User-supplied analysis plugin or build hook reported an error or invalid output.
    PluginFailed,
    /// Framed JSON tool-server request was malformed or violated the wire protocol.
    ProtocolFailed,
    /// API callback re-entered a non-reentrant session or analysis engine.
    ReentrantCall,
    /// Query requires a checked snapshot, but the session has unchecked inputs.
    NotChecked,
    /// Requested target, backend, or protocol feature is not supported by this build.
    UnsupportedCapability,
    /// Plugin, backend, or protocol client reported an incompatible API version.
    VersionMismatch,
    /// Unexpected compiler invariant violation inside the API layer.
    Internal,
}

/// Structured error returned by Compiler API calls, optionally pinned to a file byte range or `IoError`.
pub struct ApiError {
    /// Machine-readable error category.
    pub code: Code,
    /// Human-readable diagnostic text describing the failure.
    pub message: String,
    /// UTF-8 file path associated with the error, or empty when unlocated.
    pub file: String,
    /// Inclusive UTF-8 byte offset of the error start in `file` (`0` when unlocated).
    pub start: u32,
    /// Exclusive UTF-8 byte offset of the error end in `file` (`0` when unlocated or point-located).
    pub end: u32,
    /// Underlying `IoError` when `code == Code::Io`; `None` otherwise.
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
