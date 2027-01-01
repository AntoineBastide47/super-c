// Shared error types, decompression limits, and compression level presets for `std::compress`.
// Every codec returns `CompressError` on malformed, truncated, or over-limit streams; streaming
// adapters convert it to `IoError` preserving `InvalidData`, `UnexpectedEnd`, and `LimitExceeded`.

/// Category of a compression or decompression failure.
@derive(Copy, Eq, Format)
pub enum CompressErrorKind {
    InvalidHeader, /// magic bytes, version, flags, or header checksum failed validation
    CorruptData, /// malformed bitstream, Huffman tree, back-reference, or block syntax
    ChecksumMismatch, /// trailing CRC-32, Adler-32, or XXH32 digest did not match decompressed bytes
    UnexpectedEof, /// input ended before completing the required frame, block, or trailer
    OutputLimitExceeded, /// decompressed output would exceed the configured safety limit
    UnsupportedFeature, /// valid format feature not supported by this decoder (for example preset dictionary)
    InvalidInput, /// caller supplied an invalid option, level, or buffer size
    BufferTooSmall, /// fixed-size output buffer cannot hold the encoded or decoded result
}

/// Structured error returned by `std::compress` encoders and decoders.
@derive(Copy, Eq, Format, ErrorSource)
pub struct CompressError {
    pub kind: CompressErrorKind, /// machine-branchable failure category
    pub offset: usize, /// byte offset in input (or output for size limits) where failure occurred
}

extend CompressError {
    /// Construct a [`CompressError`] at byte offset `offset`.
    pub const fn new(kind: CompressErrorKind, offset: usize) CompressError {
        return CompressError { kind: kind, offset: offset };
    }

    /// Convert `self` into a standard [`IoError`] for [`Reader`] and [`Writer`] adapters.
    pub const fn to_io_error(self: &CompressError, op: IoOp) IoError {
        let k = switch self.kind {
            CompressErrorKind::UnexpectedEof => IoErrorKind::UnexpectedEnd,
            CompressErrorKind::OutputLimitExceeded => IoErrorKind::LimitExceeded,
            CompressErrorKind::UnsupportedFeature => IoErrorKind::Unsupported,
            CompressErrorKind::InvalidInput => IoErrorKind::InvalidInput,
            _ => IoErrorKind::InvalidData,
        };
        return IoError::new(k, op);
    }
}

/// Default maximum decompressed output size (`256 MiB`) enforced by bounded decode helpers.
pub const DEFAULT_MAX_OUTPUT_SIZE: usize = 256 * 1024 * 1024;

/// Safety limits applied while decompressing untrusted input streams.
@derive(Copy, Eq, Format)
pub struct DecodeLimits {
    pub max_output_size: usize, /// maximum permitted decompressed byte count (`0` means unlimited)
}

extend DecodeLimits {
    /// Default limits capping decompressed output at [`DEFAULT_MAX_OUTPUT_SIZE`] (`256 MiB`).
    pub const fn default_limits() DecodeLimits {
        return DecodeLimits { max_output_size: DEFAULT_MAX_OUTPUT_SIZE };
    }

    /// Limits permitting unbounded output size (for trusted inputs only).
    pub const fn unlimited() DecodeLimits {
        return DecodeLimits { max_output_size: 0 };
    }

    /// Limits capping decompressed output at `max_bytes`.
    pub const fn with_max_output(max_bytes: usize) DecodeLimits {
        return DecodeLimits { max_output_size: max_bytes };
    }

    /// Return `true` if `size` exceeds `self.max_output_size` (when nonzero).
    @always_inline
    pub const fn exceeds(self: &DecodeLimits, size: usize) bool {
        return self.max_output_size != 0 && size > self.max_output_size;
    }
}

extend DecodeLimits as Default {
    pub const fn default() DecodeLimits {
        return DecodeLimits::default_limits();
    }
}
