// High-performance pure Super-C compression suite (`std::compress`).
// Re-exports shared errors and hardware-accelerated checksums (`crc32`, `adler32`, `xxh32`, `xxh64`)
// and provides one-shot entry points for LZ4, DEFLATE (RFC 1951), zlib (RFC 1950), gzip (RFC 1952),
// and Zstandard (RFC 8878). Import submodules directly for streaming, levels, dicts, and parallel APIs.
import std::compress::checksum as *;
import std::compress::error as *;
import std::compress::deflate as deflate;
import std::compress::gzip as gzip;
import std::compress::lz4 as lz4;
import std::compress::zlib as zlib;
import std::compress::zstd as zstd;

/// Compress `src` into an LZ4 Frame (v1.6.4) using default fast settings.
pub fn lz4_compress(src: []u8) Vector<u8> {
    return lz4::compress_frame(src);
}

/// Decompress an LZ4 Frame `src` enforcing [`DEFAULT_MAX_OUTPUT_SIZE`].
pub fn lz4_decompress(src: []u8) Result<Vector<u8>, CompressError> {
    return lz4::decompress_frame(src);
}

/// Compress `src` into a raw RFC 1951 DEFLATE stream at default level 6.
pub fn deflate_compress(src: []u8) Vector<u8> {
    return deflate::compress(src);
}

/// Decompress a raw RFC 1951 DEFLATE stream `src` enforcing [`DEFAULT_MAX_OUTPUT_SIZE`].
pub fn deflate_decompress(src: []u8) Result<Vector<u8>, CompressError> {
    return deflate::decompress(src);
}

/// Compress `src` into an RFC 1950 zlib stream at default level 6.
pub fn zlib_compress(src: []u8) Vector<u8> {
    return zlib::compress(src);
}

/// Decompress an RFC 1950 zlib stream `src` enforcing [`DEFAULT_MAX_OUTPUT_SIZE`].
pub fn zlib_decompress(src: []u8) Result<Vector<u8>, CompressError> {
    return zlib::decompress(src);
}

/// Compress `src` into an RFC 1952 gzip stream at default level 6.
pub fn gzip_compress(src: []u8) Vector<u8> {
    return gzip::compress(src);
}

/// Decompress an RFC 1952 gzip stream (including concatenated multi-member streams) enforcing [`DEFAULT_MAX_OUTPUT_SIZE`].
pub fn gzip_decompress(src: []u8) Result<Vector<u8>, CompressError> {
    return gzip::decompress(src);
}

/// Compress `src` into an RFC 8878 Zstandard frame at default level 3.
pub fn zstd_compress(src: []u8) Vector<u8> {
    return zstd::compress(src);
}

/// Decompress an RFC 8878 Zstandard stream (including concatenated and skippable frames) enforcing [`DEFAULT_MAX_OUTPUT_SIZE`].
pub fn zstd_decompress(src: []u8) Result<Vector<u8>, CompressError> {
    return zstd::decompress(src);
}
