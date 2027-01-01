// RFC 1951 DEFLATE compression and decompression (`std::compress::deflate`).
// Re-exports compile-time tables (`tables`), libdeflate-grade decompressor (`inflate`),
// and multi-level compressor (`deflate_enc`) supporting compression levels `0..=12`.
import std::compress::deflate::deflate_enc as *;
import std::compress::deflate::inflate as *;
import std::compress::deflate::tables as *;
