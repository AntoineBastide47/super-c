// High-performance RFC 8878 Zstandard compression and decompression library (`std::compress::zstd`).
// Re-exports constants (`tables`), RFC 8878 decoder (`dec`) with dictionary and streaming support,
// and multi-level encoder (`enc`) supporting levels `1..=19`, streaming I/O, and multi-core parallel frames.
import std::compress::zstd::enc as *;
import std::compress::zstd::dec as *;
import std::compress::zstd::tables as *;
