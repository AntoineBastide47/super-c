// High-speed LZ4 compression and decompression library for Super-C (`std::compress::lz4`).
// Re-exports raw LZ4 block fast/HC codecs (`block`), reusable `Lz4Compressor`, LZ4 Frame v1.6.4
// one-shot and multi-core parallel codecs, and streaming `Lz4Encoder`/`Lz4Decoder` (`frame`).
import std::compress::lz4::block as *;
import std::compress::lz4::frame as *;
