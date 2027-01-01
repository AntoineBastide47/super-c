# Compression Benchmark: Super-C `std::compress` vs `liblz4`, `libzstd`, `libdeflate`, `zlib-ng`, and `zlib`

`run.sh` builds a deterministic ~8.1 MiB mixed Silesia-style corpus (`std/**/*.spc` source code,
structured JSON records, and a 3 MiB slice of the compiled executable), builds Super-C
(`--profile=release --target-cpu=native`) and every available C library (`-O3 -mcpu=native -flto=full`
with reusable compressor/decompressor contexts), verifies exact FNV-64 round-trip checksum agreement
across every lane, measures isolated OS Peak RSS (`wait4`), and prints grouped throughput tables in
**MB/s**.

## Coverage

- **Checksums:** `crc32`, `adler32`, `xxh32`, `xxh64`
- **LZ4:** block fast (comp/decomp), block HC-9 (comp/decomp), frame (comp/decomp), parallel frame (default & 256 KiB blocks)
- **DEFLATE / gzip / zlib:** raw DEFLATE L1/L6/L9/L12 + inflate, gzip L6 (comp/decomp) + parallel gzip L1/L6, zlib L6 (comp/decomp)
- **Zstandard:** L1/L3/L6/L9/L19 (comp/decomp) + parallel Zstd L1/L3 (matching core count and 512 KiB job chunks in `libzstd`)

## Running

```sh
sh bench/compare/compress/run.sh
ITERS=25 sh bench/compare/compress/run.sh
SUPERC=path/to/super-c sh bench/compare/compress/run.sh
```
