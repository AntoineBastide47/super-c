# SIMD JSON Parsing and Serialization: Super-C against simdjson, Glaze, yyjson, Rust sonic-rs, Go sonic, and Python orjson

`run.sh` generates three deterministic JSON datasets into a temporary directory, builds every available
SIMD lane with full release optimizations (`-O3`/`--release`/`release`), validates that every lane produces the
**exact same `u64` checksum** on each workload, measures kernel Peak RSS (`wait4`) per lane in isolated
single-dataset runs, and prints throughput tables in **MB/s** (median and peak across warm rounds).

## Workloads

| Workload | Shape | Default size | What it tests |
| --- | --- | --- | --- |
| `metrics` | JSON array of `40,000` flat `MetricPoint` objects (`id`, `ts`, `host_id`, `val`, `delta`, `ok`) | ~3.4 MB | Stage 1 SIMD, DOM/Tape, On-Demand, schema-specialized typed decode, direct-to-`SoA` |
| `nested` | JSON array of `4,000` nested objects with escaped UTF-8 strings (`\"`, `\n`, `\u00e9`), string arrays, int arrays, and nested sub-objects | ~0.8 MB | Escape unescaping, UTF-8 validation, heterogeneous DOM/Tape, nested typed structs |
| `ndjson` | `80,000` newline-delimited `MetricPoint` JSON lines | ~6.8 MB | Streaming NDJSON (single-core `iterate_many` vs multi-core parallel parsing) |
| `serialize` | Re-serializing `40,000` `MetricPoint` structs to compact RFC 8259 JSON | ~3.4 MB | Dragonbox / `zmij` float formatting, integer formatting, string escaping |

## Checksum Contract

Every lane reads the input file once into memory before timing. Inside each timed round it parses (or
serializes) the full payload and computes a deterministic 64-bit wrapping checksum over every field of
every record. Any lane whose checksum disagrees with the reference checksum is marked **FAILED** and
`run.sh` exits nonzero.

Serialize lanes re-parse their emitted JSON once outside the timed loop to verify round-trip fidelity
against the exact same `metrics` checksum.

## Running

```sh
bench/compare/json/run.sh
ITERS=30 bench/compare/json/run.sh
SUPERC=path/to/super-c bench/compare/json/run.sh
```

Unavailable toolchains or C/C++ libraries are reported as skipped, never silently omitted.
