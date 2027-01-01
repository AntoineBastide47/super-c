# SIMD JSON Parsing and Serialization: Super-C against simdjson, Glaze, yyjson, Rust sonic-rs, Go sonic, and Python orjson

`run.sh` generates six deterministic JSON datasets into a temporary directory, builds every available
SIMD lane with full release optimizations and whole-program LTO (C/C++ `-O3 -flto=full` with
`-mcpu=native`/`-march=native`, Rust `--release` with `lto = "fat"` and `codegen-units = 1`, Super-C
`--profile=release`), validates that every lane produces the
**exact same `u64` checksum** on each workload, measures kernel Peak RSS (`wait4`) per lane in isolated
single-dataset runs, and prints throughput tables in **MB/s** (median and peak across warm rounds).

## Workloads

| Workload | Shape | Default size | What it tests |
| --- | --- | --- | --- |
| `metrics` | JSON array of `40,000` flat `MetricPoint` objects (`id`, `ts`, `host_id`, `val`, `delta`, `ok`) | ~3.2 MB | Stage 1 SIMD, DOM/Tape, Arena DOM, On-Demand, schema-specialized typed decode, direct-to-`SoA`, parallel array DOM |
| `nested` | JSON array of `4,000` nested objects with escaped UTF-8 strings (`\"`, `\n`, `\u00e9`), string arrays, int arrays, and nested sub-objects | ~0.6 MB | Escape unescaping, UTF-8 validation, heterogeneous Tape/Arena DOM, nested typed structs |
| `ndjson` | `80,000` newline-delimited `MetricPoint` JSON lines | ~6.3 MB | Streaming JSONL/NDJSON (single-core `iterate_many` vs multi-core parallel typed, SoA, and Arena DOM parsing) |
| `geo_floats` | GeoJSON-like feature array (`3,000` features with 6-decimal coordinate arrays, negative floats, and metadata) | ~1.6 MB | Dense multi-digit floating-point parsing (`Eisel-Lemire` + 2-word SWAR decimal fast path) and nested float arrays |
| `social_utf8` | Social-feed posts (`1,500` posts with CJK/accented/emoji UTF-8 text, `\n`/`\"`/`\u` escapes, and tag arrays) | ~0.4 MB | Escape-heavy string unescaping, multi-byte UTF-8 validation, and string-slab allocation |
| `catalog_pretty` | 2-space pretty-printed product catalog (`1,000` indented objects with specs, variants, and nulls) | ~0.24 MB | Whitespace-dense indented JSON parsing (`skip_ws_fast`, shape-sharing across formatted keys) |
| `serialize` | Re-serializing `40,000` `MetricPoint` records (typed, parallel, Arena DOM, Tape DOM, and pretty-printed) to RFC 8259 JSON | ~3.2 MB | Dragonbox / `zmij` float formatting, integer formatting, string escaping, DOM/pretty/parallel serialization |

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
