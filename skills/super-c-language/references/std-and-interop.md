# Standard Library Highlights and Interop Pointers

## Interop, Testing, and Concurrency

- **C FFI (`extern "C"`, header types, `@link`, `str`/NUL, variadics, `bindgen`):** see `super-c-ffi`.
- **Testing (`@test`, `@test_init`/`@test_free`, `assert_eq`, runner):** see `super-c-testing` and `super-c-test-design`.
- **Concurrency (`launch`, coroutines, `Arc`, `Mutex`, `Channel`, `select`, `parallel for`):** see `super-c-concurrency`.

## Standard Library Highlights

| Type | Description |
|------|-------------|
| `String` | Owned growable UTF-8 string |
| `str` | Borrowed string view (non-NUL-terminated except a literal, whose C spelling ends in a NUL; print via `%.*s`, or `.to_string()` then `String::cstr()`) |
| `Vector<T>` | Growable array |
| `StaticVector<T, const N: usize>` | Fixed-capacity inline stack vector (`std/static_vector.spc`, prelude; no heap allocation, conditional `Free`, `push`/`insert` panic past `N`) |
| `Box<T>` | Heap-allocated single value |
| `Option<T>` | `Some(x)` / `None`, bare or qualified (`Option::Some(x)`), in values and patterns |
| `Result<T, E>` | `Ok(T)` or `Err(E)` |
| `Map<K, V, A = Global, S = DefaultHash>` | Hash map; `S: BuildHasher` turns a key into its hash (`DefaultHash` is unkeyed and deterministic, `std::hash::keyed::KeyedHash` keyed); `Equivalent<K>` enables zero-allocation heterogeneous lookup/removal (`get_by`, `get_mut_by`, `contains_key_by`, `remove_by`); `entry(k)` (`or_insert`, `or_default`, `and_modify`, `Occupied`/`Vacant`), `get_or_insert`, `get_or_insert_with`, `iter()`, `iter_mut()`, `keys()`, `values()`, `drain()`, `retain`; the cursors borrow the map, double-ended with an exact `size_hint` |
| `Set<T, A = Global, S = DefaultHash>` | Hash set; `Equivalent<T>` heterogeneous lookup/removal (`contains_by`, `get_by`, `remove_by`); `iter()` borrows it; `set_union`, `intersection`, `difference`, `symmetric_difference` iterate both sets lazily |
| `Array<T, N>` | Fixed-size const-generic array, a type distinct from `[T; N]`. `new()` needs `T: Default`; for raw pointers write `Array::<*mut T, N> {}` |
| `Slice<T>` / `SliceMut<T>` | Fat-pointer views, and the one implementation of the sequence algorithms `Vector`, `Array` and `StaticVector` reach through `as_slice()`/`as_mut_slice()`: `sort` (unstable), `sort_stable` (a scratch block of `len` elements; `_in(alloc)` names its allocator), `sort_stable_in_place` (no heap memory, a 4 KiB stack buffer; about 1.25x the time of `sort_stable` on large inputs), `select_nth_unstable`, the heap operations, `binary_search`, `partition_point`, `partition`, `partition_dedup`, `rotate_left`; comparators return a negative, zero or positive `i32`. A `SliceMut` method takes the view by value: it is reborrowed for the call and conflicts with a live element borrow |
| `(A, B)` ... 8 elements | Tuples (`Tuple2`..`Tuple8`, built by the compiler; access: `.0`, `.1`); `Eq`, `Ord` (lexicographic), `Hash`, `Clone`, `Default` and `Format` when every element has them |
| `Iterator<T>` / `DoubleEndedIterator<T>` | `next`, `size_hint` (bounds; equal bounds are an exact size), `next_back`; the adapters of the prelude `iter` module (`map`, `filter`, `take`, `skip`, `chain`, `rev`, `zip`, `enumerate`, `flat_map`, `step_by`, `peekable`, ..) and consumers (`fold`, `any`, `all`, `find`, `min`, `max`, `collect`, `try_collect`, ..) are free functions; a `Range<T>` of a builtin integer is a double-ended iterator |
| `Hash` / `Hasher` / `BuildHasher` | One method, `hash_into(h)`: feeds the value into a `Hasher` (derived: field by field, consistent only with the derived `Eq`; a type that writes its own `eq` must write `hash_into`, else a static assertion stops the build). Conforming is explicit (`@derive(Hash)`): interior-mutable types (`Cell`, `RefCell`, atomics, locks) are not `Hash`. `hash(&v)` is the prelude's 64-bit hash (`DefaultHasher`), the one `DefaultHash` maps use |
| `Arc<T>` / `arc::Weak<T>` | Atomic reference counting; `downgrade`, `Weak::upgrade`, `get_mut`, `try_unwrap` |
| `Mutex<T>` / `RwLock<T>` | Synchronization |
| `Channel<T>` | Bounded/unbounded channels |
| `Unit` | The zero-sized success value of a status-only operation (`Result<Unit, IoError>`) |
| `Caller` | Prelude call-site location (`file`, `line`, `col`, `Format`; `std/error.spc`), populated automatically for trailing `@caller_location` parameters |
| `IoError` | `kind: IoErrorKind` (the stable category), `code` (the native error number, 0 when none), `op: IoOp` (the failed operation) |
| `Reader` / `Writer` | `read(buf) Result<usize, IoError>`, `write(bytes) Result<usize, IoError>`: `Ok(n)` once a byte moved, a fault after a partial transfer on the next call, `Ok(0)` from `read` only at the end or for an empty buffer |
| `TryFrom<T>` / `TryInto<T>` | Fallible conversion with an associated `type Error`; `x.try_into()` returns `Result<U, U::Error>` |
| `Len` / `SeqIndex<T, S>` / `MatchView` | Prelude pattern-matching interfaces: `Len::len(&self) usize`, blanket `SeqIndex<T, S>: Index<T, S> + Len` (drives slice patterns on slices, `Vector`, `Array`, `StaticVector`, `Deque`, `RingBuffer`, `String`, `str`, and user types), and `MatchView` (`type View; fn view(&self) Self::View;`, drives custom views in `switch`, `if let`, `while let`, and `matches`) |
| `std::time`, `std::net` | Durations, deadlines and task-aware `sleep`; task-aware TCP and UDP |
| `std::fs` | Capability-scoped directory handle `DirCap` (`open`, `open_read`, `open_write`, `create_new`, `open_dir`, `create_dir`, `remove_file`, `remove_dir`, `exists`, `read_to_bytes`, `read_to_string`, `write_all`); enforces confinement against `..`, absolute paths, and symlink escapes |
| `std::numa` | NUMA topology, placement, and policies (`node_count`, `node_of`, `current_cpu`, `current_node`, `pin_thread_to_node`, `pin_thread_to_cpu`, `pin_thread_to_cpus`, `MemPolicy` (`Default`, `Preferred`, `Bind`, `Interleave`), `alloc_on_node`/`free_on_node`, `alloc_with_policy`/`free_with_policy`/`set_memory_policy`, `NumaBuffer<T>` (`new_with_policy`, `new_zeroed_with_policy`), `Replicated<T>`, `copy_parallel`/`fill_parallel` with non-temporal streaming chunks at `>= 512 KiB` on non-Apple targets and `memcpy`/`memset` on `macos \| ios`, plus `copy_non_temporal`/`fill_non_temporal`); direct Linux syscalls + sysfs, single-node fallback elsewhere |
| `std::cpu::topology` | Tier-1 allocation-free cache and core topology query (`CpuTopology`, `CacheLevel`, `SiblingGroup`, `topology`, `logical_cores`, `physical_cores`, `performance_cores`, `cache_line_size`, `llc_bytes`, `llc_bytes_per_core`, `parse_size_text`, `parse_cpu_list`); macOS/iOS `sysctlbyname` (including `hw.perflevel0` P-core counts), Linux/Android sysfs, Windows `GetLogicalProcessorInformationEx`, Wasm fallback |
| `std::text::utf16` | `encode`, `encode_into`, `decode` between UTF-8 and UTF-16 code units, with the offset of ill-formed input |
| `std::patch` | Generative struct helpers: `Patch<T>` (each field of `T` as `Option`, with `empty`, `is_empty`, `apply`, `merge`), `patch_from`, `apply_ref`, and `Projected<T>` (fields carrying `@reflect(project)`) |
| `std::wire` | Reflection-derived `Encode`/`Decode` RFC 8259 JSON (direct-write `JsonWriter`, 4-digit LUT + Dragonbox floats, Eisel-Lemire/SWAR numbers, SIMD strings, single-pass `to_json_pretty`/`encode_json_pretty_into`, fast-prim struct/array codecs) and little-endian binary wire codecs (`to_json`, `to_json_pretty`, `from_json`, `to_bytes`, `from_bytes`, `@reflect(rename/skip/default)`); covers `SmallMap`, `Map`, `BTreeMap`, `Set`, `BTreeSet`, `Unit`, `std::json::Value`, `ArenaDoc`, `RawNumber`, and `RawJson`; rejects `Secret<T>`, raw pointers, function pointers, and unions at compile time |
| `std::json` | High-performance SIMD RFC 8259 JSON (`std/json/json.spc`): Stage 1 SIMD, single-pass Tape DOM, zero-copy On-Demand, owned `Value` and mutable shape-sharing `ArenaDoc`, direct-to-`SoA<T>`, JSONL/streaming I/O, RFC 6901/7396/6902 pointer/patch, relaxed JSONC/JSON5, raw token preservation, and P-core parallel parse/serialize (see `JSON (std::json)` below) |
| `std::compress` | High-performance compression (`std/compress/compress.spc`): `lz4` (`block` fast + HC levels 3..=12 + prefix dict, `frame` v1.6.4 serial/parallel + `Lz4Encoder`/`Lz4Decoder`), `deflate` (RFC 1951 levels 0..=12 + reusable `DeflateCompressor`/`InflateDecompressor`), `zlib` (RFC 1950 one-shot/reusable/`ZlibEncoder`/`ZlibDecoder`), `gzip` (RFC 1952 one-shot/reusable/multi-member/`compress_parallel`/`GzipEncoder`/`GzipDecoder`), `zstd` (RFC 8878 levels 1..=19, raw/formatted `ZstdDict`, `ZstdCompressor`/`ZstdDecompressor`, `ZstdEncoder`/`ZstdDecoder`, `compress_parallel`), `checksum` (`crc32`, SIMD `adler32`, `xxh32`/`Xxh32`, `xxh64`/`Xxh64`), `lz` (SWAR `match_len` + SIMD match copies), and `error` (`CompressError`, `DecodeLimits`) |
| `std::collections` | `deque::Deque`, `deque::RingBuffer`, `heap::BinaryHeap` with `heap::Reverse`, `btree::BTreeMap` and `BTreeSet`, `small_map::SmallMap` (inline stack array up to `N`, spilling to one heap slab), `hive::Hive` (stable addresses through `HiveHandle`), `bits::BitSet`, `BitVec` and `BitField`, `mdspan::MdSpan` and `MdSpanMut`, `packed::PackedEnums` (enum values stored at the size of their own variant, read in order), `soa::SoA`, `SoASlice`, `SoASliceMut`, `SoAArray`, `AoSoA` (columnar and tiled layouts over a struct `T`); each module's header states its complexity, invalidation and allocator use |
| `std::alloc` | `Arena` (`with_max_chunk`/`with_max_chunk_in` cap chunk growth; `ArenaAlloc::reclaim_tail` returns unused tail bytes to the bump pointer), `Pool` and `NoAlloc` (C++ `<memory_resource>`): an owning resource and a `Copy` handle that implements `Allocator`; `Stack`, a zero-sized allocator like `Global` over a region of the running task, neither `Send` nor `Sync` (`Vector::<T, Stack>::new()`); `std::parallel::pool::SyncPool` is the shared pool. `Global::trim()` drains cross-thread slab caches, unmaps fully empty 4 MiB arenas, and decommits remaining idle native slabs back to the OS on macOS, Linux, and Windows (`sc_lk_trim`, plus glibc's `malloc_trim` on Linux); `Global::decommit_tail(ptr, keep_bytes, cap_bytes)` releases unused physical tail pages of a large `> 64 KiB` `Global` allocation without freeing its virtual memory (`sc_lk_decommit_tail`; `MAP_FIXED` anonymous replacement with `MADV_FREE_REUSABLE` fallback on macOS/iOS, no-op on wasm and blocks `<= 64 KiB`). `Allocator::alloc` and `realloc` require a size of at most `isize::MAX` and ensure a result that is not null: an allocator that cannot serve a request aborts or panics (`Global` aborts, and takes 1 byte for a request of 0). The prelude's `array_bytes::<T>(n)` and `alloc_size(n)` give a size that meets the requirement, or panic |
| `std::mem` | `layout::Layout`, `cache` (`CACHE_LINE_SIZE`, `DESTRUCTIVE_INTERFERENCE_SIZE`, `CONSTRUCTIVE_INTERFERENCE_SIZE`, `CachePadded<T>`), `ptr` (unaligned and raw copies, `bit_cast`), `endian` (byte-order reads and writes), `cell::Cell`, `RefCell`, `OnceCell`, `rc::Rc` and `rc::Weak`, `volatile` (volatile access, zeroization, `Locality`, `prefetch_read`/`prefetch_write`, `read_nontemporal`/`write_nontemporal`, `copy_non_temporal`/`fill_non_temporal`, `copy_non_temporal_slice`/`fill_non_temporal_slice`, `sfence`) |
| `std::crypto::secret` | `Secret<T>`, a value constant-time code computes on without revealing it by its timing, and its branch-free operations; the processor's SHA-256, SHA-512 and SHA-3 instructions over secret words, `@trusted` with the vendor's pseudocode (basics.md, Constant-Time Code) |
| `std::crypto::sha256` | `sha256` (FIPS 180-4, proved, constant-time) with the processor's SHA-256 instructions where the machine has them (arm64 FEAT_SHA256, x86-64 SHA-NI with SSE4.1; proved equal to the standard's rounds), `sha256_portable` without them: one digest. Also `mlkem`, `chacha20`, `poly1305`, `chacha20poly1305`, `x25519` |
| `std::crypto::sha512` | `sha512` (FIPS 180-4, proved, constant-time) with the processor's SHA-512 instructions where the machine has them (arm64 FEAT_SHA512, x86-64 SHA512, `cpu::Feature::Sha512ni`; proved equal to the standard's rounds), `sha512_portable` without them: one digest |
| `std::crypto::sha3` | `sha3_256`, `sha3_512`, `shake128`, `shake256` (FIPS 202, proved, constant-time); `keccak_f1600` (spec `keccak_f`) uses arm64 FEAT_SHA3 where available, with `keccak_f1600_portable` for cores where scalar rounds are faster |
| `std::hash::crc` | `crc32` (IEEE CRC-32 via AArch64 NEON PMULL / x86-64 PCLMULQDQ / slice-by-8) and `crc32c` (CRC-32C via x86-64 SSE4.2 `crc32` or arm64 `crc32c` where available, else a table), both continued from a previous value |
| `std::hash::keyed` | `KeyedHash` (SipHash-1-3 under a 128-bit key from `with_key` or the process's entropy, `random`), `SipHasher13`, `SipHasher24`: the builder for maps whose keys come from untrusted input |
| `std::platform::*` | std's internal operating-system layer (files, paths, clocks, entropy, memory, threads, processes, environment, signals, sockets, libraries): unstable, for std and projects with `std_internals = true` |

## SoA and AoSoA First-Class Syntax (`std::collections::soa`)

`std::collections::soa` (not in the prelude) defines `SoA<T, A = Global>` (single heap slab with
64-byte-aligned non-ZST columns), `SoASlice<'a, T>`, `SoASliceMut<'a, T>`, `SoAArray<T, const N: usize>`,
and `AoSoA<T, const W: usize = 8, A = Global>` (tiles of `W` elements per column; `W` must be a non-zero
power of two). Tuple structs expose fields as `_0`, `_1`, ...; zero-sized fields occupy no column storage.

The compiler recognizes these `std::collections::soa` types directly (no user attribute):

- **Column slice projection (`s.x`):** on `SoA`, `SoASlice`, `SoASliceMut`, and `SoAArray`, `s.x` yields a
  `[]FieldTy` or `[]mut FieldTy` (chosen by mutability/context) borrowing only column `x`, so disjoint
  columns (`s.x`, `s.y`) can be borrowed mutably at the same time. `AoSoA` rejects `s.x` because its
  columns are tiled rather than contiguous.
- **Element-field access (`s[i].x`):** reads, writes, compound-assigns, or takes `&s[i].x` / `&mut s[i].x`
  directly in column `x` (or tile `i / W`, lane `i & (W - 1)` for `AoSoA`) without gathering other fields.
- **Gather and scatter (`s[i]`, `s[i] = val`):** `s[i]` gathers a full `T` value (requires `T: Copy`);
  `s[i] = val` scatters every field into the columns/tile. Taking `&s[i]` or `&mut s[i]` is a compile error
  because elements are not contiguous in memory.
- **Sub-slicing (`s[lo..hi]`):** on `SoA`, `SoASlice`, `SoASliceMut`, and `SoAArray`, yields `SoASlice` or
  `SoASliceMut`.
- **Element loops (`for p in s`, `&s`, `&mut s`):** binds a virtual element `p` whose field accesses (`p.x`)
  lower to direct hoisted column indexing on flat containers and a two-level full-tile (`0..W`) plus tail
  (`0..rem`) loop on `AoSoA`, supporting `break`, `continue`, loop labels, and whole-element reads (`T: Copy`).
- **Visibility:** field access through `s.x`, `s[i].x`, and `p.x` enforces `T`'s field visibility across
  modules; LSP completion lists `T`'s accessible fields.

## JSON (`std::json`)

`std/json/json.spc` re-exports all submodules over a shared SIMD/Dragonbox/Eisel-Lemire engine with
prover-verified `PaddedBuf`/`PaddedSlice` slack invariants, `@refines`/`@prove_exhaustive` SWAR/LUT/prefix-XOR
proofs, and overflow/termination bounds:

- **Stage 1 & UTF-8 (`std/json/stage1.spc`, `pad.spc`, `utf8.spc`):** 64-byte zero-sentinel SIMD Stage 1
  (`PaddedBuf`, `PaddedSlice`, `Stage1Index`, `index_padded`, `validate_utf8`, `validate_utf8_non_ascii`) with NEON `pmull`, x86-64 AVX2,
  and Wasm SIMD128 paths.
- **Tape DOM (`std/json/tape.spc`):** single-pass SWAR reusable zero-copy flat 64-bit tape (`TapeParser`,
  `TapeRef`, `TapeObject::get_fast`/`cursor`/`to_small_map`, `TapeObjectCursor`, `dump_into`,
  `dump_pretty_into`, `to_string_pretty`, `raw_str`).
- **On-Demand (`std/json/ondemand.spc`):** zero-copy streaming (`OnDemandParser`, `OnDemandCursor`,
  `JsonStr`, `read_str_ref`, `try_match_key`, `try_match_comma_key`, `at_pointer`, `read_raw_number`,
  `read_raw_json`).
- **Owned & Mutable Arena DOM (`std/json/value.spc`):** 16-byte owned `Value` (`CompactStr`, `SmallMap`,
  `parse_value`, `at_mut`, `clone`, `equals`) and single-pass shape-sharing bump-arena `ArenaDoc`/`ValueArena`
  (`parse_value_arena`, `parse_value_arena_bytes`, `ArenaDoc::parse_jsonl`, `set_root`, `set_at`, `push`,
  `pop`, `insert`, `remove`, `wire::Encode`).
- **Typed, SoA & Parallel (`std/json/soa.spc`, `parallel.spc`):** `from_json`, `to_json`, `to_json_pretty`,
  `from_json_soa`, `from_ndjson_soa`, `to_json_soa`; P-core parallel `parse_ndjson_parallel*`,
  `reduce_ndjson_parallel`, `parse_json_array_parallel*`, `reduce_json_array_parallel`,
  `parse_json_array_soa_parallel`, `parse_json_array_arena_parallel`, `parse_jsonl_arena_parallel`,
  `to_json_parallel`, `to_jsonl_parallel`, `to_json_soa_parallel`, `to_jsonl_soa_parallel`, and
  `index_parallel`.
- **JSONL & Streaming I/O (`std/json/stream.spc`):** `JsonlIter`/`jsonl_lines`, `parse_jsonl*`, `to_jsonl*`,
  buffered `JsonlReader<R: Reader>` and `JsonlWriter<W: Writer>`, and whole-document `from_reader`,
  `parse_value_reader`, `parse_arena_reader`, `to_writer`, `to_writer_pretty`, `write_value`, `write_arena`.
- **Pointer, Patch, Relaxed & Raw (`std/json/pointer.spc`, `relaxed.spc`, `raw.spc`):** RFC 6901
  (`parse_json_pointer`, `*_at_pointer`), RFC 7396 (`merge_patch_*`), RFC 6902 atomic `apply_patch_value`/
  `apply_patch_str`/`diff_values`; `ParseOptions::strict`/`jsonc`/`json5` with `*_with` parsers; `RawNumber`
  and `RawJson` (`wire::Decode`/`Encode`).
