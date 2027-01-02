# The platform layer

The operating system enters through std, gated by `@platform(...)` on the `OSES` names:

| Part | Files | Holds |
|---|---|---|
| OS services | `std/platform/` (`fs`, `dircap`, `process`, `thread`, `clock`, `env`, `socket`, `signal`, `vm`, `dylib`, `entropy`, `cpu`, `numa`, `path`, `error`) | POSIX through libc (`openat`+`O_NOFOLLOW` in `dircap`, direct Linux syscalls + sysfs in `numa`), Windows through Win32, WASI through `std::rt::libc` |
| Runtime substrate | `ffi/sc_runtime.spc` | threads, synchronization and the coroutine context the concurrency runtime uses |
| Runtime | `std/rt/base.spc` | traps, the scheduler hooks, the allocation tracker, crash reports |
| Own C library | `std/rt/libc.spc`, `std/rt/libc_threads.spc`, `std/rt/libm.spc` | a target with `own_libc` (wasm32) links these in place of a system C library (`libc_threads.spc` loads only under `+atomics`) |
| Compiler routines | `std/rt/builtins.spc` | 128-bit division, conversions and multiplication where the C library lacks them |
| SIMD | `std/simd/backend/` | the vector operations of an instruction set (`Isa.simd_backend` names `<arch>.spc`; companion `<arch>_ext.spc` loads alongside it) |

The runtime embeds a per-thread 64 KiB slab allocator (`std/rt/base.spc`, backed by 4 MiB arenas on
macOS, Linux, and Windows; wasm stays on `c_malloc`/`c_free`). Every `sc_lk_*` allocation entry routes
requests up to 16,384 bytes (40 size classes, direct table lookup up to 1,024 bytes, alignments up to
4,096 bytes) through regular slabs, requests from 16,385 to 65,536 bytes (alignments up to 65,536 bytes)
through a 64 KiB whole-slab medium tier, requests above 65,536 bytes through direct OS mappings
(`mmap`/`munmap` on POSIX, `VirtualAlloc`/`VirtualFree` on Windows), and foreign blocks through the C
allocator. A 4-slot per-thread arena MRU cache ahead of a 2-level radix bitmap separates slab pointers
from large OS and foreign C pointers on free and realloc. Remote frees batch up to 32 blocks per slab
client-side before one atomic CAS push; macOS arm64 reads its thread heap from `tpidrro_el0` after
self-verifying the `pthread_key_create` offset. A freed block carries a mark in its second word so a
double free aborts with a report, and thread exit (pthread key or FLS callback) flushes pending remote
batches, retires empty slabs, and hands live slabs off for adoption. Excess empty slabs and `sc_lk_trim` (`Global::trim`) drain cross-thread slab caches, unmap fully
empty 4 MiB arenas (`munmap` on POSIX, `VirtualFree(MEM_RELEASE)` on Windows), and decommit
remaining idle slab pages (`MADV_FREE_REUSABLE` on macOS, `MADV_DONTNEED` on Linux,
`VirtualFree(MEM_DECOMMIT)` on Windows); `sc_lk_decommit_tail` (`Global::decommit_tail`) releases
unused page-aligned tails of large `> 64 KiB` allocations without freeing their virtual range
(`MAP_FIXED` anonymous zero-page replacement with `MADV_FREE_REUSABLE` fallback on macOS/iOS,
`MADV_DONTNEED` on Linux/Android, `VirtualAlloc(MEM_RESET)` on Windows; no-op on wasm and blocks
`<= 64 KiB`). `sc_lk_cache_hold` holds
new slab and large-tier allocations onto the C allocator while `std::testing::bench_sys` counts
allocations.

## Porting std to a new OS

1. Every `std/platform/` module compiles for the new name: add it to the `@platform` gate of the
   matching implementation (a POSIX system usually joins `macos | ios | linux | android`), or give it an
   implementation, or return `Unsupported` (as WASI does for permissions, and for threads without `+atomics`; with `+atomics`, `std/platform/thread.spc` supports WASI threads and per-thread `TlsKey`).
2. The C bindings of each module declare the system's own types and constants; check every layout
   against the system headers (`struct stat` differs between systems).
3. The runtime substrate and the context switch (`src/target/ctxswitch.spc`) for the system's calling
   convention and its thread model.
4. A system without a C library sets `own_libc` and extends `std/rt/libc.spc`
   (`tests/codegen/wasm_libc_test.spc` checks that it defines what std binds).
