#!/bin/sh
# Pre-generate bundled `prove/` and `prelude/` caches shipped in release archives.
#
# Usage:
#   sh ci/gen-dist-caches.sh <work_dir> <super-c-bin>
#   sh ci/gen-dist-caches.sh --wasm <work_dir> <super-c.wasm> <super-c.cwasm>
#
# Writes `<work_dir>/cache/.prove` and `<work_dir>/cache/.prelude` (with lock/temp files
# stripped so the directories can be copied straight into a release archive as `prove/`
# and `prelude/`).
set -eu

mode=native
if [ "${1:-}" = "--wasm" ]; then
    mode=wasm
    shift
fi

work="$1"
bin="$2"
cwasm="${3:-}"

rm -rf "$work"
mkdir -p "$work/cache"
case "$work" in
    /*) abs_work="$work" ;;
    *) abs_work="$PWD/$work" ;;
esac
cache_dir="$abs_work/cache"
cache_env="$cache_dir"
if command -v cygpath >/dev/null 2>&1; then
    cache_env="$(cygpath -m "$cache_dir")"
fi

cat > "$work/all_std.spc" << 'EOF'
import std::slice;
import std::map;
import std::set;
import std::array;
import std::box;
import std::iter;
import std::float;
import std::int;
import std::static_vector;
import std::cpu;
import std::reflect;
import std::alloc::arena;
import std::alloc::block;
import std::alloc::no_alloc;
import std::alloc::pool;
import std::alloc::size_class;
import std::alloc::stack;
import std::collections::bits;
import std::collections::btree;
import std::collections::deque;
import std::collections::heap;
import std::collections::hive;
import std::collections::mdspan;
import std::collections::packed;
import std::collections::small_map;
import std::collections::soa;
import std::compress as scompress;
import std::crypto::aes;
import std::crypto::chacha20;
import std::crypto::chacha20poly1305;
import std::crypto::mlkem::kem;
import std::crypto::poly1305;
import std::crypto::secret;
import std::crypto::sha256;
import std::crypto::sha3;
import std::crypto::sha512;
import std::crypto::x25519;
import std::fs as sfs;
import std::hash::crc;
import std::hash::keyed;
import std::json as sjson;
import std::math::all;
import std::mem::cache;
import std::mem::cell;
import std::mem::endian;
import std::mem::layout;
import std::mem::ptr;
import std::mem::rc;
import std::mem::volatile;
import std::net as snet;
import std::numa as snuma;
import std::parallel::arc;
import std::parallel::atomics;
import std::parallel::blocking;
import std::parallel::broadcast;
import std::parallel::channel;
import std::parallel::data;
import std::parallel::disjoint;
import std::parallel::io;
import std::parallel::oneshot;
import std::parallel::pool;
import std::parallel::proactor;
import std::parallel::ring;
import std::parallel::runtime as prt;
import std::parallel::selector;
import std::parallel::sync;
import std::parallel::task;
import std::parallel::thread;
import std::parallel::watch;
import std::patch as spatch;
import std::simd;
import std::simd::approx;
import std::simd::math;
import std::simd::matrix;
import std::testing::bench;
import std::text::utf16;
import std::time as stime;
import std::wire as swire;
import string as ffi_string;
import unistd as ffi_unistd;
fn main() i32 {
    return 0;
}
EOF

if [ "$mode" = "wasm" ]; then
    case "$bin" in
        /*) abs_wasm="$bin" ;;
        *) abs_wasm="$PWD/$bin" ;;
    esac
    case "$cwasm" in
        /*) abs_cwasm="$cwasm" ;;
        *) abs_cwasm="$PWD/$cwasm" ;;
    esac
    wasmtime run --allow-precompiled --dir=/ \
        --env "WASI_SDK_PATH=${WASI_SDK_PATH:-}" \
        --env "SC_PROVE_FULL_STD=1" \
        --env "SC_CACHE_DIR=$cache_dir" \
        --argv0 "$abs_wasm" \
        -- "$abs_cwasm" build "$abs_work/all_std.spc" -o "$abs_work/a_dbg.wasm"
    wasmtime run --allow-precompiled --dir=/ \
        --env "WASI_SDK_PATH=${WASI_SDK_PATH:-}" \
        --env "SC_PROVE_FULL_STD=1" \
        --env "SC_CACHE_DIR=$cache_dir" \
        --argv0 "$abs_wasm" \
        -- "$abs_cwasm" release "$abs_work/all_std.spc" -o "$abs_work/a_rel.wasm"
else
    SC_PROVE_FULL_STD=1 SC_CACHE_DIR="$cache_env" "$bin" build "$work/all_std.spc" -o "$work/a_dbg${BINEXT:-}"
    SC_PROVE_FULL_STD=1 SC_CACHE_DIR="$cache_env" "$bin" release "$work/all_std.spc" -o "$work/a_rel${BINEXT:-}"
fi

test -d "$cache_dir/.prove"
test -d "$cache_dir/.prelude"
rm -f "$cache_dir/.prove"/*.tmp "$cache_dir/.prove/.sweep"
rm -f "$cache_dir/.prelude"/.*.lock "$cache_dir/.prelude"/*.tmp "$cache_dir/.prelude/.sweep"
find "$cache_dir/.prove" -maxdepth 1 -type f | grep -q .
find "$cache_dir/.prelude" -maxdepth 1 -type f -name '*.img' | grep -q .
