#!/bin/sh
# Head-to-head compression benchmark: Super-C std::compress vs C liblz4 & system zlib.
# Builds a deterministic ~8 MiB mixed Silesia-style corpus (source code, JSON, prose, machine code)
# and verifies exact FNV-64 round-trip checksums across every lane.
set -eu
cd "$(dirname "$0")/../../.."

SUPERC=${SUPERC:-./super-c}
CC=${CC:-clang}
ITERS=${ITERS:-15}

out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT

corpus="$out/mixed_corpus.bin"
python3 - "$corpus" <<'PY'
import glob, os, sys
out_path = sys.argv[1]
parts = []
# 1. Source code (~3 MiB)
for p in sorted(glob.glob("std/**/*.spc", recursive=True)):
    parts.append(open(p, "rb").read())
    if sum(len(x) for x in parts) >= 3 * 1024 * 1024:
        break
# 2. Structured JSON (~2 MiB)
jbuf = bytearray()
for i in range(25000):
    jbuf.extend(f'{{"id":{i},"host":"srv-{i%64:02d}","lat_ms":{(i%997)*0.125:.3f},"ok":{"true" if i%3 else "false"},"tags":["prod","us-east","v{(i%5)+1}"]}}\n'.encode())
parts.append(bytes(jbuf))
# 3. Binary slice from compiler executable (~3 MiB, realistic low-compressibility binary)
if os.path.exists("./super-c"):
    with open("./super-c", "rb") as f:
        parts.append(f.read(3 * 1024 * 1024))
data = b"".join(parts)
open(out_path, "wb").write(data)
print(f"Mixed corpus: {len(data):,} bytes ({len(data)/(1024*1024):.2f} MiB)")
PY

"$SUPERC" build bench/compare/compress/super_c.spc --profile=release --target-cpu=native -o "$out/sc_bench"

CFLAGS="-O3 -mcpu=native -flto=full"
LIBS="-lz"
if [ -f /opt/homebrew/include/lz4.h ]; then
  CFLAGS="$CFLAGS -DHAS_LZ4 -I/opt/homebrew/include -L/opt/homebrew/lib -Wl,-rpath,/opt/homebrew/lib"
  LIBS="$LIBS -llz4"
fi
if [ -f /opt/homebrew/include/zstd.h ]; then
  CFLAGS="$CFLAGS -DHAS_ZSTD -I/opt/homebrew/include -L/opt/homebrew/lib -Wl,-rpath,/opt/homebrew/lib"
  LIBS="$LIBS -lzstd"
fi
"$CC" $CFLAGS bench/compare/compress/c_compress.c $LIBS -o "$out/c_bench"

printf '\n=== Super-C (--profile=release --target-cpu=native) ===\n'
"$out/sc_bench" "$corpus" "$ITERS"
printf '\n=== C (-O3 -mcpu=native -flto=full: liblz4 + libzstd + system zlib) ===\n'
"$out/c_bench" "$corpus" "$ITERS"
