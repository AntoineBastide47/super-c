#!/bin/sh
# Head-to-head compression benchmark:
# Super-C std::compress (LZ4, DEFLATE, gzip, zlib, Zstd, checksums) vs C liblz4, libzstd, libdeflate, zlib-ng, and system zlib.
# Builds a deterministic ~8.1 MiB mixed Silesia-style corpus (source code, JSON, machine code),
# verifies exact FNV-64 round-trip checksums across every lane, and measures isolated OS Peak RSS (wait4).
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
print(f"Compression Cross-Library Benchmark ({os.uname().sysname} {os.uname().machine}, {os.cpu_count()} cores; iters={os.environ.get('ITERS', '15')})")
print(f"  corpus: {len(data):,} bytes ({len(data)/(1024*1024):.2f} MiB mixed .spc + JSON + binary)\n")
PY

"$SUPERC" build bench/compare/compress/super_c.spc --profile=release --target-cpu=native -o "$out/sc_bench"

BREW_PREFIX=""
if [ -d /opt/homebrew/include ]; then
  BREW_PREFIX=/opt/homebrew
elif [ -d /usr/local/include ]; then
  BREW_PREFIX=/usr/local
fi

ARCH_FLAG="-march=native"
case "$(uname -m)" in
  arm64|aarch64) ARCH_FLAG="-mcpu=native" ;;
esac
CFLAGS="-O3 $ARCH_FLAG -flto=full"
LIBS="-lz"
CSRC="bench/compare/compress/c_compress.c"
if [ -n "$BREW_PREFIX" ]; then
  CFLAGS="$CFLAGS -I$BREW_PREFIX/include -L$BREW_PREFIX/lib -Wl,-rpath,$BREW_PREFIX/lib"
  if [ -f "$BREW_PREFIX/include/lz4.h" ]; then
    CFLAGS="$CFLAGS -DHAS_LZ4"
    LIBS="$LIBS -llz4"
  fi
  if [ -f "$BREW_PREFIX/include/zstd.h" ]; then
    CFLAGS="$CFLAGS -DHAS_ZSTD"
    LIBS="$LIBS -lzstd"
  fi
  if [ -f "$BREW_PREFIX/include/libdeflate.h" ]; then
    CFLAGS="$CFLAGS -DHAS_LIBDEFLATE"
    LIBS="$LIBS -ldeflate"
  fi
  if [ -f "$BREW_PREFIX/include/zlib-ng.h" ]; then
    CFLAGS="$CFLAGS -DHAS_ZLIB_NG"
    LIBS="$LIBS -lz-ng"
    CSRC="$CSRC bench/compare/compress/c_zlib_ng.c"
  fi
fi

"$CC" $CFLAGS $CSRC $LIBS -o "$out/c_bench"

results="$out/results.txt"
"$out/sc_bench" "$corpus" "$ITERS" > "$results"
"$out/c_bench" "$corpus" "$ITERS" >> "$results"

python3 - "$results" "$out/sc_bench" "$out/c_bench" "$corpus" <<'PY'
import os, platform, subprocess, sys
from collections import defaultdict

results_path, sc_bin, c_bin, corpus = sys.argv[1:5]
rows = []
by_algo = defaultdict(dict)
ck_by_algo = defaultdict(set)

with open(results_path, "r", encoding="utf-8") as f:
    for line in f:
        if not line.startswith("ROW\t"):
            continue
        _, lang, algo, med, peak, ratio, ck = line.rstrip("\n").split("\t")
        rec = {
            "lang": lang, "algo": algo,
            "med": float(med), "peak": float(peak), "ratio": float(ratio), "ck": ck,
        }
        rows.append(rec)
        by_algo[algo][lang] = rec
        ck_by_algo[algo].add(ck)

# Verify exact checksum agreement for every shared algorithm across all libraries
failed = 0
for algo, cks in ck_by_algo.items():
    if len(cks) > 1:
        print(f"FAILED: checksum mismatch on {algo}: {sorted(cks)}", file=sys.stderr)
        failed = 1

rss_unit = 1024.0 * 1024.0 if platform.system() == "Darwin" else 1024.0
def measure_rss(cmd, lane_env):
    env = os.environ.copy()
    env["SC_MEM_LANE"] = lane_env
    p = subprocess.Popen(cmd, env=env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    _, st, ru = os.wait4(p.pid, 0)
    if st != 0:
        return None
    return ru.ru_maxrss / rss_unit

rss_lanes = [
    ("lz4-block-fast comp", "C-lz4"),
    ("lz4-block-fast decomp", "C-lz4"),
    ("lz4-frame comp", "C-lz4"),
    ("lz4-frame decomp", "C-lz4"),
    ("deflate-L6 comp", "C-libdeflate"),
    ("deflate-L6 inflate", "C-libdeflate"),
    ("gzip-L6 comp", "C-libdeflate"),
    ("gzip-L6 decomp", "C-libdeflate"),
    ("zlib-L6 comp", "C-libdeflate"),
    ("zlib-L6 decomp", "C-libdeflate"),
    ("zstd-L1 comp", "C-zstd"),
    ("zstd-L1 decomp", "C-zstd"),
    ("zstd-L3 comp", "C-zstd"),
    ("zstd-L3 decomp", "C-zstd"),
    ("zstd-L6 comp", "C-zstd"),
    ("zstd-L6 decomp", "C-zstd"),
    ("zstd-parallel-L1 comp", "C-zstd"),
    ("zstd-parallel-L3 comp", "C-zstd"),
]
rss_map = {}
for algo, clang_name in rss_lanes:
    sc_r = measure_rss([sc_bin, corpus], algo)
    c_r = measure_rss([c_bin, corpus], f"{clang_name}:{algo}") if clang_name in by_algo.get(algo, {}) else None
    rss_map[algo] = (sc_r, c_r)

groups = [
    ("Checksums", ["crc32", "adler32", "xxh32", "xxh64"]),
    ("LZ4", [
        "lz4-block-fast comp", "lz4-block-fast decomp",
        "lz4-block-hc9 comp", "lz4-block-hc9 decomp",
        "lz4-frame comp", "lz4-frame decomp",
        "lz4-frame-parallel comp", "lz4-frame-par-256k comp",
    ]),
    ("DEFLATE / gzip / zlib", [
        "deflate-L1 comp", "deflate-L6 comp", "deflate-L9 comp", "deflate-L12 comp", "deflate-L6 inflate",
        "gzip-L6 comp", "gzip-L6 decomp", "gzip-parallel-L1 comp", "gzip-parallel-L6 comp",
        "zlib-L6 comp", "zlib-L6 decomp",
    ]),
    ("Zstandard", [
        "zstd-L1 comp", "zstd-L1 decomp",
        "zstd-L3 comp", "zstd-L3 decomp",
        "zstd-L6 comp", "zstd-L6 decomp",
        "zstd-L9 comp", "zstd-L9 decomp",
        "zstd-L19 comp", "zstd-L19 decomp",
        "zstd-parallel-L1 comp", "zstd-parallel-L3 comp",
    ]),
]

for title, algos in groups:
    print(f"=== {title} ===")
    print(f"  {'lane':<25} {'Super-C':>9} {'ratio':>7}  {'C baselines (MB/s, ratio)':<46} {'RSS (MB)':>13} {'vs best C':>10}")
    print("  " + "-" * 116)
    for algo in algos:
        d = by_algo.get(algo, {})
        sc = d.get("Super-C")
        if not sc:
            continue
        others = [(k, v) for k, v in d.items() if k != "Super-C"]
        others.sort(key=lambda kv: kv[1]["med"], reverse=True)
        if others:
            best_k, best_v = others[0]
            vs = f"{sc['med'] / best_v['med']:.2f}x"
            bstr = " / ".join(f"{k[2:]}:{v['med']:.0f}" for k, v in others)
        else:
            vs = "-"
            bstr = "-"
        sc_r, c_r = rss_map.get(algo, (None, None))
        if sc_r is not None and c_r is not None:
            rstr = f"{sc_r:.1f} vs {c_r:.1f}"
        elif sc_r is not None:
            rstr = f"{sc_r:.1f}"
        else:
            rstr = "-"
        r_ratio = f"{sc['ratio']:.3f}x" if sc["ratio"] > 1.0001 else "1.000x"
        print(f"  {algo:<25} {sc['med']:>9.1f} {r_ratio:>7}  {bstr:<46} {rstr:>13} {vs:>10}")
    print()

print(f"Verified {len(rows)}/{len(rows)} compression lanes: {'OK' if failed == 0 else 'FAILED'}")
sys.exit(failed)
PY
