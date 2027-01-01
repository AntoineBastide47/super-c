#!/bin/sh
# Head-to-head SIMD JSON benchmark engine:
# Super-C std::json / std::wire vs simdjson, Glaze, yyjson, Rust sonic-rs, Go bytedance/sonic, and Python orjson.
# Verifies exact checksum agreement and measures OS Peak RSS (MB) per lane via isolated runs.
set -u
cd "$(dirname "$0")/../../.."

SUPERC=${SUPERC:-./super-c}
CXX=${CXX:-clang++}
WARMUP=${WARMUP:-3}
ITERS=${ITERS:-25}
N_METRICS=${N_METRICS:-40000}
N_NESTED=${N_NESTED:-4000}
N_NDJSON=${N_NDJSON:-80000}
export WARMUP ITERS N_METRICS N_NESTED N_NDJSON

out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export SC_JSON_DIR="$out/data"
mkdir -p "$SC_JSON_DIR"

python3 bench/compare/json/py_json.py --generate "$SC_JSON_DIR" || exit 1

sz_metrics=$(wc -c < "$SC_JSON_DIR/metrics.json" | tr -d ' ')
sz_nested=$(wc -c < "$SC_JSON_DIR/nested.json" | tr -d ' ')
sz_ndjson=$(wc -c < "$SC_JSON_DIR/ndjson.jsonl" | tr -d ' ')
sz_geo=$(wc -c < "$SC_JSON_DIR/geo_floats.json" | tr -d ' ')
sz_social=$(wc -c < "$SC_JSON_DIR/social_utf8.json" | tr -d ' ')
sz_catalog=$(wc -c < "$SC_JSON_DIR/catalog_pretty.json" | tr -d ' ')

printf 'SIMD JSON Cross-Parser Benchmark (%s, %s cores; warmup=%s, iters=%s)\n' \
  "$(uname -sm)" "$(getconf _NPROCESSORS_ONLN)" "$WARMUP" "$ITERS"
printf '  datasets: metrics=%s B (%s objs), nested=%s B (%s objs), ndjson=%s B (%s lines)\n' \
  "$sz_metrics" "$N_METRICS" "$sz_nested" "$N_NESTED" "$sz_ndjson" "$N_NDJSON"
printf '            geo_floats=%s B, social_utf8=%s B, catalog_pretty=%s B\n\n' \
  "$sz_geo" "$sz_social" "$sz_catalog"

results="$out/results.txt"
runners="$out/runners.txt"
: > "$results"
: > "$runners"
status=0

# 1. Super-C (release profile, -O3)
if "$SUPERC" build bench/compare/json/super_c.spc -o "$out/sc_json" --profile=release >"$out/sc.log" 2>&1; then
  "$out/sc_json" >> "$results" || { echo "FAILED: super-c lane crashed" >&2; status=1; }
  printf 'superc\t%s\n' "$out/sc_json" >> "$runners"
else
  echo "FAILED: super-c build failed ($out/sc.log)" >&2
  cat "$out/sc.log" >&2
  status=1
fi

# 2. C/C++ SIMD libraries (simdjson, Glaze, yyjson)
BREW_PREFIX=""
if [ -d /opt/homebrew/include ]; then
  BREW_PREFIX=/opt/homebrew
elif [ -d /usr/local/include ]; then
  BREW_PREFIX=/usr/local
fi

CPP_ARCH_FLAG="-march=native"
case "$(uname -m)" in
  arm64|aarch64) CPP_ARCH_FLAG="-mcpu=native" ;;
esac
CPP_FLAGS="-O3 -flto=full $CPP_ARCH_FLAG -std=c++23 -pthread"
if [ -n "$BREW_PREFIX" ]; then
  CPP_FLAGS="$CPP_FLAGS -I$BREW_PREFIX/include -L$BREW_PREFIX/lib -Wl,-rpath,$BREW_PREFIX/lib"
fi
CPP_LIBS=""
HAS_ANY_CPP=0

if [ -n "$BREW_PREFIX" ] && [ -f "$BREW_PREFIX/include/simdjson.h" ]; then
  CPP_FLAGS="$CPP_FLAGS -DHAS_SIMDJSON"
  if [ -f "$BREW_PREFIX/lib/libsimdjson_static.a" ]; then
    CPP_LIBS="$CPP_LIBS $BREW_PREFIX/lib/libsimdjson_static.a"
  else
    CPP_LIBS="$CPP_LIBS -lsimdjson"
  fi
  HAS_ANY_CPP=1
else
  printf '  [skip] simdjson: header not found\n'
fi

if [ -n "$BREW_PREFIX" ] && [ -f "$BREW_PREFIX/include/glaze/glaze.hpp" ]; then
  CPP_FLAGS="$CPP_FLAGS -DHAS_GLAZE"
  HAS_ANY_CPP=1
else
  printf '  [skip] glaze: header not found\n'
fi

if [ -n "$BREW_PREFIX" ] && [ -f "$BREW_PREFIX/include/yyjson.h" ]; then
  CPP_FLAGS="$CPP_FLAGS -DHAS_YYJSON"
  CPP_LIBS="$CPP_LIBS -lyyjson"
  HAS_ANY_CPP=1
else
  printf '  [skip] yyjson: header not found\n'
fi

if [ "$HAS_ANY_CPP" = "1" ]; then
  if "$CXX" $CPP_FLAGS bench/compare/json/cpp_parsers.cpp $CPP_LIBS -o "$out/cpp_json" >"$out/cpp.log" 2>&1; then
    "$out/cpp_json" >> "$results" || { echo "FAILED: cpp lane crashed" >&2; status=1; }
    printf 'cpp\t%s\n' "$out/cpp_json" >> "$runners"
  else
    echo "FAILED: C++ build failed" >&2
    cat "$out/cpp.log" >&2
    status=1
  fi
fi

# 3. Rust sonic-rs (SIMD)
if command -v cargo >/dev/null 2>&1; then
  CARGO_SRC_HOME="${CARGO_HOME:-$HOME/.cargo}"
  TMP_CARGO="$out/cargo_home"
  mkdir -p "$TMP_CARGO/registry/src"
  if [ -d "$CARGO_SRC_HOME/registry/cache" ]; then
    ln -s "$CARGO_SRC_HOME/registry/cache" "$TMP_CARGO/registry/cache"
  fi
  if [ -d "$CARGO_SRC_HOME/registry/index" ]; then
    ln -s "$CARGO_SRC_HOME/registry/index" "$TMP_CARGO/registry/index"
  fi
  if ( cd bench/compare/json/rust_json && CARGO_HOME="$TMP_CARGO" RUSTFLAGS="-C target-cpu=native" cargo build --release --offline --target-dir "$out/rust_target" ) >"$out/rust.log" 2>&1; then
    "$out/rust_target/release/sc_json_compare_rust" >> "$results" || { echo "FAILED: rust lane crashed" >&2; status=1; }
    printf 'rust\t%s\n' "$out/rust_target/release/sc_json_compare_rust" >> "$runners"
  else
    printf '  [skip] rust sonic-rs: offline build failed\n'
    cat "$out/rust.log" >&2
  fi
else
  printf '  [skip] rust sonic-rs: cargo not found\n'
fi

# 4. Go bytedance/sonic (SIMD)
if command -v go >/dev/null 2>&1; then
  if ( cd bench/compare/json/go_json && GOCACHE="$out/gocache" go build -o "$out/go_json" . ) >"$out/go.log" 2>&1; then
    "$out/go_json" >> "$results" || { echo "FAILED: go lane crashed" >&2; status=1; }
    printf 'go\t%s\n' "$out/go_json" >> "$runners"
  else
    echo "FAILED: Go build failed" >&2
    cat "$out/go.log" >&2
    status=1
  fi
else
  printf '  [skip] go sonic: go not found\n'
fi

# 5. Python orjson (SIMD)
PY_ORJSON="${PY_ORJSON:-}"
if [ -z "$PY_ORJSON" ]; then
  if python3 -c "import orjson" >/dev/null 2>&1; then
    PY_ORJSON=python3
  elif [ -x /tmp/sc_json_pyvenv/bin/python ] && /tmp/sc_json_pyvenv/bin/python -c "import orjson" >/dev/null 2>&1; then
    PY_ORJSON=/tmp/sc_json_pyvenv/bin/python
  fi
fi
if [ -n "$PY_ORJSON" ]; then
  "$PY_ORJSON" bench/compare/json/py_json.py >> "$results" || { echo "FAILED: python orjson lane crashed" >&2; status=1; }
  printf 'py\t%s\tbench/compare/json/py_json.py\n' "$PY_ORJSON" >> "$runners"
else
  printf '  [skip] python orjson: not installed\n'
fi

# Format grouped tables, measure exact OS Peak RSS per lane via wait4, and verify checksums
python3 - "$results" "$runners" <<'PY'
import os
import platform
import subprocess
import sys
from collections import defaultdict

results_path, runners_path = sys.argv[1], sys.argv[2]

runner_cmds = {}
with open(runners_path, "r", encoding="utf-8") as f:
    for line in f:
        parts = line.rstrip("\n").split("\t")
        if len(parts) >= 2:
            runner_cmds[parts[0]] = parts[1:]

def runner_for(lane: str):
    if lane.startswith("superc-"):
        return runner_cmds.get("superc")
    if lane.startswith(("simdjson-", "glaze-", "yyjson-")):
        return runner_cmds.get("cpp")
    if lane.startswith("sonic-rs-"):
        return runner_cmds.get("rust")
    if lane.startswith("go-sonic-"):
        return runner_cmds.get("go")
    if lane.startswith("orjson-"):
        return runner_cmds.get("py")
    return None

is_darwin = platform.system() == "Darwin"

def measure_peak_rss_mb(wl: str, lane: str):
    cmd = runner_for(lane)
    if not cmd:
        return None
    env = os.environ.copy()
    env["SC_MEM_LANE"] = f"{wl}:{lane}"
    p = subprocess.Popen(cmd, env=env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    _, st, ru = os.wait4(p.pid, 0)
    if not os.WIFEXITED(st) or os.WEXITSTATUS(st) != 0:
        return None
    rss_bytes = ru.ru_maxrss if is_darwin else ru.ru_maxrss * 1024
    return rss_bytes / (1024.0 * 1024.0)

rows = defaultdict(list)
with open(results_path, "r", encoding="utf-8") as f:
    for line in f:
        line = line.strip()
        if not line:
            continue
        parts = line.split()
        if len(parts) != 7:
            continue
        wl, lane, med_ms, min_ms, med_mbs, max_mbs, csum = parts
        rows[wl].append((lane, float(med_ms), float(min_ms), float(med_mbs), float(max_mbs), int(csum)))

order = ["stage1", "metrics", "nested", "ndjson", "serialize", "geo_floats", "social_utf8", "catalog_pretty"]
failed = False

for wl in order:
    if wl not in rows:
        continue
    items = sorted(rows[wl], key=lambda x: x[3], reverse=True)
    ref_csum = items[0][5]
    base_mbs = None
    for lane, _, _, med_mbs, _, _ in items:
        if wl in ("metrics", "nested", "geo_floats", "social_utf8", "catalog_pretty") and lane == "simdjson-dom":
            base_mbs = med_mbs
        elif wl == "ndjson" and lane == "simdjson-ndjson-1t":
            base_mbs = med_mbs
        elif wl == "serialize" and lane == "glaze-serialize":
            base_mbs = med_mbs
    print(f"=== {wl} ===")
    hdr_ratio = "vs base" if base_mbs else ""
    print(f"  {'lane':<24} {'med ms':>8} {'med MB/s':>10} {'peak MB/s':>10} {'RSS MB':>8} {hdr_ratio:>8}  checksum")
    print("  " + "-" * 86)
    for lane, med_ms, min_ms, med_mbs, max_mbs, csum in items:
        ok = (csum == ref_csum)
        if not ok:
            failed = True
        rss = measure_peak_rss_mb(wl, lane)
        rss_s = f"{rss:6.2f}" if rss is not None else "     -"
        ratio_s = f"{med_mbs / base_mbs:.2f}x" if base_mbs else ""
        tag = "OK" if ok else f"MISMATCH (got {csum}, expected {ref_csum})"
        print(f"  {lane:<24} {med_ms:8.3f} {med_mbs:10.1f} {max_mbs:10.1f} {rss_s:>8} {ratio_s:>8}  {tag}")
    print()

if failed:
    print("BENCHMARK FAILED: checksum mismatch detected!", file=sys.stderr)
    sys.exit(1)
PY
rc=$?
if [ "$rc" != 0 ]; then
  status=1
fi
exit $status
