#!/bin/sh
# Pre-commit cross-platform lowering, codegen verification (SC_CG_VERIFY=1), and local execution gate.
#
# Runs without foreign OS runners:
#   1. Cross-target release lowering + SC_CG_VERIFY=1 over ci/cross_lowering_corpus.spc across
#      linux/x86_64 (baseline, x86-64-v3, x86-64-v4), windows/x86_64 (baseline, x86-64-v3),
#      linux/aarch64, and wasm/wasm32 (+relaxed-simd), plus local execution under wasmtime and Rosetta 2.
#   2. Full compiler release lowering + SC_CG_VERIFY=1 for windows/x86_64 (zero sysroot).
#   3. Full compiler release build + SC_CG_VERIFY=1 for wasm/wasm32 (when WASI_SDK_PATH / WASI_SYSROOT),
#      plus precompiled super-c.wasm CLI self-hosting execution under wasmtime (cli_fmt_test).
#   4. Local wasm32 SIMD conformance execution via wasmtime (simd_wasm_test + simd_ops_test).
#   5. Local x86-64 Mach-O execution via Rosetta 2 (x64mir/greedy_ra/x64gen) + wasm32 via wasmtime
#      across tests::codegen::native_test:: with SC_CG_VERIFY=1.
#   6. Local C-emission oracle (SC_TEST_CC) across the `compare` lane (ci/lane_tests.py compare,
#      excluding native_test when Lane 5 already runs it).
set -e

no_build=""
only_corpus=0
no_corpus=0
for arg in "$@"; do
    case "$arg" in
        --no-build) no_build="--no-build" ;;
        --only-corpus) only_corpus=1 ;;
        --no-corpus) no_corpus=1 ;;
        *)
            printf 'cross_gate: unknown argument: %s\n' "$arg" >&2
            exit 2
            ;;
    esac
done

# Auto-detect WASI SDK / sysroot when not already exported in the environment.
if [ -z "${WASI_SDK_PATH:-}" ] && [ -x "$HOME/wasi-sdk/bin/clang" ] && [ -d "$HOME/wasi-sdk/share/wasi-sysroot" ]; then
    WASI_SDK_PATH="$HOME/wasi-sdk"
    export WASI_SDK_PATH
fi
if [ -z "${WASI_SDK_PATH:-}" ] && [ -z "${WASI_SYSROOT:-}" ] && [ -d "/opt/homebrew/share/wasi-sysroot" ]; then
    WASI_SYSROOT="/opt/homebrew/share/wasi-sysroot"
    export WASI_SYSROOT
fi

has_wasi_sdk=0
if [ -n "${WASI_SDK_PATH:-}" ] && [ -x "$WASI_SDK_PATH/bin/clang" ]; then
    has_wasi_sdk=1
fi
has_wasi_sysroot=0
if [ "$has_wasi_sdk" = 1 ] || [ -n "${WASI_SYSROOT:-}" ]; then
    has_wasi_sysroot=1
fi
has_wasmtime=0
if command -v wasmtime >/dev/null 2>&1; then
    has_wasmtime=1
fi
has_rosetta=0
if [ "$(uname -s)" = Darwin ] && [ "$(uname -m)" = arm64 ] && arch -x86_64 /usr/bin/true 2>/dev/null; then
    has_rosetta=1
fi
if [ -n "${SC_TEST_CC:-}" ]; then
    cc_bin="$SC_TEST_CC"
elif [ "$(uname -s)" = Darwin ] && command -v xcrun >/dev/null 2>&1 && resolved_cc=$(xcrun -f clang 2>/dev/null) && [ -x "$resolved_cc" ]; then
    # Resolve the real clang binary once so Lane 5/6 avoid thousands of /usr/bin/cc xcrun shim spawns.
    # Direct toolchain clang needs SDKROOT exported (normally injected by the /usr/bin/cc shim).
    if [ -z "${SDKROOT:-}" ] && resolved_sdk=$(xcrun --show-sdk-path 2>/dev/null) && [ -d "$resolved_sdk" ]; then
        SDKROOT="$resolved_sdk"
        export SDKROOT
    fi
    if [ -n "${SDKROOT:-}" ]; then
        cc_bin="$resolved_cc"
    else
        cc_bin="cc"
    fi
else
    cc_bin="cc"
fi
has_cc=0
if command -v "$cc_bin" >/dev/null 2>&1; then
    has_cc=1
fi

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# If test execution lanes will run and the test binary is not already built, build it once up front
# so parallel test lanes never race on build/test/__tests.
need_test_bin=0
if [ "$only_corpus" = 0 ]; then
    if [ "$has_wasi_sysroot" = 1 ] && [ "$has_wasmtime" = 1 ]; then
        need_test_bin=1
    fi
    if [ "$has_cc" = 1 ]; then
        need_test_bin=1
    fi
fi
if [ "$need_test_bin" = 1 ] && { [ -z "$no_build" ] || [ ! -x build/test/__tests ]; }; then
    if ! SC_LEAK_CHECK=fatal ./super-c test --no-run >/dev/null; then
        printf 'cross_gate: FAILED -- could not build test binary\n' >&2
        exit 1
    fi
    no_build="--no-build"
fi

# Lane 1: cross-target release lowering + SC_CG_VERIFY=1 over ci/cross_lowering_corpus.spc.
pid_corpus=""
if [ "$no_corpus" = 0 ]; then
    (
        export SC_CG_VERIFY=1
        export SC_LEAK_CHECK=fatal
        ./super-c ci/cross_lowering_corpus.spc --emit-sub=lin-x64 --out-dir="$tmp/corpus" --profile=release --target=linux --arch=x86_64 --no-lint
        ./super-c ci/cross_lowering_corpus.spc --emit-sub=lin-x64-v3 --out-dir="$tmp/corpus" --profile=release --target=linux --arch=x86_64 --target-cpu=x86-64-v3 --no-lint
        ./super-c ci/cross_lowering_corpus.spc --emit-sub=lin-x64-v4 --out-dir="$tmp/corpus" --profile=release --target=linux --arch=x86_64 --target-cpu=x86-64-v4 --no-lint
        ./super-c ci/cross_lowering_corpus.spc --emit-sub=win-x64 --out-dir="$tmp/corpus" --profile=release --target=windows --arch=x86_64 --no-lint
        ./super-c ci/cross_lowering_corpus.spc --emit-sub=win-x64-v3 --out-dir="$tmp/corpus" --profile=release --target=windows --arch=x86_64 --target-cpu=x86-64-v3 --no-lint
        ./super-c ci/cross_lowering_corpus.spc --emit-sub=lin-a64 --out-dir="$tmp/corpus" --profile=release --target=linux --arch=aarch64 --no-lint
        ./super-c ci/cross_lowering_corpus.spc --emit-sub=wasm32 --out-dir="$tmp/corpus" --profile=release --target=wasm --arch=wasm32 --target-feature=+relaxed-simd --no-lint
        if [ "$has_wasi_sysroot" = 1 ] && [ "$has_wasmtime" = 1 ]; then
            ./super-c build ci/cross_lowering_corpus.spc --profile=release --target=wasm --out-dir="$tmp/corpus-wasm" -o "$tmp/corpus.wasm"
            wasmtime run "$tmp/corpus.wasm"
        fi
    ) >"$tmp/corpus.log" 2>&1 &
    pid_corpus=$!
fi

# Lane 2: full compiler release lowering + SC_CG_VERIFY=1 for windows/x86_64 (zero sysroot).
pid_win=""
if [ "$only_corpus" = 0 ]; then
    (
        SC_CG_VERIFY=1 SC_LEAK_CHECK=fatal ./super-c src/main.spc --emit-sub=win-x64 --out-dir="$tmp/win-rel" --profile=release --target=windows --arch=x86_64 --no-lint
    ) >"$tmp/win-compiler.log" 2>&1 &
    pid_win=$!
fi

# Lane 3: full compiler release build + SC_CG_VERIFY=1 for wasm/wasm32 (when WASI sysroot is present),
# followed by precompiled super-c.wasm CLI execution under wasmtime (cli_fmt_test).
pid_wasm=""
if [ "$only_corpus" = 0 ] && [ "$has_wasi_sysroot" = 1 ]; then
    repo_root=$(pwd -P)
    (
        SC_CG_VERIFY=1 SC_LEAK_CHECK=fatal ./super-c build --target=wasm --profile=release --out-dir="$tmp/wasm-rel" -o "$tmp/super-c.wasm"
        if [ "$has_wasmtime" = 1 ]; then
            wasmtime compile -o "$tmp/super-c.cwasm" "$tmp/super-c.wasm"
            SC_WASM_MODULE="$tmp/super-c.wasm" SC_WASM_CWASM="$tmp/super-c.cwasm" \
                SC_WASM_NATIVE="$repo_root/super-c" SC_STD_DIR="$repo_root/std" \
                SC_TEST_SUPERC="$repo_root/ci/wasm-superc.sh" SC_LEAK_CHECK=fatal \
                ./super-c test $no_build --quiet --filter=tests::cli::cli_fmt_test::
        fi
    ) >"$tmp/wasm-compiler.log" 2>&1 &
    pid_wasm=$!
fi

# Lane 4: local wasm32 SIMD conformance execution via wasmtime.
pid_wasm_simd=""
if [ "$only_corpus" = 0 ] && [ "$has_wasi_sdk" = 1 ] && [ "$has_wasmtime" = 1 ]; then
    (
        SC_SIMD_LANE=wasm SC_CG_VERIFY=1 SC_LEAK_CHECK=fatal ./super-c test $no_build --quiet --filter=tests::simd::simd_wasm_test::
        SC_SIMD_LANE=wasm SC_CG_VERIFY=1 SC_LEAK_CHECK=fatal ./super-c test $no_build --quiet --filter=tests::simd::simd_ops_test::
    ) >"$tmp/wasm-simd.log" 2>&1 &
    pid_wasm_simd=$!
fi

# Lane 5: local Rosetta 2 x86-64 Mach-O (x64mir/greedy_ra/x64gen) + wasmtime wasm32 native_test execution.
pid_native=""
if [ "$only_corpus" = 0 ] && [ "$has_cc" = 1 ] && { [ "$has_rosetta" = 1 ] || { [ "$has_wasi_sdk" = 1 ] && [ "$has_wasmtime" = 1 ]; }; }; then
    rosetta_flag=""
    if [ "$has_rosetta" = 1 ]; then
        rosetta_flag="1"
    fi
    (
        SC_TEST_CC="$cc_bin" SC_CG_VERIFY=1 SC_TEST_ROSETTA="$rosetta_flag" SC_LEAK_CHECK=fatal \
            ./super-c test $no_build --quiet --filter=tests::codegen::native_test::
    ) >"$tmp/native-cross.log" 2>&1 &
    pid_native=$!
fi

# Lane 6: local C-emission oracle (SC_TEST_CC) across the `compare` lane (skipping native_test when
# Lane 5 already runs it with SC_TEST_CC).
pid_compare=""
if [ "$only_corpus" = 0 ] && [ "$has_cc" = 1 ] && command -v python3 >/dev/null 2>&1; then
    (
        if [ -n "$pid_native" ]; then
            python3 ci/lane_tests.py compare | grep -v '^tests::codegen::native_test::' >"$tmp/compare-tests.txt"
        else
            python3 ci/lane_tests.py compare >"$tmp/compare-tests.txt"
        fi
        SC_TEST_CC="$cc_bin" SC_LEAK_CHECK=fatal \
            ./super-c test $no_build --quiet --test-filter-file="$tmp/compare-tests.txt"
    ) >"$tmp/compare.log" 2>&1 &
    pid_compare=$!
fi

failed=""
check_lane() {
    name=$1
    pid=$2
    log=$3
    [ -n "$pid" ] || return 0
    if ! wait "$pid"; then
        printf 'cross_gate: FAILED (%s):\n' "$name" >&2
        cat "$log" >&2
        if [ -z "$failed" ]; then
            failed=$name
        fi
    fi
}

check_lane "corpus (linux/x64+v3+v4, win/x64+v3, linux/a64, wasm32)" "$pid_corpus" "$tmp/corpus.log"
check_lane "windows/x86_64 compiler release" "$pid_win" "$tmp/win-compiler.log"
check_lane "wasm/wasm32 compiler release + wasmtime cli_fmt_test" "$pid_wasm" "$tmp/wasm-compiler.log"
check_lane "wasm32 SIMD conformance (wasmtime)" "$pid_wasm_simd" "$tmp/wasm-simd.log"
check_lane "native_test (Rosetta 2 x86-64 + wasmtime)" "$pid_native" "$tmp/native-cross.log"
check_lane "C-emission compare (SC_TEST_CC=$cc_bin)" "$pid_compare" "$tmp/compare.log"

if [ -n "$failed" ]; then
    exit 1
fi
printf 'cross_gate: OK (%s%s%s%s%s%s)\n' \
    "$([ -n "$pid_corpus" ] && printf 'corpus' || true)" \
    "$([ -n "$pid_win" ] && printf '%swin/x64' "$([ -n "$pid_corpus" ] && printf ' + ' || true)" || true)" \
    "$([ -n "$pid_wasm" ] && printf ' + wasm-release' || true)" \
    "$([ -n "$pid_wasm_simd" ] && printf ' + wasmtime-simd' || true)" \
    "$([ "$has_rosetta" = 1 ] && [ -n "$pid_native" ] && printf ' + rosetta-x64' || true)" \
    "$([ -n "$pid_compare" ] && printf ' + c-compare' || true)"
