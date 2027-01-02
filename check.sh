#!/bin/sh
set -e

# Detect commit-hook invocation before unsetting GIT_* so we can skip an already-verified exact tree.
# Preserve hook state across the cross-worktree lock re-exec below (which runs after GIT_* is unset).
in_hook=${SC_CHECK_IN_HOOK:-${GIT_INDEX_FILE:+1}}
hook_tree=${SC_CHECK_HOOK_TREE:-}
if [ -n "$in_hook" ] && [ -z "$hook_tree" ]; then
    hook_tree=$(git write-tree 2>/dev/null || true)
fi
git_dir=$(git rev-parse --git-dir 2>/dev/null || true)
common_dir=$(git rev-parse --git-common-dir 2>/dev/null || true)
stamp_file=""
if [ -n "$git_dir" ]; then
    stamp_file="$git_dir/.check-stamp"
fi

# Run as a git hook, this script inherits the repository-local GIT_* variables (GIT_DIR, GIT_INDEX_FILE, ...).
# Tests that run git in their own scratch repositories would act on THIS repository through them.
unset $(git rev-parse --local-env-vars) SC_CHECK_IN_HOOK SC_CHECK_HOOK_TREE

# Cryptographic tree hash of the current working tree (tracked + untracked non-ignored files), without
# touching the repository's real index.
worktree_hash() {
    idx_tmp=$(mktemp)
    cp "$(git rev-parse --git-path index)" "$idx_tmp" 2>/dev/null || rm -f "$idx_tmp"
    GIT_INDEX_FILE="$idx_tmp" git add -A >/dev/null 2>&1
    h=$(GIT_INDEX_FILE="$idx_tmp" git write-tree 2>/dev/null || true)
    rm -f "$idx_tmp"
    printf '%s' "$h"
}

bin_sha() {
    if [ -f "$1" ]; then
        (shasum -a 256 "$1" 2>/dev/null || sha256sum "$1" 2>/dev/null) | awk '{print $1}'
    fi
}

# Skip redundant re-verification inside the commit-msg hook when `./check.sh` or `sh ci/gate.sh` just
# passed on this exact staged tree and installed bootstrap binary.
if [ -n "$in_hook" ] && [ -z "${SC_CHECK_FORCE:-}" ] && [ -n "$hook_tree" ] && [ -n "$stamp_file" ] && [ -f "$stamp_file" ]; then
    read -r st_tree st_bin <"$stamp_file" || true
    cur_bin=$(bin_sha ./super-c)
    boot_bin=$(bin_sha build/bootstrap/test/super-c)
    if [ "$hook_tree" = "$st_tree" ] && [ -n "$cur_bin" ] && [ "$cur_bin" = "$st_bin" ] && [ "$cur_bin" = "$boot_bin" ]; then
        printf 'check: already verified for tree %.12s (skipping; set SC_CHECK_FORCE=1 to re-run)\n' "$hook_tree"
        exit 0
    fi
fi

# Serialize concurrent runs across git worktrees of this repo so they do not contend on CPU or the
# shared $HOME/.super-c/cache (later worktrees reuse the warm prelude/prove cache). Held via kernel
# flock in a re-exec wrapper so crashes/SIGKILL release automatically; set SC_NO_CHECK_LOCK=1 to opt out.
if [ -z "${SC_CHECK_LOCKED:-}" ] && [ -z "${SC_NO_CHECK_LOCK:-}" ] && [ -n "$common_dir" ]; then
    if command -v python3 >/dev/null 2>&1; then
        SC_CHECK_LOCKED=1 SC_CHECK_IN_HOOK="$in_hook" SC_CHECK_HOOK_TREE="$hook_tree" \
            exec python3 -c '
import os, signal, subprocess, sys, time
try:
    import fcntl
except ImportError:
    fcntl = None
lock_path, script = sys.argv[1], sys.argv[2]
fd = None
locked = False
proc = None
def on_sigterm(_signum, _frame):
    if proc is not None and proc.poll() is None:
        proc.terminate()
    else:
        sys.exit(143)
signal.signal(signal.SIGTERM, on_sigterm)
try:
    if fcntl is not None:
        try:
            fd = os.open(lock_path, os.O_CREAT | os.O_RDWR, 0o644)
        except OSError as exc:
            sys.stderr.write(f"check: warning: cannot open lock {lock_path} ({exc}); continuing unlocked\n")
            fd = None
        if fd is not None:
            try:
                fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                holder = os.pread(fd, 256, 0).decode(errors="replace").strip()
                if not holder:
                    time.sleep(0.01)
                    holder = os.pread(fd, 256, 0).decode(errors="replace").strip()
                sys.stderr.write(f"check: waiting for cross-worktree lock ({holder or lock_path})...\n")
                sys.stderr.flush()
                try:
                    fcntl.flock(fd, fcntl.LOCK_EX)
                except KeyboardInterrupt:
                    sys.exit(130)
            locked = True
            os.ftruncate(fd, 0)
            os.pwrite(fd, f"pid={os.getpid()} dir={os.getcwd()}\n".encode(), 0)
    proc = subprocess.Popen(["sh", script] + sys.argv[3:])
    while True:
        try:
            rc = proc.wait()
            break
        except KeyboardInterrupt:
            pass
finally:
    if fd is not None:
        if locked:
            try:
                os.ftruncate(fd, 0)
            except OSError:
                pass
        os.close(fd)
sys.exit(128 - rc if rc < 0 else rc)
' "$common_dir/check.lock" "$0" "$@"
    elif command -v flock >/dev/null 2>&1; then
        if ! flock -n "$common_dir/check.lock" true 2>/dev/null; then
            holder=$(cat "$common_dir/check.lock" 2>/dev/null || true)
            printf 'check: waiting for cross-worktree lock (%s)...\n' "${holder:-$common_dir/check.lock}" >&2
        fi
        SC_CHECK_LOCKED=1 SC_CHECK_IN_HOOK="$in_hook" SC_CHECK_HOOK_TREE="$hook_tree" \
            exec flock "$common_dir/check.lock" sh "$0" "$@"
    fi
fi

tmp=$(mktemp -d)
bg_pids=""
kill_tree() {
    for c in $(pgrep -P "$1" 2>/dev/null || true); do
        kill_tree "$c"
    done
    kill "$1" 2>/dev/null || true
}
cleanup() {
    for p in $bg_pids; do
        kill_tree "$p"
    done
    rm -rf "$tmp"
}
trap cleanup EXIT

# Detect Apple Silicon efficiency cores: off-critical-path lanes run pinned to E-cores
# (`taskpolicy -c maintenance`, ~6x lower energy/work) overlapped with the P-core test suite.
has_ecores=0
pcores=0
if [ "$(uname -s)" = Darwin ] && command -v taskpolicy >/dev/null 2>&1 && [ "$(sysctl -n hw.perflevel1.physicalcpu 2>/dev/null || echo 0)" -gt 0 ]; then
    has_ecores=1
    pcores=$(sysctl -n hw.perflevel0.physicalcpu 2>/dev/null || echo 0)
fi

# Share the persistent keyed cache across lint, tests, concurrency exercisers, and cross-gate runs
# unless the caller configured an explicit SC_TEST_CACHE_DIR.
if [ -z "${SC_TEST_CACHE_DIR:-}" ] && [ -n "${HOME:-}" ]; then
    if mkdir -p "$HOME/.super-c/cache" 2>/dev/null && [ -w "$HOME/.super-c/cache" ]; then
        SC_TEST_CACHE_DIR="$HOME/.super-c/cache"
        export SC_TEST_CACHE_DIR
    fi
fi

# Auto-detect local WASI SDK when wasmtime is installed so wasm32 tests run locally too.
if [ -z "${WASI_SDK_PATH:-}" ] && command -v wasmtime >/dev/null 2>&1 && [ -x "$HOME/wasi-sdk/bin/clang" ] && [ -d "$HOME/wasi-sdk/share/wasi-sysroot" ]; then
    WASI_SDK_PATH="$HOME/wasi-sdk"
    export WASI_SDK_PATH
fi

# 1) Fast fail: canonical formatting + host-target lint (including `--const` check in one pass).
# Non-host targets run in parallel on P-cores on non-Apple-Silicon hosts, or overlapped on E-cores
# alongside the test suite on Apple Silicon.
host_target="macos"
case "$(uname -s)" in
    Linux) host_target="linux" ;;
    MINGW*|MSYS*|CYGWIN*) host_target="windows" ;;
esac

if [ "$has_ecores" = 1 ]; then
    printf 'check: formatting (fmt --check) and host lint (%s + --const)\n' "$host_target"
else
    printf 'check: formatting (fmt --check) and lint (macos, linux, windows, wasm + --const) in parallel\n'
fi

(
    SC_LEAK_CHECK=fatal ./super-c fmt --check >"$tmp/fmt.out" 2>&1
) &
pid_fmt=$!

(
    SC_LEAK_CHECK=fatal ./super-c lint --target="$host_target" --const >"$tmp/lint-$host_target.out" 2>&1
) &
pid_lint_host=$!

other_targets=""
for target in macos linux windows wasm; do
    if [ "$target" != "$host_target" ]; then
        other_targets="$other_targets $target"
    fi
done

if [ "$has_ecores" = 0 ]; then
    for target in $other_targets; do
        (
            SC_LEAK_CHECK=fatal ./super-c lint --target="$target" >"$tmp/lint-$target.out" 2>&1
        ) &
        eval "pid_lint_$target=$!"
    done
fi

if ! wait "$pid_fmt"; then
    printf 'check: FAILED -- these files are not canonically formatted:\n' >&2
    sed 's/^/  /' "$tmp/fmt.out" >&2
    printf 'fix with: ./super-c fmt\n' >&2
    wait "$pid_lint_host" 2>/dev/null || true
    if [ "$has_ecores" = 0 ]; then
        for target in $other_targets; do
            eval "p=\$pid_lint_$target"
            wait "$p" 2>/dev/null || true
        done
    fi
    exit 1
fi

if ! wait "$pid_lint_host"; then
    if grep -q "can be declared 'const fn'" "$tmp/lint-$host_target.out"; then
        # Auto-apply `--const --fix` (and fail under a commit hook if the working tree changes).
        before=$(git diff | git hash-object --stdin)
        if ! SC_LEAK_CHECK=fatal ./super-c lint --target="$host_target" --const --fix >"$tmp/lint-const-fix.out" 2>&1; then
            cat "$tmp/lint-const-fix.out" >&2
            printf 'check: FAILED -- lint warnings above (--target=%s) must be fixed (or try: ./super-c lint --fix <file>)\n' "$host_target" >&2
            exit 1
        fi
        if [ "$(git diff | git hash-object --stdin)" != "$before" ]; then
            if [ -n "$in_hook" ]; then
                printf 'check: FAILED -- lint --const --fix declared functions const; stage the fixes and commit again (modified files):\n' >&2
                git diff --name-only | sed 's/^/  /' >&2
                exit 1
            fi
            printf 'check: lint --const --fix declared functions const in the working tree\n'
        fi
    else
        cat "$tmp/lint-$host_target.out" >&2
        printf 'check: FAILED -- lint warnings above (--target=%s) must be fixed (or try: ./super-c lint --fix <file>)\n' "$host_target" >&2
        exit 1
    fi
fi

if [ "$has_ecores" = 0 ]; then
    lint_failed=""
    for target in $other_targets; do
        eval "p=\$pid_lint_$target"
        if ! wait "$p"; then
            cat "$tmp/lint-$target.out" >&2
            if [ -z "$lint_failed" ]; then
                lint_failed=$target
            fi
        fi
    done
    if [ -n "$lint_failed" ]; then
        printf 'check: FAILED -- lint warnings above (--target=%s) must be fixed (or try: ./super-c lint --fix <file>)\n' "$lint_failed" >&2
        exit 1
    fi
fi

# 2) Bootstrap from the latest release binary (cached locally per release tag) BEFORE running tests,
# cross-gate, or gate.sh: every later step runs the fresh `--profile=test` binary (never a stale debug
# `./super-c`), and `build/test-bin/super-c` reuses `build/bootstrap/test/super-c` instead of rebuilding
# the compiler a second time inside `super-c test`.
printf 'check: bootstrap rebuild from the latest release\n'
bcache_write="${SC_BOOTSTRAP_CACHE:-}"
home_cache="${XDG_CACHE_HOME:-$HOME/.cache}/super-c/bootstrap"
tmp_cache="${TMPDIR:-/tmp}/super-c-bootstrap"
if [ -z "$bcache_write" ]; then
    if mkdir -p "$home_cache" 2>/dev/null && [ -w "$home_cache" ]; then
        bcache_write="$home_cache"
    else
        bcache_write="$tmp_cache"
        mkdir -p "$bcache_write" 2>/dev/null || true
    fi
fi

find_cached_bootstrap() {
    tag=$1
    for dir in "${SC_BOOTSTRAP_CACHE:-}" "$home_cache" "$tmp_cache"; do
        [ -n "$dir" ] || continue
        if [ -n "$tag" ]; then
            if [ -x "$dir/$tag/super-c" ]; then
                printf '%s' "$dir/$tag/super-c"
                return 0
            fi
        else
            ct=$(cat "$dir/latest.tag" 2>/dev/null || true)
            if [ -n "$ct" ] && [ -x "$dir/$ct/super-c" ]; then
                printf '%s\t%s' "$ct" "$dir/$ct/super-c"
                return 0
            fi
        fi
    done
    return 1
}

rel_tag=$(gh release view --json tagName --jq .tagName 2>/dev/null || true)
boot_bin=""
if [ -n "$rel_tag" ] && hit=$(find_cached_bootstrap "$rel_tag"); then
    boot_bin="$hit"
    printf 'check: using cached release bootstrap (%s)\n' "$rel_tag"
elif [ -n "$rel_tag" ]; then
    if gh release download "$rel_tag" --pattern super-c-macos-arm64.tar.gz --dir "$tmp"; then
        tar xzf "$tmp/super-c-macos-arm64.tar.gz" -C "$tmp" super-c-macos-arm64/super-c
        chmod +x "$tmp/super-c-macos-arm64/super-c"
        if [ -n "$bcache_write" ] && mkdir -p "$bcache_write/$rel_tag" 2>/dev/null; then
            cp "$tmp/super-c-macos-arm64/super-c" "$bcache_write/$rel_tag/super-c.tmp.$$" 2>/dev/null &&
                mv -f "$bcache_write/$rel_tag/super-c.tmp.$$" "$bcache_write/$rel_tag/super-c" 2>/dev/null || true
            printf '%s\n' "$rel_tag" >"$bcache_write/latest.tag" 2>/dev/null || true
        fi
        boot_bin="$tmp/super-c-macos-arm64/super-c"
    fi
else
    # Offline or sandboxed: fall back to the most recently cached release binary when present.
    if hit=$(find_cached_bootstrap ""); then
        cached_tag=${hit%%	*}
        boot_bin=${hit#*	}
        printf 'check: using cached release bootstrap (%s; gh offline/sandboxed)\n' "$cached_tag"
    elif gh release download --pattern super-c-macos-arm64.tar.gz --dir "$tmp"; then
        tar xzf "$tmp/super-c-macos-arm64.tar.gz" -C "$tmp" super-c-macos-arm64/super-c
        chmod +x "$tmp/super-c-macos-arm64/super-c"
        boot_bin="$tmp/super-c-macos-arm64/super-c"
    fi
fi

if [ -z "$boot_bin" ] || [ ! -x "$boot_bin" ]; then
    printf 'check: FAILED -- could not download the release bootstrap binary (gh auth / network?)\n' >&2
    exit 1
fi
rm -f ./super-c
cp "$boot_bin" ./super-c
chmod +x ./super-c

if ! ./super-c build --bootstrap-tags -fno-prove --out-dir="$tmp/stage0" -o stage0-super-c; then
    printf 'check: FAILED -- the release binary cannot build the current source\n' >&2
    exit 1
fi
# Under the test profile (optimized, overflow checks kept): every later step runs this compiler.
if ! SC_LEAK_CHECK=fatal ./stage0-super-c build --profile=test --out-dir=build/bootstrap; then
    rm -f stage0-super-c
    printf 'check: FAILED -- two-stage rebuild from the release bootstrap broke (see build output above)\n' >&2
    exit 1
fi
rm -f stage0-super-c

# Reuse the freshly built `build/bootstrap/test/super-c` as `build/test-bin/super-c` so `super-c test`
# builds only `__tests` without compiling the compiler binary a second time.
mkdir -p build/test-bin
ln -f build/bootstrap/test/super-c build/test-bin/super-c 2>/dev/null || cp -f build/bootstrap/test/super-c build/test-bin/super-c

run_hunts() {
    hunts="parallel_smoke race_hunt cancel_hunt queue_hunt io_hunt blocking_hunt mutex_hunt"
    for prog in $hunts; do
        (
            if ! ./super-c build "ci/$prog.spc" --out-dir="$tmp/hunt-$prog-build" -o "$tmp/hunt-$prog" >"$tmp/hunt-$prog.build.log" 2>&1; then
                printf 'build' >"$tmp/hunt-$prog.stage"
                exit 1
            fi
            if ! "$tmp/hunt-$prog" >/dev/null 2>"$tmp/hunt-$prog.run.log"; then
                printf 'run' >"$tmp/hunt-$prog.stage"
                exit 1
            fi
        ) &
        eval "pid_hunt_$prog=$!"
    done
    hunt_fail=""
    for prog in $hunts; do
        eval "p=\$pid_hunt_$prog"
        if ! wait "$p"; then
            stage=$(cat "$tmp/hunt-$prog.stage" 2>/dev/null || echo run)
            if [ "$stage" = build ]; then
                printf 'check: FAILED -- could not build ci/%s.spc\n' "$prog" >&2
                cat "$tmp/hunt-$prog.build.log" >&2
            else
                printf 'check: FAILED -- ci/%s.spc:\n' "$prog" >&2
                cat "$tmp/hunt-$prog.run.log" >&2
            fi
            hunt_fail=$prog
        fi
    done
    [ -z "$hunt_fail" ]
}

# 3) On Apple Silicon, overlap fast independent off-critical-path checks on the E-cores
# (`taskpolicy -c maintenance`, ~6x lower energy/work, zero P-core contention) while the P-cores
# run the test suite and remaining cross-gate lanes. The queue (non-host lints, hunts, corpus)
# takes ~65s on 4 E-cores and finishes well inside the ~250s P-core window even under system load.
pid_ecore=""
if [ "$has_ecores" = 1 ]; then
    printf 'check: launching background E-core queue (cross-target lint, concurrency exercisers, corpus)\n'
    taskpolicy -c maintenance sh -c '
        set -e
        tmp="$1"
        other_targets="$2"
        # a) Non-host target lints in parallel on the E-cores.
        for target in $other_targets; do
            (
                SC_LEAK_CHECK=fatal ./super-c lint --target="$target" >"$tmp/lint-$target.out" 2>&1
            ) &
            eval "pid_lint_$target=$!"
        done
        lint_failed=""
        for target in $other_targets; do
            eval "p=\$pid_lint_$target"
            if ! wait "$p"; then
                cat "$tmp/lint-$target.out" >&2
                if [ -z "$lint_failed" ]; then lint_failed=$target; fi
            fi
        done
        if [ -n "$lint_failed" ]; then
            printf "check: FAILED -- lint warnings above (--target=%s) must be fixed\n" "$lint_failed" >&2
            exit 1
        fi
        # b) Concurrency exercisers.
        hunts="parallel_smoke race_hunt cancel_hunt queue_hunt io_hunt blocking_hunt mutex_hunt"
        for prog in $hunts; do
            (
                if ! ./super-c build "ci/$prog.spc" --out-dir="$tmp/hunt-$prog-build" -o "$tmp/hunt-$prog" >"$tmp/hunt-$prog.build.log" 2>&1; then
                    printf build >"$tmp/hunt-$prog.stage"; exit 1
                fi
                if ! "$tmp/hunt-$prog" >/dev/null 2>"$tmp/hunt-$prog.run.log"; then
                    printf run >"$tmp/hunt-$prog.stage"; exit 1
                fi
            ) &
            eval "pid_hunt_$prog=$!"
        done
        hunt_fail=""
        for prog in $hunts; do
            eval "p=\$pid_hunt_$prog"
            if ! wait "$p"; then
                stage=$(cat "$tmp/hunt-$prog.stage" 2>/dev/null || echo run)
                if [ "$stage" = build ]; then
                    printf "check: FAILED -- could not build ci/%s.spc\n" "$prog" >&2
                    cat "$tmp/hunt-$prog.build.log" >&2
                else
                    printf "check: FAILED -- ci/%s.spc:\n" "$prog" >&2
                    cat "$tmp/hunt-$prog.run.log" >&2
                fi
                hunt_fail=$prog
            fi
        done
        [ -z "$hunt_fail" ] || exit 1
        # c) Cross-target lowering corpus (Lane 1 of cross_gate.sh).
        sh ci/cross_gate.sh --no-build --only-corpus
    ' _ "$tmp" "$other_targets" >"$tmp/ecore.log" 2>&1 &
    pid_ecore=$!
    bg_pids="$bg_pids $pid_ecore"
fi

# 4) Full test suite (leak-gated, LIR-verified): build `__tests` reusing `build/bootstrap/test/super-c`,
# then run `__tests` without `SC_TEST_SUPERC` so nested `super-c test` cases build their own binaries.
# On Apple Silicon while the E-core queue is active, cap P-core test workers to `pcores` so heavy
# tests stay on P-cores instead of competing with the E-core queue.
test_build_jobs=""
test_run_jobs=""
if [ "$has_ecores" = 1 ] && [ "$pcores" -gt 0 ]; then
    test_build_jobs="--jobs=$pcores"
    test_run_jobs="--jobs=$pcores --test-jobs=$pcores"
fi
printf 'check: tests\n'
if ! SC_LEAK_CHECK=fatal SC_LIR=1 SC_TEST_SUPERC="$PWD/build/bootstrap/test/super-c" ./super-c test --no-run --quiet $test_build_jobs; then
    printf 'check: FAILED -- could not build test suite\n' >&2
    exit 1
fi
if ! SC_LEAK_CHECK=fatal SC_LIR=1 ./super-c test --no-build --quiet $test_run_jobs; then
    printf 'check: FAILED -- test failures above\n' >&2
    exit 1
fi

if [ "$has_ecores" = 1 ]; then
    # 5) Remaining cross-target lanes (win/x64, wasm-release, wasmtime-simd, rosetta-x64, c-compare).
    printf 'check: cross-target lowering (SC_CG_VERIFY=1) and local execution (wasmtime / Rosetta 2)\n'
    if ! sh ci/cross_gate.sh --no-build --no-corpus; then
        printf 'check: FAILED -- ci/cross_gate.sh (above)\n' >&2
        exit 1
    fi
    if [ -z "${SC_GATE_OUTER:-}" ]; then
        printf 'check: correctness gate core (ci/gate.sh --core)\n'
        if ! SC_TEST_CC="${SC_TEST_CC:-cc}" sh ci/gate.sh --core; then
            printf 'check: FAILED -- ci/gate.sh --core (above)\n' >&2
            exit 1
        fi
    fi
    printf 'check: waiting for background E-core queue (cross-target lint, hunts, corpus)\n'
    if ! wait "$pid_ecore"; then
        cat "$tmp/ecore.log" >&2
        printf 'check: FAILED -- background E-core queue (above)\n' >&2
        exit 1
    fi
    bg_pids=""
    cat "$tmp/ecore.log"
else
    printf 'check: concurrency exercisers (parallel)\n'
    if ! run_hunts; then
        exit 1
    fi
    printf 'check: cross-target lowering (SC_CG_VERIFY=1) and local execution (wasmtime / Rosetta 2)\n'
    if ! sh ci/cross_gate.sh --no-build; then
        printf 'check: FAILED -- ci/cross_gate.sh (above)\n' >&2
        exit 1
    fi
    if [ -z "${SC_GATE_OUTER:-}" ]; then
        printf 'check: correctness gate core (ci/gate.sh --core)\n'
        if ! SC_TEST_CC="${SC_TEST_CC:-cc}" sh ci/gate.sh --core; then
            printf 'check: FAILED -- ci/gate.sh --core (above)\n' >&2
            exit 1
        fi
    fi
fi

if [ -z "${SC_GATE_OUTER:-}" ] && [ -n "$stamp_file" ]; then
    wt=$(worktree_hash)
    sb=$(bin_sha ./super-c)
    if [ -n "$wt" ] && [ -n "$sb" ]; then
        printf '%s %s\n' "$wt" "$sb" >"$stamp_file" 2>/dev/null || true
    fi
fi
printf 'check: OK\n'
