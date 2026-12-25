#!/bin/sh
set -e

# Detect commit-hook invocation before unsetting GIT_* so we can skip an already-verified exact tree.
in_hook=${GIT_INDEX_FILE:+1}
hook_tree=""
if [ -n "$in_hook" ]; then
    hook_tree=$(git write-tree 2>/dev/null || true)
fi
git_dir=$(git rev-parse --git-dir 2>/dev/null || true)
stamp_file=""
if [ -n "$git_dir" ]; then
    stamp_file="$git_dir/.check-stamp"
fi

# Run as a git hook, this script inherits the repository-local GIT_* variables (GIT_DIR, GIT_INDEX_FILE, ...).
# Tests that run git in their own scratch repositories would act on THIS repository through them.
unset $(git rev-parse --local-env-vars)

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

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# 1) Formatting + 2) Full lint across all 4 targets in parallel (all read-only); any failure stops the check.
printf 'check: formatting (fmt --check) and lint (macos, linux, windows, wasm) in parallel\n'
(
    SC_LEAK_CHECK=fatal ./super-c fmt --check >"$tmp/fmt.out" 2>&1
) &
pid_fmt=$!

for target in macos linux windows wasm; do
    (
        SC_LEAK_CHECK=fatal ./super-c lint --target="$target" >"$tmp/lint-$target.out" 2>&1
    ) &
    eval "pid_lint_$target=$!"
done

if ! wait "$pid_fmt"; then
    printf 'check: FAILED -- these files are not canonically formatted:\n' >&2
    sed 's/^/  /' "$tmp/fmt.out" >&2
    printf 'fix with: ./super-c fmt\n' >&2
    for target in macos linux windows wasm; do
        eval "p=\$pid_lint_$target"
        wait "$p" 2>/dev/null || true
    done
    exit 1
fi

lint_failed=""
for target in macos linux windows wasm; do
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

# 2b) Every function the const lint proves evaluable is a `const fn` (its suggestions are the same on every
# target). The check applies the fix and goes on. Under a commit hook (git sets GIT_INDEX_FILE) git built
# the commit already, so a change fails the check there: stage the files and commit again.
printf 'check: const fn (lint --const --fix)\n'
before=$(git diff | git hash-object --stdin)
if ! SC_LEAK_CHECK=fatal ./super-c lint --const --fix >/dev/null; then
    printf 'check: FAILED -- lint --const --fix left the warnings above\n' >&2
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

# Auto-detect local WASI SDK when wasmtime is installed so wasm32 tests run locally too.
if [ -z "${WASI_SDK_PATH:-}" ] && command -v wasmtime >/dev/null 2>&1 && [ -x "$HOME/wasi-sdk/bin/clang" ] && [ -d "$HOME/wasi-sdk/share/wasi-sysroot" ]; then
    WASI_SDK_PATH="$HOME/wasi-sdk"
    export WASI_SDK_PATH
fi

# 3) Full test suite with the current compiler (built first if stale), leak-gated: every process in
# the run (compiler, harness, spawned servers, compiled fixtures) exits nonzero on leaks/double frees.
# SC_LIR checks both builds (the compiler under test and the suite) with LIR: every body lowers and
# passes the verifier (a module the per-TU cache replays passed it when recorded); the C is the same.
# The evaluator and the text form have their own tests (tests/codegen/lir_eval_test.spc, lir_test.spc).
printf 'check: tests\n'
if ! SC_LEAK_CHECK=fatal SC_LIR=1 ./super-c test --quiet; then
    printf 'check: FAILED -- test failures above\n' >&2
    exit 1
fi

# 3b) The concurrency exercisers, compiled and run in parallel in isolated scratch paths: each checks its
# counts and bounds its waits, so a lost wake or a broken count fails it with a nonzero exit.
printf 'check: concurrency exercisers (parallel)\n'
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
if [ -n "$hunt_fail" ]; then
    exit 1
fi

# 3c) Cross-target release lowering + SC_CG_VERIFY=1 (linux/x86_64 + v3/v4, windows/x86_64 + v3,
# linux/aarch64, wasm/wasm32) and local cross-platform execution (wasmtime + Rosetta 2 x86-64).
printf 'check: cross-target lowering (SC_CG_VERIFY=1) and local execution (wasmtime / Rosetta 2)\n'
if ! sh ci/cross_gate.sh --no-build; then
    printf 'check: FAILED -- ci/cross_gate.sh (above)\n' >&2
    exit 1
fi

# 4) Bootstrap from the latest release binary (cached locally per release tag so commits avoid repeated
# network downloads and work inside a network-restricted sandbox when already cached).
# Stage 0: the release binary builds current source (`--bootstrap-tags`, `-fno-prove`: the release's prover
# may be weaker than the source's proofs need). Stage 0 then rebuilds itself, checking every proof: two
# generations from current source.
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
cp "$boot_bin" ./super-c
chmod +x ./super-c

if ! ./super-c build --bootstrap-tags -fno-prove --out-dir="$tmp/stage0" -o stage0-super-c; then
    printf 'check: FAILED -- the release binary cannot build the current source\n' >&2
    exit 1
fi
# Under the test profile (optimized, overflow checks kept), in a tree of its own (the test runner's is
# build/test): every later step runs this compiler.
if ! SC_LEAK_CHECK=fatal ./stage0-super-c build --profile=test --out-dir=build/bootstrap; then
    rm -f stage0-super-c
    printf 'check: FAILED -- two-stage rebuild from the release bootstrap broke (see build output above)\n' >&2
    exit 1
fi
rm -f stage0-super-c

# 5) The correctness gate's own checks over the rebuilt compiler (ci/gate.sh --core): the two-generation
# fixpoint of the binaries under the validation switches, the one-worker and every-core identity under
# each task-delay seed (emitted C, type table, item index digest, diagnostics, native objects), and the
# readability of the emitted C and its compile under the strict warning set, by SC_TEST_CC, else by cc. The
# full gate runs them itself, so it skips this step.
if [ -z "${SC_GATE_OUTER:-}" ]; then
    printf 'check: correctness gate core (ci/gate.sh --core)\n'
    if ! SC_TEST_CC="${SC_TEST_CC:-cc}" sh ci/gate.sh --core; then
        printf 'check: FAILED -- ci/gate.sh --core (above)\n' >&2
        exit 1
    fi
    if [ -n "$stamp_file" ]; then
        wt=$(worktree_hash)
        sb=$(bin_sha ./super-c)
        if [ -n "$wt" ] && [ -n "$sb" ]; then
            printf '%s %s\n' "$wt" "$sb" >"$stamp_file" 2>/dev/null || true
        fi
    fi
fi
printf 'check: OK\n'
