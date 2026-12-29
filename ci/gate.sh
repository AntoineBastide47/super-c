#!/bin/sh
# The correctness gate, one command, with the settings in ci/contract.sh. Run from the repository root
# (or through `super-c command gate`):
#   1. check.sh: canonical formatting, lint per target, the test corpus, the concurrency exercisers, and
#      the two-stage rebuild from the latest release (the compiler builds its own sources);
#   2. the two-generation fixpoint: gen1 and gen2 are byte-identical binaries;
#   3. the worker-count identity, run by generation two: one worker and every core under each
#      task-delay seed emit byte-identical C (`--emit-c`), publish the same package type table and item
#      index, and print the same diagnostics; one worker and every core give byte-identical native objects;
#      optimizing rebuilds after edits of each input class an optimizer job reads run the passes of every
#      body whose optimizer cache entry serves and find the entry's result (`SC_OPT_CACHE_VERIFY=1`);
#   4. the emitted C tree meets the readability rules, and with a C compiler in SC_TEST_CC (the
#      comparison job) every unit compiles under the strict warning set.
# Any failure stops the gate with a nonzero exit. Scratch trees live under $TMPDIR and are removed.
# `sh ci/gate.sh --core` skips step 1: check.sh runs it last, over the compiler its bootstrap step
# installed, and CI runs it after its own build and test steps.
# Partitioned CI modes (each runs a slice of `--core` in parallel):
#   `--fixpoint`:  steps 2, 3 (C + native worker identity across 3 parallel lanes), and 4 (readability).
#   `--opt-cache`: step 3's optimizer cache verification (`SC_OPT_CACHE_VERIFY=1`).
#   `--strict-c`:  one `--emit-c` build + step 4's strict C warnings and readability check (`SC_TEST_CC`).
# The generations build under the test profile (optimized, overflow checks kept): every build they run
# is faster.
set -eu
cd "$(dirname "$0")/.."
. ci/contract.sh
mode=${1:-}
case "$mode" in
"" | --core | --fixpoint | --opt-cache | --strict-c) ;;
*) printf 'usage: sh ci/gate.sh [--core|--fixpoint|--opt-cache|--strict-c]\n' >&2; exit 2 ;;
esac

step() { printf '\ngate: %s\n' "$1"; }
fail() { printf 'gate: FAILED: %s\n' "$1" >&2; exit 1; }
ncpu=$(getconf _NPROCESSORS_ONLN)
# Windows: binaries carry `.exe`.
x=${BINEXT:-}

if [ -z "$mode" ]; then
    step "check.sh (format, lint, tests, concurrency exercisers, release bootstrap)"
    SC_GATE_OUTER=1 ./check.sh
fi

# check.sh leaves ./super-c as the two-stage rebuild of the current source; every step below uses a copy
# of it inside a clean tree so std/ffi resolve there and no cache of this checkout takes part.
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
tree="$tmp/tree"
mkdir -p "$tree"
cp -R src std ffi build.toml "$tree/"
rm -rf "$tree/src/build"
cp "$CONTRACT_BIN$x" "$tree/super-c$x"

# Byte comparison of two emitted trees, minus the accepted nondeterminism.
same_tree() {
    ex=""
    for n in $CONTRACT_NONDET_FILES; do ex="$ex --exclude=$n"; done
    diff -r $ex "$1" "$2"
}

run_opt_cache() {
    # Optimizer cache verification over the small synthetic project and an isolated copy of the compiler tree.
    oc="$tmp/opt-cache"
    mkdir -p "$oc/src"
    printf 'bin = "bin"\nroot = "src/main.spc"\n' >"$oc/build.toml"
    cat >"$oc/src/main.spc" <<'SPC'
import lib;

@noinline
fn uses_k(x: i32) i32 {
    return x * lib::k();
}

@noinline
fn uses_pointer(x: i32) i32 {
    let f = lib::pick();
    return f(x);
}

@noinline
fn uses_rare(x: i32) i32 {
    return lib::rare(x) + 1;
}

@noinline
fn uses_dyn(x: i32) i32 {
    let o: &dyn lib::Op = &lib::TW;
    return o.run(x);
}

@noinline
fn other(x: i32) i32 {
    return x + 2;
}

fn main(args: Vector<str>) i32 {
    let n = args.len() as i32;
    return (uses_k(n) + uses_pointer(n) + uses_rare(n) + uses_dyn(n) + other(n)) & 127;
}
SPC
    lib() {
        printf 'pub fn k() i32 {\n    return %s;\n}\n\n@noinline\npub fn g(x: i32) i32 {\n    return x * 3;\n}\n\n@noinline\npub fn h(x: i32) i32 {\n    return x * 7;\n}\n\npub fn pick() fn(i32) i32 {\n    return %s;\n}\n\n%bpub fn rare(x: i32) i32 {\n    return (x * 5 + 2) ^ (x >> 3) + 7 * x - (x & 9) + (x | 3);\n}\n\npub interface Op {\n    fn run(self: &Self, x: i32) i32;\n}\n\npub struct Twice {\n    pub k: i32,\n}\n\nextend Twice as Op {\n    %bpub fn run(self: &Twice, x: i32) i32 {\n        return (x * 3 + 1) ^ (x >> 2) + 5 * x - (x & 6) + (x | self.k);\n    }\n}\n\npub const TW: Twice = Twice { k: 1 };\n' "$1" "$2" "$3" "$4" >"$oc/src/lib.spc"
    }
    total=0
    ocb() {
        lib "$2" "$3" "$4" "$5"
        ( cd "$oc" && SC_LEAK_CHECK=fatal SC_OPT_CACHE_VERIFY=1 SC_NATIVE_STATS=1 "$tree/gen2-super-c$x" build --profile=release -o bin >/dev/null 2>"$oc/err" ) || { grep -v '^native: ' "$oc/err"; fail "optimizer cache: $1 (above)"; }
        rm -rf "$oc-cold"; mkdir -p "$oc-cold"; cp -R "$oc/src" "$oc/build.toml" "$oc-cold/"
        ( cd "$oc-cold" && SC_LEAK_CHECK=fatal SC_NO_TU_CACHE=1 SC_NO_EMIT_CACHE=1 "$tree/gen2-super-c$x" build --profile=release -o bin >/dev/null 2>&1 ) || fail "optimizer cache: $1: the uncached build failed"
        cmp -s "$oc/bin" "$oc-cold/bin" || fail "optimizer cache: $1: the program is not the uncached build's"
        n=$(sed -n 's/^optimizer: [0-9]* bodies, \([0-9]*\) of them reused$/\1/p' "$oc/err")
        total=$((total + ${n:-0}))
    }
    ocb "the first build" 4 g "// warm\n" "// warm\n    "
    ocb "a callee's code" 5 g "// warm\n" "// warm\n    "
    ocb "a callee's result" 5 h "// warm\n" "// warm\n    "
    ocb "a fact of a symbol a body names" 5 h "@cold\n" "// warm\n    "
    ocb "a fact of a symbol a table load gives" 5 h "@cold\n" "@cold\n    "
    [ "$total" -gt 0 ] || fail "optimizer cache: no entry served the edited project"
    printf '%s\n' "$total" >"$tmp/oc-total"

    # The compiler's tree (own copy so concurrent gen2 builds on $tree never see the appended comment).
    octree="$tmp/oc-tree"
    mkdir -p "$octree"
    cp -R "$tree/src" "$tree/std" "$tree/ffi" "$tree/build.toml" "$octree/"
    if [ ! -d "$tmp/oc-build/test/raw/.opt_cache" ]; then
        ( cd "$octree" && SC_LEAK_CHECK=fatal "$tree/gen2-super-c$x" build --profile=test --out-dir="$tmp/oc-build" -o "$tmp/oc-bin$x" >/dev/null ) || fail "gen2 optimizing build failed"
    fi
    printf '\n// gate: an edit of no code\n' >>"$octree/src/main.spc"
    ( cd "$octree" && SC_LEAK_CHECK=fatal SC_OPT_CACHE_VERIFY=1 SC_NATIVE_STATS=1 "$tree/gen2-super-c$x" build --profile=test --out-dir="$tmp/oc-build" -o "$tmp/oc-bin$x" >/dev/null 2>"$tmp/oc-err" ) || { grep -v '^native: ' "$tmp/oc-err"; fail "an optimizer cache entry is not its job's result (above)"; }
    reused=$(sed -n 's/^optimizer: [0-9]* bodies, \([0-9]*\) of them reused$/\1/p' "$tmp/oc-err")
    [ "${reused:-0}" -gt 0 ] || fail "optimizer cache: no entry served the compiler's rebuild"
    printf '%s\n' "$reused" >"$tmp/oc-reused"
}

if [ "$mode" = "--strict-c" ]; then
    # Emit the compiler's C tree once and check readability + strict C warnings without repeating
    # fixpoint/worker-identity/opt-cache (which the platform `gate` job already runs).
    step "emit C for strict warnings check"
    ( cd "$tree" && SC_LEAK_CHECK=fatal "./super-c$x" build --emit-c --out-dir="$tmp/j1-build" >/dev/null ) || fail "emit-c failed"
elif [ "$mode" = "--opt-cache" ]; then
    cp "$tree/super-c$x" "$tree/gen2-super-c$x"
    step "optimizer cache: rebuilds run the passes of each body whose entry serves and compare (SC_OPT_CACHE_VERIFY=1)"
    run_opt_cache
    echo "gate: $(cat "$tmp/oc-total") entries checked against their jobs over the edits"
    echo "gate: $(cat "$tmp/oc-reused") entries of the compiler checked against their jobs"
    printf '\ngate: OK\n'
    exit 0
else
step "fixpoint: gen1 vs gen2"
# Each generation links under one name (`build/test/super-c`): a binary records it.
( cd "$tree" && SC_LEAK_CHECK=fatal "./super-c$x" build --profile=test >/dev/null )
mv "$tree/build/test/super-c$x" "$tree/gen1-super-c$x"
rm -rf "$tree/build"
( cd "$tree" && SC_LEAK_CHECK=fatal SC_BC_VALIDATE=1 SC_TYPE_VALIDATE=1 "./gen1-super-c$x" build --profile=test >/dev/null )
cmp "$tree/gen1-super-c$x" "$tree/build/test/super-c$x" || fail "gen1 and gen2 are different binaries"
# Generation two runs every build below. Keep gen2's `--profile=test` build tree (`.opt_cache`)
# so `run_opt_cache` verifies all compiler bodies without repeating a cold full-compiler build.
mv "$tree/build/test/super-c$x" "$tree/gen2-super-c$x"
mv "$tree/build" "$tmp/oc-build"
echo "gate: byte-identical"

# One C emission of the tree by gen2 (`--emit-c`): $1 workers, $2 the SC_TASK_DELAY seed (empty = none),
# $3 the record name under $tmp (<name>-build/debug/raw, <name>-types, <name>-err).
gen2_build() {
    ( cd "$tree" && SC_LEAK_CHECK=fatal SC_BC_VALIDATE=1 SC_TYPE_VALIDATE=1 SC_ITEM_STATS=1 SC_TYPE_TABLE="$tmp/$3-types" env ${2:+SC_TASK_DELAY=$2} "./gen2-super-c$x" build --jobs="$1" --emit-c --out-dir="$tmp/$3-build" >/dev/null 2>"$tmp/$3-err" ) || {
        cat "$tmp/$3-err" >&2
        fail "gen2 build $3 (--jobs=$1${2:+, SC_TASK_DELAY=$2}) failed (above)"
    }
}
# The identity of two records: the emitted tree, the type table, the item index digest, the
# diagnostics (stderr without the measurement lines).
same_record() {
    same_tree "$tmp/$1-build/debug/raw" "$tmp/$2-build/debug/raw" || fail "$1 and $2 emitted different C (above)"
    cmp "$tmp/$1-types" "$tmp/$2-types" || fail "$1 and $2 published different type tables"
    da=$(grep -o 'digest [0-9]*' "$tmp/$1-err") ; db=$(grep -o 'digest [0-9]*' "$tmp/$2-err")
    [ -n "$da" ] && [ "$da" = "$db" ] || fail "$1 and $2 built different item indexes ($da vs $db)"
    grep -v '^item-stats' "$tmp/$1-err" >"$tmp/$1-diag" || true
    grep -v '^item-stats' "$tmp/$2-err" >"$tmp/$2-diag" || true
    diff "$tmp/$1-diag" "$tmp/$2-diag" || fail "$1 and $2 printed different diagnostics (above)"
}

# Once gen2 exists, every build below reads the immutable `$tree` (or its own copy for the opt-cache
# edit) into isolated `--out-dir`s. Overlapping the two single-worker builds (`j1` and `nat1`) with the
# multi-worker seeds, native `--jobs=ncpu`, and (unless `--fixpoint`) optimizer-cache verification hides
# the multi-worker work behind the serial `--jobs=1` critical path.
step "worker identity, native identity${mode:+ ($mode)} (parallel gen2 builds)"

# Lane 1 (1 core): single-worker C emission (`j1`). On Apple Silicon, `j1` (~17s) finishes well
# before `nat1` (~26s), so Utility QoS trims its single-core turbo energy without extending the
# critical path.
qos_j1=""
if [ "$(uname -s)" = Darwin ] && command -v taskpolicy >/dev/null 2>&1 && [ "$(sysctl -n hw.perflevel1.physicalcpu 2>/dev/null || echo 0)" -gt 0 ]; then
    qos_j1="taskpolicy -c utility"
fi
( $qos_j1 sh -c 'cd "$1" && SC_LEAK_CHECK=fatal SC_BC_VALIDATE=1 SC_TYPE_VALIDATE=1 SC_ITEM_STATS=1 SC_TYPE_TABLE="$2/j1-types" "./gen2-super-c$3" build --jobs="$4" --emit-c --out-dir="$2/j1-build" >/dev/null 2>"$2/j1-err"' _ "$tree" "$tmp" "$x" "$CONTRACT_WORKERS_MIN" ) >"$tmp/lane-j1.log" 2>&1 &
pid_j1=$!

# Lane 2 (1 core): single-worker native build (`nat1`).
(
    cd "$tree" && SC_LEAK_CHECK=fatal "./gen2-super-c$x" build --jobs="$CONTRACT_WORKERS_MIN" --out-dir="$tmp/nat$CONTRACT_WORKERS_MIN-build" -o "$tmp/nat$CONTRACT_WORKERS_MIN-bin$x" >/dev/null
) >"$tmp/lane-nat1.log" 2>&1 &
pid_nat1=$!

# Lane 3 (remaining cores): multi-worker C emission seeds, multi-worker native build, and (for full/`--core`) optimizer cache.
(
    for seed in $CONTRACT_DELAY_SEEDS; do
        gen2_build "$ncpu" "$seed" "jn$seed"
    done
    ( cd "$tree" && SC_LEAK_CHECK=fatal "./gen2-super-c$x" build --jobs="$ncpu" --out-dir="$tmp/nat$ncpu-build" -o "$tmp/nat$ncpu-bin$x" >/dev/null ) || fail "gen2 native build (--jobs=$ncpu) failed"
    if [ "$mode" != "--fixpoint" ]; then
        run_opt_cache
    fi
) >"$tmp/lane-multi.log" 2>&1 &
pid_multi=$!

lane_fail=0
if ! wait "$pid_j1"; then cat "$tmp/lane-j1.log" >&2; lane_fail=1; fi
if ! wait "$pid_nat1"; then cat "$tmp/lane-nat1.log" >&2; lane_fail=1; fi
if ! wait "$pid_multi"; then cat "$tmp/lane-multi.log" >&2; lane_fail=1; fi
[ "$lane_fail" -eq 0 ] || fail "one or more parallel gen2 gate builds failed (above)"

step "worker identity: --jobs=$CONTRACT_WORKERS_MIN vs --jobs=$ncpu under SC_TASK_DELAY seeds $CONTRACT_DELAY_SEEDS"
for seed in $CONTRACT_DELAY_SEEDS; do
    same_record j1 "jn$seed"
    echo "gate: seed $seed byte-identical"
done

step "native worker identity: --jobs=$CONTRACT_WORKERS_MIN vs --jobs=$ncpu"
same_tree "$tmp/nat$CONTRACT_WORKERS_MIN-build/debug/raw" "$tmp/nat$ncpu-build/debug/raw" || fail "one worker and every core built different native objects (above)"
echo "gate: native objects byte-identical"

if [ "$mode" != "--fixpoint" ]; then
    step "optimizer cache: verified"
    echo "gate: $(cat "$tmp/oc-total") entries checked against their jobs over the edits"
    echo "gate: $(cat "$tmp/oc-reused") entries of the compiler checked against their jobs"
fi
fi

step "readability and strict C warnings"
# The one-worker tree: every record above equals it. `__units` names its compile units (a pack or unity
# file is the only unit of the member files it includes; an object unit holds no C) and `__cflags` their flags.
raw="$tmp/j1-build/debug/raw"
[ -s "$raw/__units" ] || fail "strict warnings: no unit in $raw"
if [ -n "${SC_TEST_CC:-}" ]; then
    strict_cc="$SC_TEST_CC"
    if [ "$strict_cc" = cc ] && [ "$(uname -s)" = Darwin ] && command -v xcrun >/dev/null 2>&1 && resolved_cc=$(xcrun -f clang 2>/dev/null) && [ -x "$resolved_cc" ]; then
        if [ -z "${SDKROOT:-}" ] && resolved_sdk=$(xcrun --show-sdk-path 2>/dev/null) && [ -d "$resolved_sdk" ]; then
            SDKROOT="$resolved_sdk"
            export SDKROOT
        fi
        if [ -n "${SDKROOT:-}" ]; then
            strict_cc="$resolved_cc"
        fi
    fi
    # BSD xargs runs nothing on empty input and exits 0: the list is checked above.
    ( cd "$raw" && while IFS= read -r c; do case $c in *.c) printf '%s\0' "$c" ;; esac; done <__units |
        xargs -0 -n 8 -P "$ncpu" $strict_cc $(cat __cflags) $CONTRACT_STRICT_CFLAGS -fsyntax-only ) || fail "strict warnings (above)"
    echo "gate: $(wc -l <"$raw/__units" | tr -d ' ') units clean"
else
    echo "gate: strict C warnings skipped: SC_TEST_CC names no C compiler (the comparison job's step)"
fi
if grep -rq "$CONTRACT_READABLE_FORBIDDEN" "$raw"; then
    fail "readability: a #line directive in the emitted tree"
fi
for n in $CONTRACT_READABLE_SHARED; do [ -f "$raw/$n" ] || fail "readability: missing shared file $n"; done
for c in $(find "$raw" -name '*.c' | sort); do
    case "${c##*/}" in
    __ext*|__sc_registry.c|__sc_pack*|*__p[0-9]*.c|*__inst.c) continue ;;
    esac
    [ -f "${c%.c}.h" ] || fail "readability: $c has no header beside it"
done

# When run as the full gate (not `--core`), record the verified tree stamp so an immediate `git commit`
# hook skips repeating check.sh over the same tree.
if [ -z "$mode" ]; then
    git_dir=$(git rev-parse --git-dir 2>/dev/null || true)
    if [ -n "$git_dir" ]; then
        idx_tmp=$(mktemp)
        cp "$(git rev-parse --git-path index)" "$idx_tmp" 2>/dev/null || rm -f "$idx_tmp"
        GIT_INDEX_FILE="$idx_tmp" git add -A >/dev/null 2>&1
        wt=$(GIT_INDEX_FILE="$idx_tmp" git write-tree 2>/dev/null || true)
        rm -f "$idx_tmp"
        sb=$( (shasum -a 256 ./super-c 2>/dev/null || sha256sum ./super-c 2>/dev/null) | awk '{print $1}' || true)
        if [ -n "$wt" ] && [ -n "$sb" ]; then
            printf '%s %s\n' "$wt" "$sb" >"$git_dir/.check-stamp" 2>/dev/null || true
        fi
    fi
fi

printf '\ngate: OK\n'
