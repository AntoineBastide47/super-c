#!/bin/sh
# The correctness gate, one command, with the settings in ci/contract.sh. Run from the repository root
# (or through `super-c command gate`):
#   1. check.sh: canonical formatting, lint per target, the test corpus, the concurrency exercisers, and
#      the two-stage rebuild from the latest release (the compiler builds its own sources);
#   2. the std package rules (tools/std_packages over std/packages.toml): no undeclared package, no
#      upward or cyclic tier edge, and no platform FFI outside its exemptions;
#   3. the two-generation fixpoint: gen1 and gen2 are byte-identical binaries;
#   4. the worker-count identity, run by generation two: one worker and every core under each
#      task-delay seed emit byte-identical C (`--emit-c`), publish the same package type table and item
#      index, and print the same diagnostics; one worker and every core give byte-identical native objects;
#      optimizing rebuilds after edits of each input class an optimizer job reads run the passes of every
#      body whose optimizer cache entry serves and find the entry's result (`SC_OPT_CACHE_VERIFY=1`);
#   5. the emitted C tree meets the readability rules, and with a C compiler in SC_TEST_CC (the
#      comparison job) every unit compiles under the strict warning set.
# Any failure stops the gate with a nonzero exit. Scratch trees live under $TMPDIR and are removed.
# `sh ci/gate.sh --core` skips step 1: check.sh runs it last, over the compiler its bootstrap step
# installed, and CI runs it after its own build and test steps.
# The generations build under the test profile (optimized, overflow checks kept): every build they run
# is faster.
set -eu
cd "$(dirname "$0")/.."
. ci/contract.sh
mode=${1:-}
case "$mode" in
"" | --core) ;;
*) printf 'usage: sh ci/gate.sh [--core]\n' >&2; exit 2 ;;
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

step "std packages (tiers, platform FFI)"
SC_LEAK_CHECK=fatal "$CONTRACT_BIN$x" build tools/std_packages --out-dir="$tmp/std-packages" -o "$tmp/std-packages/std-packages$x" >/dev/null || fail "the std package checker does not build"
SC_LEAK_CHECK=fatal "$tmp/std-packages/std-packages$x" std || fail "std package rules (above)"

# Byte comparison of two emitted trees, minus the accepted nondeterminism.
same_tree() {
    ex=""
    for n in $CONTRACT_NONDET_FILES; do ex="$ex --exclude=$n"; done
    diff -r $ex "$1" "$2"
}

step "fixpoint: gen1 vs gen2"
# Each generation links under one name (`build/test/super-c`): a binary records it.
( cd "$tree" && SC_LEAK_CHECK=fatal "./super-c$x" build --profile=test >/dev/null )
mv "$tree/build/test/super-c$x" "$tree/gen1-super-c$x"
rm -rf "$tree/build"
( cd "$tree" && SC_LEAK_CHECK=fatal SC_BC_VALIDATE=1 SC_TYPE_VALIDATE=1 "./gen1-super-c$x" build --profile=test >/dev/null )
cmp "$tree/gen1-super-c$x" "$tree/build/test/super-c$x" || fail "gen1 and gen2 are different binaries"
# Generation two runs every build below.
mv "$tree/build/test/super-c$x" "$tree/gen2-super-c$x"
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

step "worker identity: --jobs=$CONTRACT_WORKERS_MIN vs --jobs=$ncpu under SC_TASK_DELAY seeds $CONTRACT_DELAY_SEEDS"
gen2_build "$CONTRACT_WORKERS_MIN" "" j1
for seed in $CONTRACT_DELAY_SEEDS; do
    gen2_build "$ncpu" "$seed" "jn$seed"
    same_record j1 "jn$seed"
    echo "gate: seed $seed byte-identical"
done

step "native worker identity: --jobs=$CONTRACT_WORKERS_MIN vs --jobs=$ncpu"
for j in "$CONTRACT_WORKERS_MIN" "$ncpu"; do
    ( cd "$tree" && SC_LEAK_CHECK=fatal "./gen2-super-c$x" build --jobs="$j" --out-dir="$tmp/nat$j-build" -o "$tmp/nat$j-bin$x" >/dev/null ) || fail "gen2 native build (--jobs=$j) failed"
done
same_tree "$tmp/nat$CONTRACT_WORKERS_MIN-build/debug/raw" "$tmp/nat$ncpu-build/debug/raw" || fail "one worker and every core built different native objects (above)"
echo "gate: native objects byte-identical"

step "optimizer cache: rebuilds run the passes of each body whose entry serves and compare (SC_OPT_CACHE_VERIFY=1)"
# Every input class a job reads changes once, an edit each, and no edit moves a line: an entry that served
# a body whose input changed would stop the build (`lir::ocache`); each program is the uncached build's.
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
# lib.spc of variant <k> <f> <rare cold> <run cold>: the value `k` returns (a callee its callers inline), the
# function `pick` returns (a callee's result), `@cold` on `rare` (a fact of a symbol the body names) and on
# `Twice::run` (a fact of a symbol a load from a conformance table gives the body, `fold_ptr`), each a line
# of its own either way, so no edit moves a line.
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
echo "gate: $total entries checked against their jobs over the edits"
# The compiler's tree: an edit of no code compiles one module again, and every entry its bodies take is checked.
cp "$tree/src/main.spc" "$tmp/main.spc.orig"
( cd "$tree" && SC_LEAK_CHECK=fatal "./gen2-super-c$x" build --profile=release --out-dir="$tmp/oc-build" -o "$tmp/oc-bin$x" >/dev/null ) || fail "gen2 optimizing build failed"
printf '\n// gate: an edit of no code\n' >>"$tree/src/main.spc"
( cd "$tree" && SC_LEAK_CHECK=fatal SC_OPT_CACHE_VERIFY=1 SC_NATIVE_STATS=1 "./gen2-super-c$x" build --profile=release --out-dir="$tmp/oc-build" -o "$tmp/oc-bin$x" >/dev/null 2>"$tmp/oc-err" ) || { grep -v '^native: ' "$tmp/oc-err"; fail "an optimizer cache entry is not its job's result (above)"; }
cp "$tmp/main.spc.orig" "$tree/src/main.spc"
reused=$(sed -n 's/^optimizer: [0-9]* bodies, \([0-9]*\) of them reused$/\1/p' "$tmp/oc-err")
[ "${reused:-0}" -gt 0 ] || fail "optimizer cache: no entry served the compiler's rebuild"
echo "gate: $reused entries of the compiler checked against their jobs"

step "readability and strict C warnings"
# The one-worker tree: every record above equals it. `__units` names its compile units (a pack or unity
# file is the only unit of the member files it includes; an object unit holds no C) and `__cflags` their flags.
raw="$tmp/j1-build/debug/raw"
[ -s "$raw/__units" ] || fail "strict warnings: no unit in $raw"
if [ -n "${SC_TEST_CC:-}" ]; then
    # BSD xargs runs nothing on empty input and exits 0: the list is checked above.
    ( cd "$raw" && while IFS= read -r c; do case $c in *.c) printf '%s\0' "$c" ;; esac; done <__units |
        xargs -0 -n 8 -P "$ncpu" $SC_TEST_CC $(cat __cflags) $CONTRACT_STRICT_CFLAGS -fsyntax-only ) || fail "strict warnings (above)"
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
printf '\ngate: OK\n'
