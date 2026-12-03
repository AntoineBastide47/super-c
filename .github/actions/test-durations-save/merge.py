import glob
import os
import re
import shutil
import statistics

# Merge each lane's shard files (shards/durations-<lane>-<k>.tsv, the tests each shard ran) into
# out/<lane>.tsv with:
#   1. Per-shard machine-speed normalization: scales each shard's measurements to the lane's median speed
#      ratio against its previous durations so one slow/fast CI VM cannot skew the next split.
#   2. Clamped exponential moving average (EMA): blends normalized measurements with previous durations so
#      single-run bursts do not cause shard assignments to oscillate across runs.
#   3. Preservation of untouched lanes and missing shards.
# SHARDS: "<lane>=<count> ...".
EMA_ALPHA = 0.35
CLAMP_LO = 0.4
CLAMP_HI = 2.5
CLAMP_MIN_OLD = 0.5
RATIO_MIN_OLD = 0.05
RATIO_MIN_TESTS = 10
RATIO_MIN_SUM = 5.0

shards = dict((k, int(v)) for k, v in (x.split("=") for x in os.environ["SHARDS"].split()))
os.makedirs("out", exist_ok=True)
rows = [
    "| lane | tests | total s | measured shard s | shard speed | planned shard s |",
    "|---|---|---|---|---|---|",
]


# The (seconds, test) rows of a durations file.
def rows_of(f):
    for line in open(f):
        if line.startswith("#") or "\t" not in line:
            continue
        secs, name = line.rstrip("\r\n").split("\t", 1)
        yield float(secs), name


def clamp(v, lo, hi):
    return lo if v < lo else (hi if v > hi else v)


# Preserve any existing lane files not listed in SHARDS (e.g. when test-durations.yml runs a subset).
for existing in sorted(glob.glob("tests/durations/*.tsv")):
    lane = os.path.splitext(os.path.basename(existing))[0]
    if lane not in shards:
        shutil.copy(existing, os.path.join("out", f"{lane}.tsv"))

for lane, n in shards.items():
    per_raw = {}
    shard_rows = {}
    for f in sorted(glob.glob(f"shards/durations-{lane}-*.tsv")):
        k = int(re.search(r"-(\d+)\.tsv$", f).group(1))
        items = {}
        for secs, name in rows_of(f):
            items[name] = secs
            per_raw[k] = per_raw.get(k, 0.0) + secs
        shard_rows[k] = items

    old_path = f"tests/durations/{lane}.tsv"
    old_times = dict((name, secs) for secs, name in rows_of(old_path)) if os.path.exists(old_path) else {}

    if not shard_rows:
        # Not measured (every shard failed before recording): the lane keeps its current file.
        if os.path.exists(old_path):
            shutil.copy(old_path, f"out/{lane}.tsv")
        rows.append(f"| {lane} | not measured{', kept' if os.path.exists(old_path) else ''} | | | | |")
        continue

    # Estimate each shard's relative VM speed using the median per-test ratio against previous durations
    # (median is immune to single-test spikes) and normalize inter-shard skew.
    ratios = {}
    if old_times:
        for k, items in shard_rows.items():
            per_test = []
            old_sum = 0.0
            for name, secs in items.items():
                prev = old_times.get(name)
                if prev is not None and prev >= RATIO_MIN_OLD and secs > 0.0:
                    per_test.append(secs / prev)
                    old_sum += prev
            if len(per_test) >= RATIO_MIN_TESTS or old_sum >= RATIO_MIN_SUM:
                ratios[k] = clamp(statistics.median(per_test), CLAMP_LO, CLAMP_HI)
    ref_ratio = statistics.median(ratios.values()) if len(ratios) >= 2 else None

    times = {}
    for k, items in shard_rows.items():
        scale = (ref_ratio / ratios[k]) if (ref_ratio is not None and k in ratios) else 1.0
        for name, secs in items.items():
            norm = secs * scale
            prev = old_times.get(name)
            if prev is not None:
                if prev >= CLAMP_MIN_OLD:
                    norm = clamp(norm, prev * CLAMP_LO, prev * CLAMP_HI)
                times[name] = EMA_ALPHA * norm + (1.0 - EMA_ALPHA) * prev
            else:
                times[name] = norm

    # Without the times of a shard that failed before recording, keep its previous durations.
    # A lane every shard measured drops tests the suite no longer has.
    kept = 0
    if len(shard_rows) < n and old_times:
        for name, secs in old_times.items():
            if name not in times:
                times[name] = secs
                kept += 1

    with open(f"out/{lane}.tsv", "w", newline="\n") as o:
        o.write("# super-c test --test-record-durations: seconds per test, read to balance --test-shard\n")
        for name in sorted(times):
            o.write(f"{times[name]:.2f}\t{name}\n")

    # The runner's split: the longest first, each to the shard with the least time so far.
    load = [0.0] * n
    for name in sorted(times, key=lambda t: -times[t]):
        load[load.index(min(load))] += times[name]
    measured = " / ".join(f"{per_raw.get(k, 0):.0f}" for k in range(1, n + 1))
    speed = (
        " / ".join(f"{ratios[k] / ref_ratio:.2f}x" if k in ratios else "-" for k in range(1, n + 1))
        if ref_ratio is not None
        else "-"
    )
    planned = " / ".join(f"{x:.0f}" for x in load)
    tests = f"{len(times)}, {kept} kept" if kept else f"{len(times)}"
    rows.append(f"| {lane} | {tests} | {sum(times.values()):.0f} | {measured} | {speed} | {planned} |")

with open(os.environ["GITHUB_STEP_SUMMARY"], "a", newline="\n") as s:
    s.write(
        "## Test durations\n\n"
        "Test seconds summed per shard (smoothed with per-shard speed normalization and EMA; "
        "the runner runs tests in parallel longest-first, so a shard's wall time is shorter).\n\n"
    )
    s.write("\n".join(rows) + "\n")
print("\n".join(rows))
