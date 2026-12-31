#!/usr/bin/env python3
"""Dataset generator + Python orjson (SIMD) lane for bench/compare/json."""
import os
import sys
import time

try:
    import orjson
except ImportError:
    orjson = None

MASK64 = 0xFFFFFFFFFFFFFFFF


def generate_datasets(out_dir: str, n_metrics: int, n_nested: int, n_ndjson: int) -> None:
    parts = ["["]
    for i in range(n_metrics):
        if i:
            parts.append(",")
        ts = 1700000000 + i * 7
        host_id = i & 1023
        val = (i % 1000) * 0.25 + 1.5
        delta = ((i % 200) - 100) * 0.125
        ok = "true" if (i % 3) != 0 else "false"
        parts.append(
            f'{{"id":{i},"ts":{ts},"host_id":{host_id},"val":{val},"delta":{delta},"ok":{ok}}}'
        )
    parts.append("]")
    with open(os.path.join(out_dir, "metrics.json"), "w", encoding="utf-8") as f:
        f.write("".join(parts))

    regions = ("us-east", "eu-west", "ap-south", "us-west")
    tag_pool = ("alpha", "beta", "gamma", "delta")
    nparts = ["["]
    for i in range(n_nested):
        if i:
            nparts.append(",")
        ntags = (i % 4) + 1
        tags = ",".join(f'"{tag_pool[j]}"' for j in range(ntags))
        s0 = i % 100
        s1 = (i * 3) % 100
        s2 = (i * 7) % 100
        s3 = (i * 11) % 100
        tier = (i % 5) + 1
        reg = regions[i % 4]
        act = "true" if (i % 2) == 0 else "false"
        nparts.append(
            f'{{"id":{i},"name":"user-\\"{i}\\"\\n\\u00e9","tags":[{tags}],'
            f'"scores":[{s0},{s1},{s2},{s3}],"meta":{{"tier":{tier},"region":"{reg}","active":{act}}}}}'
        )
    nparts.append("]")
    with open(os.path.join(out_dir, "nested.json"), "w", encoding="utf-8") as f:
        f.write("".join(nparts))

    lparts = []
    for i in range(n_ndjson):
        ts = 1700000000 + i * 7
        host_id = i & 1023
        val = (i % 1000) * 0.25 + 1.5
        delta = ((i % 200) - 100) * 0.125
        ok = "true" if (i % 3) != 0 else "false"
        lparts.append(
            f'{{"id":{i},"ts":{ts},"host_id":{host_id},"val":{val},"delta":{delta},"ok":{ok}}}\n'
        )
    with open(os.path.join(out_dir, "ndjson.jsonl"), "w", encoding="utf-8") as f:
        f.write("".join(lparts))


def checksum_metrics(items) -> int:
    s = 0
    for m in items:
        v4 = int(m["val"] * 4.0) & MASK64
        d8 = int(m["delta"] * 8.0) & MASK64
        okb = 1 if m["ok"] else 0
        s = (s + (m["id"] ^ m["ts"] ^ m["host_id"] ^ v4 ^ d8 ^ okb)) & MASK64
    return s


def checksum_nested(items) -> int:
    s = 0
    for r in items:
        ssum = sum(r["scores"]) & MASK64
        meta = r["meta"]
        act = 1 if meta["active"] else 0
        h = (
            r["id"]
            ^ len(r["name"].encode("utf-8"))
            ^ len(r["tags"])
            ^ ssum
            ^ meta["tier"]
            ^ len(meta["region"].encode("utf-8"))
            ^ act
        )
        s = (s + h) & MASK64
    return s


def report(workload: str, lane: str, nbytes: int, times_ns: list, csum: int) -> None:
    times_ns.sort()
    med = times_ns[len(times_ns) // 2]
    mn = times_ns[0]
    print(
        f"{workload} {lane} {med/1e6:.4f} {mn/1e6:.4f} {nbytes/(med/1e3):.2f} {nbytes/(mn/1e3):.2f} {csum}"
    )


def run_mem_lane(spec: str, data_dir: str) -> None:
    if orjson is None:
        sys.exit(2)
    if spec == "metrics:orjson-dom":
        with open(os.path.join(data_dir, "metrics.json"), "rb") as f:
            raw = f.read()
        obj = orjson.loads(raw)
        _ = checksum_metrics(obj)
    elif spec == "nested:orjson-dom":
        with open(os.path.join(data_dir, "nested.json"), "rb") as f:
            raw = f.read()
        obj = orjson.loads(raw)
        _ = checksum_nested(obj)
    elif spec == "ndjson:orjson-ndjson":
        with open(os.path.join(data_dir, "ndjson.jsonl"), "rb") as f:
            raw = f.read()
        objs = [orjson.loads(line) for line in raw.splitlines() if line]
        _ = checksum_metrics(objs)
    elif spec == "serialize:orjson-serialize":
        with open(os.path.join(data_dir, "metrics.json"), "rb") as f:
            raw = f.read()
        obj = orjson.loads(raw)
        out = orjson.dumps(obj)
        _ = len(out)
    else:
        sys.exit(2)


def run_bench(data_dir: str, warmup: int, iters: int) -> None:
    if orjson is None:
        print("  [skip] orjson: not installed", file=sys.stderr)
        return
    with open(os.path.join(data_dir, "metrics.json"), "rb") as f:
        metrics_raw = f.read()
    with open(os.path.join(data_dir, "nested.json"), "rb") as f:
        nested_raw = f.read()
    with open(os.path.join(data_dir, "ndjson.jsonl"), "rb") as f:
        ndjson_raw = f.read()

    # orjson: metrics
    times = []
    csum = 0
    parsed = None
    for r in range(warmup + iters):
        t0 = time.perf_counter_ns()
        obj = orjson.loads(metrics_raw)
        csum = checksum_metrics(obj)
        dt = time.perf_counter_ns() - t0
        parsed = obj
        if r >= warmup:
            times.append(dt)
    report("metrics", "orjson-dom", len(metrics_raw), times, csum)

    # orjson: nested
    times = []
    for r in range(warmup + iters):
        t0 = time.perf_counter_ns()
        obj = orjson.loads(nested_raw)
        csum = checksum_nested(obj)
        dt = time.perf_counter_ns() - t0
        if r >= warmup:
            times.append(dt)
    report("nested", "orjson-dom", len(nested_raw), times, csum)

    # orjson: ndjson
    times = []
    for r in range(warmup + iters):
        t0 = time.perf_counter_ns()
        objs = [orjson.loads(line) for line in ndjson_raw.splitlines() if line]
        csum = checksum_metrics(objs)
        dt = time.perf_counter_ns() - t0
        if r >= warmup:
            times.append(dt)
    report("ndjson", "orjson-ndjson", len(ndjson_raw), times, csum)

    # orjson: serialize
    times = []
    last_out = b""
    for r in range(warmup + iters):
        t0 = time.perf_counter_ns()
        b = orjson.dumps(parsed)
        dt = time.perf_counter_ns() - t0
        last_out = b
        if r >= warmup:
            times.append(dt)
    report(
        "serialize",
        "orjson-serialize",
        len(last_out),
        times,
        checksum_metrics(orjson.loads(last_out)),
    )


if __name__ == "__main__":
    if len(sys.argv) >= 2 and sys.argv[1] == "--generate":
        generate_datasets(
            sys.argv[2],
            int(os.environ.get("N_METRICS", "40000")),
            int(os.environ.get("N_NESTED", "4000")),
            int(os.environ.get("N_NDJSON", "80000")),
        )
    elif os.environ.get("SC_MEM_LANE"):
        run_mem_lane(os.environ["SC_MEM_LANE"], os.environ.get("SC_JSON_DIR", "."))
    else:
        run_bench(
            os.environ.get("SC_JSON_DIR", "."),
            int(os.environ.get("WARMUP", "3")),
            int(os.environ.get("ITERS", "25")),
        )
