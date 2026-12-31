use serde::{Deserialize, Serialize};
use sonic_rs::{JsonContainerTrait, JsonValueTrait};
use std::env;
use std::fs;
use std::hint::black_box;
use std::path::Path;
use std::thread;
use std::time::Instant;

#[derive(Clone, Copy, Deserialize, Serialize)]
struct MetricPoint {
    id: u64,
    ts: u64,
    host_id: u32,
    val: f64,
    delta: f64,
    ok: bool,
}

#[derive(Deserialize)]
struct NestedMeta {
    tier: u64,
    region: String,
    active: bool,
}

#[derive(Deserialize)]
struct NestedRecord {
    id: u64,
    name: String,
    tags: Vec<String>,
    scores: Vec<u64>,
    meta: NestedMeta,
}

#[inline(always)]
fn metric_hash(m: MetricPoint) -> u64 {
    let v4 = (m.val * 4.0) as i64 as u64;
    let d8 = (m.delta * 8.0) as i64 as u64;
    let okb = if m.ok { 1u64 } else { 0u64 };
    m.id ^ m.ts ^ (m.host_id as u64) ^ v4 ^ d8 ^ okb
}

fn checksum_metrics(items: &[MetricPoint]) -> u64 {
    let mut sum = 0u64;
    for &m in items {
        sum = sum.wrapping_add(metric_hash(m));
    }
    sum
}

fn checksum_nested(items: &[NestedRecord]) -> u64 {
    let mut sum = 0u64;
    for r in items {
        let mut ssum = 0u64;
        for &s in &r.scores {
            ssum = ssum.wrapping_add(s);
        }
        let act = if r.meta.active { 1u64 } else { 0u64 };
        let h = r.id
            ^ (r.name.len() as u64)
            ^ (r.tags.len() as u64)
            ^ ssum
            ^ r.meta.tier
            ^ (r.meta.region.len() as u64)
            ^ act;
        sum = sum.wrapping_add(h);
    }
    sum
}

fn checksum_ondemand_metrics(src: &str) -> u64 {
    let mut sum = 0u64;
    for elem in sonic_rs::to_array_iter(src) {
        let lv = elem.unwrap();
        let mut m = MetricPoint {
            id: 0,
            ts: 0,
            host_id: 0,
            val: 0.0,
            delta: 0.0,
            ok: false,
        };
        for kv in sonic_rs::to_object_iter(lv.as_raw_str()) {
            let (k, v) = kv.unwrap();
            match k.as_ref() {
                "id" => m.id = v.as_u64().unwrap(),
                "ts" => m.ts = v.as_u64().unwrap(),
                "host_id" => m.host_id = v.as_u64().unwrap() as u32,
                "val" => m.val = v.as_f64().unwrap(),
                "delta" => m.delta = v.as_f64().unwrap(),
                "ok" => m.ok = v.as_bool().unwrap(),
                _ => {}
            }
        }
        sum = sum.wrapping_add(metric_hash(m));
    }
    sum
}

fn checksum_dom(v: &sonic_rs::Value) -> u64 {
    let mut sum = 0u64;
    for elem in v.as_array().unwrap() {
        let m = MetricPoint {
            id: elem["id"].as_u64().unwrap(),
            ts: elem["ts"].as_u64().unwrap(),
            host_id: elem["host_id"].as_u64().unwrap() as u32,
            val: elem["val"].as_f64().unwrap(),
            delta: elem["delta"].as_f64().unwrap(),
            ok: elem["ok"].as_bool().unwrap(),
        };
        sum = sum.wrapping_add(metric_hash(m));
    }
    sum
}

fn run_ndjson_mt(src: &str) -> u64 {
    let hw = thread::available_parallelism().map(|n| n.get()).unwrap_or(4);
    let bytes = src.as_bytes();
    let n = bytes.len();
    let mut bounds = Vec::with_capacity(hw + 1);
    bounds.push(0usize);
    for t in 1..hw {
        let approx = (n * t) / hw;
        if let Some(rel) = bytes[approx..].iter().position(|&b| b == b'\n') {
            let pos = approx + rel + 1;
            if pos < n && pos > *bounds.last().unwrap() {
                bounds.push(pos);
            }
        }
    }
    bounds.push(n);
    let nchunks = bounds.len() - 1;
    let parts: Vec<Vec<MetricPoint>> = thread::scope(|s| {
        let mut handles = Vec::with_capacity(nchunks);
        for c in 0..nchunks {
            let chunk = &src[bounds[c]..bounds[c + 1]];
            handles.push(s.spawn(move || {
                let mut dst = Vec::with_capacity(chunk.len() / 64);
                for line in chunk.lines() {
                    if !line.is_empty() {
                        dst.push(sonic_rs::from_str::<MetricPoint>(line).unwrap());
                    }
                }
                dst
            }));
        }
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let total: usize = parts.iter().map(|p| p.len()).sum();
    let mut merged = Vec::with_capacity(total);
    for p in parts {
        merged.extend_from_slice(&p);
    }
    checksum_metrics(&merged)
}

fn env_usize(name: &str, fallback: usize) -> usize {
    env::var(name)
        .ok()
        .and_then(|s| s.parse::<usize>().ok())
        .filter(|&v| v > 0)
        .unwrap_or(fallback)
}

fn report(workload: &str, lane: &str, bytes: usize, times: &mut Vec<f64>, csum: u64) {
    times.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let med = times[times.len() / 2];
    let min = times[0];
    println!(
        "{} {} {:.4} {:.4} {:.2} {:.2} {}",
        workload,
        lane,
        med / 1e6,
        min / 1e6,
        (bytes as f64) / (med / 1e3),
        (bytes as f64) / (min / 1e3),
        csum
    );
}

fn run_mem_lane(spec: &str, dir: &str) {
    match spec {
        "metrics:sonic-rs-ondemand" => {
            let src = fs::read_to_string(Path::new(dir).join("metrics.json")).unwrap();
            black_box(checksum_ondemand_metrics(&src));
        }
        "metrics:sonic-rs-typed" => {
            let src = fs::read_to_string(Path::new(dir).join("metrics.json")).unwrap();
            let items: Vec<MetricPoint> = sonic_rs::from_str(&src).unwrap();
            black_box(checksum_metrics(&items));
        }
        "metrics:sonic-rs-dom" => {
            let src = fs::read_to_string(Path::new(dir).join("metrics.json")).unwrap();
            let v: sonic_rs::Value = sonic_rs::from_str(&src).unwrap();
            black_box(checksum_dom(&v));
        }
        "nested:sonic-rs-typed" => {
            let src = fs::read_to_string(Path::new(dir).join("nested.json")).unwrap();
            let recs: Vec<NestedRecord> = sonic_rs::from_str(&src).unwrap();
            black_box(checksum_nested(&recs));
        }
        "ndjson:sonic-rs-ndjson" => {
            let src = fs::read_to_string(Path::new(dir).join("ndjson.jsonl")).unwrap();
            let mut items = Vec::with_capacity(80000);
            for line in src.lines() {
                if !line.is_empty() {
                    items.push(sonic_rs::from_str::<MetricPoint>(line).unwrap());
                }
            }
            black_box(checksum_metrics(&items));
        }
        "ndjson:sonic-rs-ndjson-mt" => {
            let src = fs::read_to_string(Path::new(dir).join("ndjson.jsonl")).unwrap();
            black_box(run_ndjson_mt(&src));
        }
        "serialize:sonic-rs-serialize" => {
            let src = fs::read_to_string(Path::new(dir).join("metrics.json")).unwrap();
            let items: Vec<MetricPoint> = sonic_rs::from_str(&src).unwrap();
            let out = sonic_rs::to_string(&items).unwrap();
            black_box(out.len());
        }
        _ => std::process::exit(2),
    }
}

fn main() {
    let dir = env::var("SC_JSON_DIR").unwrap_or_else(|_| ".".to_string());
    if let Ok(spec) = env::var("SC_MEM_LANE") {
        if !spec.is_empty() {
            run_mem_lane(&spec, &dir);
            return;
        }
    }

    let warmup = env_usize("WARMUP", 3);
    let iters = env_usize("ITERS", 25);

    let metrics_src = fs::read_to_string(Path::new(&dir).join("metrics.json")).unwrap();
    let nested_src = fs::read_to_string(Path::new(&dir).join("nested.json")).unwrap();
    let ndjson_src = fs::read_to_string(Path::new(&dir).join("ndjson.jsonl")).unwrap();

    // metrics on-demand (lazy iterator)
    let mut times = Vec::with_capacity(iters);
    let mut csum = 0u64;
    for r in 0..(warmup + iters) {
        let t0 = Instant::now();
        let sum = checksum_ondemand_metrics(&metrics_src);
        let dt = t0.elapsed().as_nanos() as f64;
        csum = sum;
        if r >= warmup {
            times.push(dt);
        }
    }
    report("metrics", "sonic-rs-ondemand", metrics_src.len(), &mut times, csum);

    // metrics typed
    times.clear();
    let mut last_items = Vec::new();
    for r in 0..(warmup + iters) {
        let t0 = Instant::now();
        let items: Vec<MetricPoint> = sonic_rs::from_str(&metrics_src).unwrap();
        let sum = checksum_metrics(&items);
        let dt = t0.elapsed().as_nanos() as f64;
        csum = sum;
        last_items = items;
        if r >= warmup {
            times.push(dt);
        }
    }
    report("metrics", "sonic-rs-typed", metrics_src.len(), &mut times, csum);

    // metrics DOM (sonic_rs::Value)
    times.clear();
    for r in 0..(warmup + iters) {
        let t0 = Instant::now();
        let v: sonic_rs::Value = sonic_rs::from_str(&metrics_src).unwrap();
        let sum = checksum_dom(&v);
        let dt = t0.elapsed().as_nanos() as f64;
        csum = sum;
        if r >= warmup {
            times.push(dt);
        }
    }
    report("metrics", "sonic-rs-dom", metrics_src.len(), &mut times, csum);

    // nested typed
    times.clear();
    for r in 0..(warmup + iters) {
        let t0 = Instant::now();
        let recs: Vec<NestedRecord> = sonic_rs::from_str(&nested_src).unwrap();
        let sum = checksum_nested(&recs);
        let dt = t0.elapsed().as_nanos() as f64;
        csum = sum;
        if r >= warmup {
            times.push(dt);
        }
    }
    report("nested", "sonic-rs-typed", nested_src.len(), &mut times, csum);

    // ndjson 1T
    times.clear();
    for r in 0..(warmup + iters) {
        let t0 = Instant::now();
        let mut items = Vec::with_capacity(80000);
        for line in ndjson_src.lines() {
            if !line.is_empty() {
                let m: MetricPoint = sonic_rs::from_str(line).unwrap();
                items.push(m);
            }
        }
        let sum = checksum_metrics(&items);
        let dt = t0.elapsed().as_nanos() as f64;
        csum = sum;
        if r >= warmup {
            times.push(dt);
        }
    }
    report("ndjson", "sonic-rs-ndjson", ndjson_src.len(), &mut times, csum);

    // ndjson MT
    times.clear();
    for r in 0..(warmup + iters) {
        let t0 = Instant::now();
        let sum = run_ndjson_mt(&ndjson_src);
        let dt = t0.elapsed().as_nanos() as f64;
        csum = sum;
        if r >= warmup {
            times.push(dt);
        }
    }
    report("ndjson", "sonic-rs-ndjson-mt", ndjson_src.len(), &mut times, csum);

    // serialize
    times.clear();
    let mut last_out = String::new();
    for r in 0..(warmup + iters) {
        let t0 = Instant::now();
        let s = sonic_rs::to_string(&last_items).unwrap();
        let dt = t0.elapsed().as_nanos() as f64;
        last_out = s;
        if r >= warmup {
            times.push(dt);
        }
    }
    let check: Vec<MetricPoint> = sonic_rs::from_str(&last_out).unwrap();
    report("serialize", "sonic-rs-serialize", last_out.len(), &mut times, checksum_metrics(&check));
}
