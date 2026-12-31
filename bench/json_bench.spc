// Throughput benchmarks for std::json and std::wire across all engine modes:
// - Stage 1 SIMD indexing (single-core vs speculative 2-state multi-core)
// - Flat 64-bit Tape DOM (reused TapeParser)
// - Zero-copy On-Demand streaming
// - Schema-specialized typed struct decoding (speculative expected-order & out-of-order)
// - Direct-to-SoA columnar decoding
// - Multi-core parallel NDJSON decoding
// - Dragonbox + 2-digit LUT + SIMD string serialization
// Reports ns/B (GB/s = 1.0 / (ns/B)) so every lane is directly comparable to simdjson.
import std::json as json;
import std::testing::bench as bench;
import std::wire as wire;
import std::wire as *;

@derive(Copy, Eq, Encode, Decode)
struct MetricPoint {
    pub ts: u64,
    pub host_id: u32,
    pub cpu: f64,
    pub mem_mb: f64,
    pub ok: bool,
}

fn build_json_array(count: usize, reversed_keys: bool) String {
    let mut s = String::with_capacity(count * 84 + 2);
    s.push_byte(b'[');
    for i in 0..count {
        if i > 0 {
            s.push_byte(b',');
        }
        let ts = 1_700_000_000u64 + i as u64;
        let host = (i & 1023) as u64;
        let cpu = (i % 1000) as f64 * 0.0997 + 0.125;
        let mem = 1024.5 + (i % 4096) as f64 * 0.75;
        if !reversed_keys {
            s.push_str("{\"ts\":");
            json::format_u64_into(ts, &mut s);
            s.push_str(",\"host_id\":");
            json::format_u64_into(host, &mut s);
            s.push_str(",\"cpu\":");
            json::format_f64_into(cpu, &mut s);
            s.push_str(",\"mem_mb\":");
            json::format_f64_into(mem, &mut s);
            s.push_str(",\"ok\":");
            if (i & 1) == 0 {
                s.push_str("true}");
            } else {
                s.push_str("false}");
            }
        } else {
            s.push_str("{\"ok\":");
            if (i & 1) == 0 {
                s.push_str("true");
            } else {
                s.push_str("false");
            }
            s.push_str(",\"mem_mb\":");
            json::format_f64_into(mem, &mut s);
            s.push_str(",\"cpu\":");
            json::format_f64_into(cpu, &mut s);
            s.push_str(",\"host_id\":");
            json::format_u64_into(host, &mut s);
            s.push_str(",\"ts\":");
            json::format_u64_into(ts, &mut s);
            s.push_byte(b'}');
        }
    }
    s.push_byte(b']');
    return s;
}

fn build_ndjson(count: usize) String {
    let mut s = String::with_capacity(count * 84);
    for i in 0..count {
        let ts = 1_700_000_000u64 + i as u64;
        let host = (i & 1023) as u64;
        let cpu = (i % 1000) as f64 * 0.0997 + 0.125;
        let mem = 1024.5 + (i % 4096) as f64 * 0.75;
        s.push_str("{\"ts\":");
        json::format_u64_into(ts, &mut s);
        s.push_str(",\"host_id\":");
        json::format_u64_into(host, &mut s);
        s.push_str(",\"cpu\":");
        json::format_f64_into(cpu, &mut s);
        s.push_str(",\"mem_mb\":");
        json::format_f64_into(mem, &mut s);
        s.push_str(",\"ok\":");
        if (i & 1) == 0 {
            s.push_str("true}\n");
        } else {
            s.push_str("false}\n");
        }
    }
    return s;
}

@bench
pub fn json_stage1_single_core(b: &mut bench::Bencher) {
    let raw = build_json_array(24000, false);
    let pb = json::PaddedBuf::from_str(&raw);
    let mut idx = json::Stage1Index::with_capacity(raw.len() / 2);
    b.each(raw.len() as i64);
    b.unit("B");
    while b.running() {
        let err = json::index_buf(&pb, true, &mut idx);
        bench::black_box(idx.len() as u64);
        b.tally(1, (err == json::Stage1Error::Ok) as i64);
    }
}

@bench
pub fn json_stage1_parallel(b: &mut bench::Bencher) {
    let raw = build_json_array(24000, false);
    let pb = json::PaddedBuf::from_str(&raw);
    let mut idx = json::Stage1Index::with_capacity(raw.len() / 2);
    b.each(raw.len() as i64);
    b.unit("B");
    while b.running() {
        let err = json::index_parallel(json::PaddedSlice::from_buf(&pb), true, &mut idx);
        bench::black_box(idx.len() as u64);
        b.tally(1, (err == json::Stage1Error::Ok) as i64);
    }
}

@bench
pub fn json_tape_parse_reused(b: &mut bench::Bencher) {
    let raw = build_json_array(4000, false);
    let pb = json::PaddedBuf::from_str(&raw);
    let mut tp = json::TapeParser::new();
    b.each(raw.len() as i64);
    b.unit("B");
    while b.running() {
        let doc = tp.parse_padded(json::PaddedSlice::from_buf(&pb), true);
        let ok = doc.is_ok();
        if let Ok(r) = doc {
            bench::black_box(r.as_array().unwrap().len() as u64);
        }
        b.tally(1, ok as i64);
    }
}

@bench
pub fn json_typed_struct_expected_order(b: &mut bench::Bencher) {
    let raw = build_json_array(4000, false);
    b.each(raw.len() as i64);
    b.unit("B");
    while b.running() {
        let v = wire::from_json::<Vector<MetricPoint>>(&raw).unwrap();
        bench::black_box(v.len() as u64);
        b.tally(1, (v.len() == 4000usize) as i64);
    }
}

@bench
pub fn json_typed_struct_out_of_order(b: &mut bench::Bencher) {
    let raw = build_json_array(4000, true);
    b.each(raw.len() as i64);
    b.unit("B");
    while b.running() {
        let v = wire::from_json::<Vector<MetricPoint>>(&raw).unwrap();
        bench::black_box(v.len() as u64);
        b.tally(1, (v.len() == 4000usize) as i64);
    }
}

@bench
pub fn json_direct_soa_decode(b: &mut bench::Bencher) {
    let raw = build_json_array(4000, false);
    b.each(raw.len() as i64);
    b.unit("B");
    while b.running() {
        let s = json::from_json_soa::<MetricPoint>(&raw).unwrap();
        bench::black_box(s.len() as u64);
        b.tally(1, (s.len() == 4000usize) as i64);
    }
}

@bench
pub fn json_ndjson_parallel(b: &mut bench::Bencher) {
    let raw = build_ndjson(24000);
    b.each(raw.len() as i64);
    b.unit("B");
    while b.running() {
        let v = json::parse_ndjson_parallel::<MetricPoint>(&raw).unwrap();
        bench::black_box(v.len() as u64);
        b.tally(1, (v.len() == 24000usize) as i64);
    }
}

@bench
pub fn json_serialize_dragonbox_simd(b: &mut bench::Bencher) {
    let raw = build_json_array(4000, false);
    let items = wire::from_json::<Vector<MetricPoint>>(&raw).unwrap();
    b.each(raw.len() as i64);
    b.unit("B");
    while b.running() {
        let out = wire::to_json(&items);
        bench::black_box(out.len() as u64);
        b.tally(1, (out.len() > 0) as i64);
    }
}
