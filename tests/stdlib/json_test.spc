// Comprehensive tests for std::json:
// - Dragonbox shortest round-trip f64/f32 & Eisel-Lemire/SWAR number engine
// - Keiser-Lemire 64B SIMD UTF-8 validator & branchless Stage 1 structural indexer
// - AArch64 PMULL intrinsic verification
// - RFC 8259 / JSONTestSuite-style conformance suite
// - Flat 64-bit Tape DOM, zero-copy On-Demand cursor, and SmallMap-backed Value DOM (inline & spilled)
// - Direct-to-SoA decoding & encoding
// - Multi-core parallel NDJSON & speculative 2-state parallel Stage 1 (bit-exact vs single-core)
import std::collections::small_map as smap;
import std::cpu::topology as topo;
import std::json as json;
import std::parallel::data as pdata;
import std::parallel::runtime as rt;
import std::wire as wire;
import std::wire as *;

@arch(aarch64)
import std::cpu;

@arch(aarch64)
import std::cpu::detect;

@arch(aarch64)
import std::simd::aarch64 as a64;

@derive(Copy, Eq, Encode, Decode)
struct Particle {
    pub id: u32,
    pub x: f64,
    pub y: f64,
    pub active: bool,
}

@derive(Eq, Encode, Decode)
struct LogRecord {
    pub seq: u64,
    pub level: String,
    pub latency_ms: f64,
    pub ok: bool,
}

@test
fn json_num_dragonbox_and_eisel_lemire() {
    let mut s = String::new();
    let f64_cases: [f64; 14] = [
        0.0,
        1.0,
        -1.0,
        0.1,
        0.2,
        0.3,
        3.141592653589793,
        1e23,
        1e-23,
        5e-324,
        2.225073858507201e-308,
        2.2250738585072014e-308,
        1.7976931348623157e308,
        120109484999292.12,
    ];
    for i in 0usize..14usize {
        let v = f64_cases[i];
        s.clear();
        json::format_f64_into(v, &mut s);
        let parsed = json::parse_json_f64(&s).unwrap();
        assert_eq(parsed.to_bits(), v.to_bits());
    }

    // Shortest representation checks
    s.clear();
    json::format_f64_into(0.1, &mut s);
    assert_eq(s.as_str(), "0.1");
    s.clear();
    json::format_f64_into(3.141592653589793, &mut s);
    assert_eq(s.as_str(), "3.141592653589793");

    // f32 exact shortest round-trip
    let f32_cases: [f32; 8] = [0.0f32, 0.1f32, 0.3f32, 1.5f32, -42.25f32, 1.4e-45f32, 1.1754944e-38f32, 3.4028235e38f32];
    for i in 0usize..8usize {
        let v = f32_cases[i];
        s.clear();
        json::format_f32_into(v, &mut s);
        let parsed = json::parse_json_f32(&s).unwrap();
        assert_eq(parsed.to_bits(), v.to_bits());
    }
    s.clear();
    json::format_f32_into(0.1f32, &mut s);
    assert_eq(s.as_str(), "0.1");

    // SWAR integer parsing and 2-digit LUT formatting
    assert_eq(json::parse_json_u64("0").unwrap(), 0u64);
    assert_eq(json::parse_json_u64("12345678").unwrap(), 12345678u64);
    assert_eq(json::parse_json_u64("1234567890123456").unwrap(), 1234567890123456u64);
    assert_eq(json::parse_json_u64("18446744073709551615").unwrap(), u64::MAX);
    assert(json::parse_json_u64("01").is_none());
    assert(json::parse_json_u64("18446744073709551616").is_none());
    assert_eq(json::parse_json_i64("-9223372036854775808").unwrap(), i64::MIN);
    assert_eq(json::parse_json_i64("9223372036854775807").unwrap(), i64::MAX);
    assert(json::parse_json_i64("-9223372036854775809").is_none());
    assert(json::parse_json_i64("-01").is_none());

    s.clear();
    json::format_i64_into(i64::MIN, &mut s);
    assert_eq(s.as_str(), "-9223372036854775808");
    s.clear();
    json::format_u64_into(u64::MAX, &mut s);
    assert_eq(s.as_str(), "18446744073709551615");
}

@arch(aarch64)
@target_feature([cpu::Feature::Pmull])
fn pmull_prefix_xor(mask: u64) u64 {
    return a64::pmull(mask, 0xFFFF_FFFF_FFFF_FFFFu64) as u64;
}

@arch(aarch64)
@test
fn json_aarch64_pmull_prefix_xor() {
    if !detect::has(cpu::Feature::Pmull) {
        return;
    }
    // Prefix-XOR of bit 0 and bit 4 with all-ones should set bits 0..3 (0x0F).
    let mask: u64 = 1u64 << 0u64 | 1u64 << 4u64;
    let prod = unsafe pmull_prefix_xor(mask);
    assert_eq(prod, 0x0Fu64);
    let mask2: u64 = 1u64 << 63u64 | 1u64 << 0u64;
    let prod2 = unsafe pmull_prefix_xor(mask2);
    assert_eq(prod2, 0x7FFF_FFFF_FFFF_FFFFu64);
}

@test
fn json_simd_utf8_and_stage1() {
    let valid_s = "hello world héllo 😀 日本語 𐍈 1234567890123456789012345678901234567890";
    assert(json::validate_utf8(unsafe Slice::<u8> { ptr: valid_s.ptr(), len: valid_s.len() }));

    // Invalid UTF-8 edge cases (overlong, UTF-16 surrogate, > U+10FFFF, truncated, stray cont)
    let bad1: [u8; 2] = [0xC0u8, 0xAFu8];
    assert(!json::validate_utf8(bad1));
    let bad2: [u8; 3] = [0xEDu8, 0xA0u8, 0x80u8];
    assert(!json::validate_utf8(bad2));
    let bad3: [u8; 4] = [0xF4u8, 0x90u8, 0x80u8, 0x80u8];
    assert(!json::validate_utf8(bad3));
    let bad4: [u8; 2] = [0xE2u8, 0x82u8];
    assert(!json::validate_utf8(bad4));
    let bad5: [u8; 1] = [0x80u8];
    assert(!json::validate_utf8(bad5));

    // Stage 1 token offsets
    let raw = "{\"a\": [1, true, \"hi\\\"there\\\\\", {\"b\": null}]}";
    let pb = json::PaddedBuf::from_str(raw);
    let mut idx = json::Stage1Index::new();
    let err = json::index_buf(&pb, true, &mut idx);
    assert_eq(err, json::Stage1Error::Ok);
    assert(idx.has_escapes);
    assert_eq(idx.len(), 17usize);
    assert_eq(idx.offsets[0], 0u32);
    assert_eq(idx.offsets[1], 1u32);

    // Backslash run crossing 64-byte block boundary (62 'a' + 3 backslashes + '"' + close)
    let mut bs_doc = String::from_str("[\"");
    for _ in 0..60 {
        bs_doc.push_byte(b'a');
    }
    // Now at byte 62: push 3 backslashes (62, 63, 64) so byte 65 is escaped quote!
    bs_doc.push_str("\\\\\\\"ok\"]");
    let pb2 = json::PaddedBuf::from_str(&bs_doc);
    let err2 = json::index_buf(&pb2, true, &mut idx);
    assert_eq(err2, json::Stage1Error::Ok);
    // Tokens: [, "...ok", ] -> 3 tokens
    assert_eq(idx.len(), 3usize);

    // Unclosed string and unescaped control character errors
    let pb_unclosed = json::PaddedBuf::from_str("{\"a\":\"unclosed");
    assert_eq(json::index_buf(&pb_unclosed, true, &mut idx), json::Stage1Error::UnclosedString);
    let pb_ctrl = json::PaddedBuf::from_str("{\"a\":\"bad\x01ctrl\"}");
    assert_eq(json::index_buf(&pb_ctrl, true, &mut idx), json::Stage1Error::UnescapedControlChar);
}

@test
fn json_rfc8259_conformance() {
    let mut tp = json::TapeParser::new();

    // Valid edge cases
    let ok_cases: [str; 12] = [
        "null",
        "true",
        "false",
        "0",
        "-0",
        "-0.0",
        "0e0",
        "1e+0",
        "1E-0",
        "[]",
        "{}",
        "\"\\uD83D\\uDE80\\b\\f\\n\\r\\t\\/\\\\\\\"\"",
    ];
    for i in 0usize..12usize {
        assert(tp.parse(ok_cases[i]).is_ok(), "tape accepts valid RFC 8259 case");
        assert(wire::from_json::<json::Value>(ok_cases[i]).is_ok(), "wire Value accepts valid RFC 8259 case");
    }

    // Invalid RFC 8259 cases (JSONTestSuite n_* failures)
    let bad_cases: [str; 18] = [
        "",
        "   ",
        "01",
        "-01",
        "00",
        "1.",
        ".5",
        "+1",
        "-",
        "1e",
        "1e+",
        "[1,]",
        "{\"a\":1,}",
        "1 2",
        "{}{}",
        "\"\\x41\"",
        "\"\\uD800\"",
        "\"\\uDC00\"",
    ];
    for i in 0usize..18usize {
        assert(tp.parse(bad_cases[i]).is_err(), "tape rejects invalid RFC 8259 case");
        assert(wire::from_json::<json::Value>(bad_cases[i]).is_err(), "wire Value rejects invalid RFC 8259 case");
    }

    // Deep nesting past TAPE_MAX_DEPTH (1024) must fail cleanly without stack overflow
    let mut deep = String::new();
    for _ in 0..1030 {
        deep.push_byte(b'[');
    }
    for _ in 0..1030 {
        deep.push_byte(b']');
    }
    let deep_res = tp.parse(&deep);
    assert(deep_res.is_err());
    assert_eq(deep_res.unwrap_err().kind, json::JsonErrorKind::DepthLimit);
}

@test
fn json_tape_ondemand_and_smallmap_value() {
    let raw = "{\"id\":42,\"pi\":3.141592653589793,\"ok\":true,\"tags\":[\"fast\",\"simd\"],\"meta\":{\"k\":\"v\\n1\"}}";

    // Tape DOM reuse across multiple parses (scoped borrow guarantees memory safety)
    let mut tp = json::TapeParser::new();
    {
        let root = tp.parse(raw).unwrap();
        assert_eq(root.get("id").unwrap().as_i64().unwrap(), 42);
        assert_eq(root.get("pi").unwrap().as_f64().unwrap(), 3.141592653589793);
        assert_eq(root.get("ok").unwrap().as_bool().unwrap(), true);
        assert_eq(root.get("tags").unwrap().at(1).unwrap().as_str().unwrap(), "simd");
        assert_eq(root.get("meta").unwrap().get("k").unwrap().as_str().unwrap(), "v\n1");

        // Inline SmallMap (<= 8 keys) on TapeObject
        let sm_small = root.as_object().unwrap().to_small_map();
        assert(sm_small.is_inline());
        assert_eq(sm_small.get(&"id").unwrap().as_i64().unwrap(), 42);
    }

    // Spilled SmallMap (> 8 keys, e.g. 20 keys) on both TapeObject and Value
    let mut big_obj = String::from_str("{");
    for i in 0..20 {
        if i > 0 {
            big_obj.push_byte(b',');
        }
        big_obj.push_str("\"k");
        json::format_i64_into(i, &mut big_obj);
        big_obj.push_str("\":");
        json::format_i64_into(i * 10, &mut big_obj);
    }
    big_obj.push_byte(b'}');

    let root_big = tp.parse(&big_obj).unwrap();
    let sm_big = root_big.as_object().unwrap().to_small_map();
    assert(!sm_big.is_inline());
    assert_eq(sm_big.len(), 20usize);
    assert_eq(sm_big.get(&"k0").unwrap().as_i64().unwrap(), 0);
    assert_eq(sm_big.get(&"k19").unwrap().as_i64().unwrap(), 190);

    // Compact Value DOM size invariants (16-byte Value, 8-byte CompactStr)
    assert_eq(sizeof(json::CompactStr), 8usize);
    assert_eq(sizeof(json::Value), 16usize);
    let empty_cs = json::CompactStr::new();
    assert_eq(empty_cs.len(), 0usize);
    assert_eq(empty_cs.as_str(), "");

    // Value DOM: inline & spilled + heterogeneous get(str) + pretty round-trip
    let v_small = json::parse_value(raw).unwrap();
    assert(v_small.as_object().unwrap().is_inline());
    assert_eq(v_small.get("id").unwrap().as_i64().unwrap(), 42);
    let pretty = v_small.to_string_pretty(2);
    let reparsed = json::parse_value(&pretty).unwrap();
    assert_eq(reparsed.get("pi").unwrap().as_f64().unwrap(), 3.141592653589793);

    let mut v_big = json::parse_value(&big_obj).unwrap();
    assert(!v_big.as_object().unwrap().is_inline());
    assert(v_big.contains_key("k15"));
    assert_eq(v_big.get("k15").unwrap().as_i64().unwrap(), 150);
    *v_big.get_mut("k15").unwrap() = json::Value::Int(999);
    assert_eq(v_big.get("k15").unwrap().as_i64().unwrap(), 999);

    // On-Demand zero-copy cursor (borrowed vs escaped owned + skip_value)
    let mut odp = json::OnDemandParser::new();
    let mut cur = odp.iterate(raw).unwrap();
    assert(cur.find_field("tags").unwrap());
    cur.expect_structural(b'[').unwrap();
    let s0 = cur.read_str().unwrap();
    assert(s0.is_borrowed());
    assert_eq(s0.as_str(), "fast");
    let mut cur2 = odp.iterate(raw).unwrap();
    assert(cur2.find_field("meta").unwrap());
    assert(cur2.find_field("k").unwrap());
    let s_esc = cur2.read_str().unwrap();
    assert(!s_esc.is_borrowed());
    assert_eq(s_esc.as_str(), "v\n1");
}

@test
fn json_direct_soa_roundtrip() {
    let raw = "[{\"id\":1,\"x\":1.5,\"y\":-2.25,\"active\":true},{\"id\":2,\"x\":0.1,\"y\":3.141592653589793,\"active\":false},{\"id\":3,\"x\":100.0,\"y\":0.0,\"active\":true}]";
    let particles = json::from_json_soa::<Particle>(raw).unwrap();
    assert_eq(particles.len(), 3usize);
    assert_eq(particles.get(0).id, 1u32);
    assert_eq(particles.get(1).x, 0.1);
    assert_eq(particles.get(1).y, 3.141592653589793);
    assert_eq(particles.get(2).active, true);

    let encoded = json::to_json_soa(&particles);
    let back = json::from_json_soa::<Particle>(&encoded).unwrap();
    assert_eq(back.len(), 3usize);
    for i in 0usize..3usize {
        assert_eq(back.get(i), particles.get(i));
    }

    // NDJSON direct-to-SoA
    let nd = "{\"id\":10,\"x\":1.0,\"y\":2.0,\"active\":true}\n\n{\"id\":20,\"x\":3.0,\"y\":4.0,\"active\":false}\r\n";
    let nd_soa = json::from_ndjson_soa::<Particle>(nd).unwrap();
    assert_eq(nd_soa.len(), 2usize);
    assert_eq(nd_soa.get(0).id, 10u32);
    assert_eq(nd_soa.get(1).id, 20u32);
}

@test
fn json_parallel_ndjson_and_speculative_stage1() {
    // 1. Tricky multi-chunk JSON document for bit-exact speculative parallel Stage 1 verification:
    //    Includes escaped quotes, odd/even backslash runs, multi-byte UTF-8 emojis, and long strings
    //    crossing 64-byte chunk boundaries.
    let mut doc = String::from_str("[");
    for i in 0..250 {
        if i > 0 {
            doc.push_byte(b',');
        }
        doc.push_str("{\"id\":");
        json::format_i64_into(i, &mut doc);
        doc.push_str(",\"msg\":\"hello \\\"world\\\" \\\\\\\\ 😀 日本語 padding_to_cross_64b_boundary_");
        json::format_i64_into(i * 131, &mut doc);
        doc.push_str("\",\"vals\":[1,2.5,-3,true,false,null]}");
    }
    doc.push_byte(b']');

    let pb = json::PaddedBuf::from_str(&doc);
    let mut idx_seq = json::Stage1Index::new();
    let mut idx_par = json::Stage1Index::new();
    let e_seq = json::index_buf(&pb, true, &mut idx_seq);
    let e_par = json::index_parallel_with(
        json::PaddedSlice::from_buf(&pb),
        true,
        &mut idx_par,
        pdata::Options::physical_cores(),
        256,
    );
    assert_eq(e_seq, json::Stage1Error::Ok);
    assert_eq(e_par, json::Stage1Error::Ok);
    assert_eq(idx_par.len(), idx_seq.len());
    assert_eq(idx_par.has_escapes, idx_seq.has_escapes);
    for i in 0..idx_seq.len() {
        assert_eq(idx_par.offsets[i], idx_seq.offsets[i]);
    }

    // Error propagation in parallel Stage 1 (unclosed string + control char in later chunk)
    let mut bad_unclosed = String::from_str(&doc);
    bad_unclosed.push_str(" \"unclosed");
    let pb_bad1 = json::PaddedBuf::from_str(&bad_unclosed);
    assert_eq(
        json::index_parallel_with(
            json::PaddedSlice::from_buf(&pb_bad1),
            true,
            &mut idx_par,
            pdata::Options::physical_cores(),
            256,
        ),
        json::Stage1Error::UnclosedString,
    );

    let mut bad_ctrl = String::from_str("[\"");
    for _ in 0..400 {
        bad_ctrl.push_byte(b'x');
    }
    bad_ctrl.push_byte(0x07u8);
    bad_ctrl.push_str("\"]");
    let pb_bad2 = json::PaddedBuf::from_str(&bad_ctrl);
    assert_eq(
        json::index_parallel_with(
            json::PaddedSlice::from_buf(&pb_bad2),
            true,
            &mut idx_par,
            pdata::Options::physical_cores(),
            256,
        ),
        json::Stage1Error::UnescapedControlChar,
    );

    // 2. Multi-core parallel NDJSON (> 64 KB so parallel path actually fires across workers)
    let mut ndjson = String::with_capacity(120 * 1024);
    let n_records: usize = 1600;
    for i in 0..n_records {
        ndjson.push_str("{\"seq\":");
        json::format_u64_into(i as u64, &mut ndjson);
        ndjson.push_str(",\"level\":\"INFO\",\"latency_ms\":");
        json::format_f64_into(i as f64 * 0.125, &mut ndjson);
        ndjson.push_str(",\"ok\":");
        if (i & 1) == 0 {
            ndjson.push_str("true}\n");
        } else {
            ndjson.push_str("false}\n");
        }
    }
    assert(ndjson.len() > 64 * 1024, "ndjson exceeds parallel threshold");

    let recs = json::parse_ndjson_parallel::<LogRecord>(&ndjson).unwrap();
    assert_eq(recs.len(), n_records);
    for i in 0..n_records {
        assert_eq(recs[i].seq, i as u64);
        assert_eq(recs[i].level.as_str(), "INFO");
        assert_eq(recs[i].latency_ms, i as f64 * 0.125);
        assert_eq(recs[i].ok, (i & 1) == 0);
    }

    // Parallel NDJSON directly into SoA<Particle>
    let mut p_nd = String::with_capacity(100 * 1024);
    for i in 0..1600 {
        p_nd.push_str("{\"id\":");
        json::format_u64_into(i as u64, &mut p_nd);
        p_nd.push_str(",\"x\":1.25,\"y\":-0.5,\"active\":true}\n");
    }
    let p_soa = json::parse_ndjson_soa_parallel::<Particle>(&p_nd).unwrap();
    assert_eq(p_soa.len(), 1600usize);
    assert_eq(p_soa.get(1599).id, 1599u32);
    assert_eq(p_soa.get(1599).x, 1.25);

    // Verify SmallMap re-export compatibility
    let mut sm = smap::SmallMap::<String, i32, 8>::new();
    sm.insert(String::from_str("one"), 1);
    let sm_js = json::to_json(&sm);
    assert_eq(sm_js.as_str(), "{\"one\":1}");
    rt::shutdown();
}

@test
fn json_value_arena_roundtrip_and_edge_cases() {
    assert_eq(sizeof(json::ArenaStr<'static>), 8usize);
    assert_eq(sizeof(json::ArenaValue<'static>), 16usize);

    // Complex nested document covering all JSON types, empty containers, empty strings/keys,
    // escaped strings, i64::MIN, >i64::MAX u64, and floats.
    let raw = "{\"\":42,\"empty_s\":\"\",\"empty_a\":[],\"empty_o\":{},\"neg\":-9223372036854775808,\"big\":9223372036854775808,\"pi\":3.141592653589793,\"ok\":true,\"no\":false,\"nil\":null,\"esc\":\"hi\\n\\t\\\"\\\\🚀\",\"arr\":[1,\"two\",{\"inner\":\"v\"}]}";
    let owned = json::parse_value(raw).unwrap();
    let doc = json::parse_value_arena(raw).unwrap();

    assert(doc.root().equals_value(&owned));
    assert_eq(doc.interned_key_count(), 13usize);
    assert_eq(doc.get("").unwrap().as_i64().unwrap(), 42);
    assert_eq(doc.get("empty_s").unwrap().as_str().unwrap(), "");
    assert(doc.get("empty_s").unwrap().as_arena_str().unwrap().raw_ptr() == null);
    assert_eq(doc.get("empty_a").unwrap().len(), 0usize);
    assert_eq(doc.get("empty_o").unwrap().len(), 0usize);
    assert_eq(doc.get("neg").unwrap().as_i64().unwrap(), i64::MIN);
    assert_eq(doc.get("big").unwrap().as_u64().unwrap(), 9223372036854775808u64);
    assert_eq(doc.get("pi").unwrap().as_f64().unwrap(), 3.141592653589793);
    assert_eq(doc.get("ok").unwrap().as_bool().unwrap(), true);
    assert_eq(doc.get("no").unwrap().as_bool().unwrap(), false);
    assert(doc.get("nil").unwrap().is_null());
    assert_eq(doc.get("esc").unwrap().as_str().unwrap(), "hi\n\t\"\\🚀");
    assert_eq(doc.get("arr").unwrap().at(2).unwrap().get("inner").unwrap().as_str().unwrap(), "v");
    assert(!doc.contains_key("missing"));

    // Compact & pretty serialization + to_value() round-trips identically to parse_value
    let compact = doc.to_string();
    let reparsed_val = json::parse_value(&compact).unwrap();
    assert(doc.root().equals_value(&reparsed_val));

    let pretty = doc.to_string_pretty(2);
    let reparsed_arena = json::parse_value_arena(&pretty).unwrap();
    assert(doc.root().equals(reparsed_arena.root()));

    let cloned_owned = doc.to_value();
    assert(doc.root().equals_value(&cloned_owned));

    // Spilled object (> 16 keys -> in-arena open-addressed hash table) + duplicate key overwrite
    let mut big_obj = String::from_str("{");
    for i in 0..25 {
        if i > 0 {
            big_obj.push_byte(b',');
        }
        big_obj.push_str("\"k");
        json::format_i64_into(i, &mut big_obj);
        big_obj.push_str("\":");
        json::format_i64_into(i * 10, &mut big_obj);
    }
    big_obj.push_str(",\"k12\":9999}");

    let big_doc = json::parse_value_arena(&big_obj).unwrap();
    assert_eq(big_doc.len(), 25usize);
    assert_eq(big_doc.interned_key_count(), 25usize);
    assert_eq(big_doc.get("k0").unwrap().as_i64().unwrap(), 0);
    assert_eq(big_doc.get("k12").unwrap().as_i64().unwrap(), 9999);
    assert_eq(big_doc.get("k24").unwrap().as_i64().unwrap(), 240);
    assert(big_doc.get("absent").is_none());

    // Small object duplicate key overwrite (<= 16 keys)
    let dup_small = json::parse_value_arena("{\"a\":1,\"b\":2,\"a\":3}").unwrap();
    assert_eq(dup_small.len(), 2usize);
    assert_eq(dup_small.interned_key_count(), 2usize);
    assert_eq(dup_small.get("a").unwrap().as_i64().unwrap(), 3);
    assert_eq(dup_small.get("b").unwrap().as_i64().unwrap(), 2);
}

@test
fn json_value_arena_key_deduplication_40k_and_reuse() {
    // 40,000 objects x 6 repeated keys = 240,000 object entries, deduplicated to 6 key copies.
    let n_objs: usize = 40000;
    let mut big = String::with_capacity(n_objs * 80);
    big.push_byte(b'[');
    for i in 0..n_objs {
        if i > 0 {
            big.push_byte(b',');
        }
        big.push_str("{\"id\":");
        json::format_u64_into(i as u64, &mut big);
        big.push_str(",\"name\":\"item\",\"score\":1.5,\"active\":true,\"tag\":\"ok\",\"count\":");
        json::format_u64_into((i % 7) as u64, &mut big);
        big.push_byte(b'}');
    }
    big.push_byte(b']');

    let doc = json::parse_value_arena(&big).unwrap();
    assert_eq(doc.len(), n_objs);
    assert_eq(doc.interned_key_count(), 6usize);

    let o0 = doc.at(0).unwrap().as_object().unwrap();
    let o1 = doc.at(1).unwrap().as_object().unwrap();
    let o_last = doc.at(n_objs - 1).unwrap().as_object().unwrap();
    assert_eq(o0.len(), 6usize);
    assert_eq(o_last.get("id").unwrap().as_i64().unwrap(), (n_objs - 1) as i64);
    assert_eq(o_last.get("name").unwrap().as_str().unwrap(), "item");
    assert_eq(o_last.get("score").unwrap().as_f64().unwrap(), 1.5);
    assert_eq(o_last.get("active").unwrap().as_bool().unwrap(), true);
    assert_eq(o_last.get("tag").unwrap().as_str().unwrap(), "ok");
    assert_eq(o_last.get("count").unwrap().as_i64().unwrap(), ((n_objs - 1) % 7) as i64);

    // Every object shares the exact same 6 canonical interned key pointers in the arena.
    for k_idx in 0usize..6usize {
        let (k0, _) = o0.entry_at(k_idx).unwrap();
        let (k1, _) = o1.entry_at(k_idx).unwrap();
        let (kl, _) = o_last.entry_at(k_idx).unwrap();
        assert_eq(k0.raw_ptr(), k1.raw_ptr());
        assert_eq(k0.raw_ptr(), kl.raw_ptr());
    }

    // Reusable ValueArena across multiple documents + reset() + parse_bytes + error paths (0 leaks)
    let mut arena = json::ValueArena::new();
    let mut tp = json::TapeParser::new();
    {
        let d1 = arena.parse_with(&mut tp, "{\"alpha\":1,\"beta\":\"x\"}").unwrap();
        let d2 = arena.parse_with(&mut tp, "{\"alpha\":2,\"gamma\":true}").unwrap();
        assert_eq(arena.interned_key_count(), 3usize);
        let p1 = d1.as_object().unwrap().entry_at(0).unwrap().0.raw_ptr();
        let p2 = d2.as_object().unwrap().entry_at(0).unwrap().0.raw_ptr();
        assert_eq(p1, p2);
        assert_eq(d1.get("beta").unwrap().as_str().unwrap(), "x");
        assert_eq(d2.get("gamma").unwrap().as_bool().unwrap(), true);
    }
    let reserved_before = arena.bytes_reserved();
    assert(reserved_before > 0usize);
    arena.reset();
    assert_eq(arena.bytes_used(), 0usize);
    assert_eq(arena.interned_key_count(), 0usize);
    assert(arena.bytes_reserved() > 0usize);

    let raw_bytes: [u8; 15] = [b'{', b'"', b'k', b'"', b':', b'[', b'1', b',', b'2', b',', b'3', b']', b'}', b' ', b' '];
    let doc_bytes = json::parse_value_arena_bytes(raw_bytes).unwrap();
    assert_eq(doc_bytes.get("k").unwrap().at(2).unwrap().as_i64().unwrap(), 3);

    // Invalid JSON and invalid UTF-8 error paths must remain leak-free
    assert(json::parse_value_arena("[1,").is_err());
    assert(json::parse_value_arena("{\"a\":").is_err());
    let bad_utf8: [u8; 4] = [b'"', 0xFFu8, b'"', b' '];
    assert(json::parse_value_arena_bytes(bad_utf8).is_err());
}

@test
fn json_tape_cursor_shrn_strings_and_wire_fast_prim() {
    let mut tp = json::TapeParser::new();
    // Duplicate keys (`get` last-wins vs `get_fast` first-match), `-0.0` sign bit, `u64::MAX`,
    // and >64B raw + escaped strings exercising NEON `shrn` long-string scan.
    let long_raw = "abcdefghijklmnopqrstuvwxyz0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ_0123456789";
    let mut doc_s = String::from_str("{\"a\":1,\"negz\":-0.0,\"u64max\":18446744073709551615,\"long\":\"");
    doc_s.push_str(long_raw);
    doc_s.push_str("\",\"esc\":\"prefix_0123456789_0123456789_\\n_tail\",\"a\":9}");
    let root = tp.parse(&doc_s).unwrap();
    let obj = root.as_object().unwrap();
    assert_eq(obj.get("a").unwrap().as_i64().unwrap(), 9);
    assert_eq(obj.get_fast("a").unwrap().as_i64().unwrap(), 1);
    assert_eq(obj.get("negz").unwrap().as_f64().unwrap().to_bits(), 0x8000_0000_0000_0000u64);
    assert_eq(obj.get("u64max").unwrap().as_u64().unwrap(), 18446744073709551615u64);
    assert_eq(obj.get("long").unwrap().as_str().unwrap(), long_raw);
    assert_eq(obj.get("esc").unwrap().as_str().unwrap(), "prefix_0123456789_0123456789_\n_tail");

    // TapeObjectCursor ordered match + miss + fallback iteration + reset
    let mut cur = obj.cursor();
    assert_eq(cur.peek_key().unwrap(), "a");
    assert_eq(cur.try_match_key("a").unwrap().as_i64().unwrap(), 1);
    assert(cur.try_match_key("wrong").is_none());
    assert_eq(cur.try_match_key("negz").unwrap().as_f64().unwrap().to_bits(), 0x8000_0000_0000_0000u64);
    let mut rem_count: usize = 0;
    while let Some(_) = cur.next() {
        rem_count += 1;
    }
    assert_eq(rem_count, 4usize);
    assert(cur.is_done());
    cur.reset();
    assert(!cur.is_done());
    assert_eq(cur.try_match_key("a").unwrap().as_i64().unwrap(), 1);

    // Primitive-struct fast path + whitespace/out-of-order/long-decimal fallback
    let p_fast = json::from_json::<Particle>("{\"id\":7,\"x\":1.25,\"y\":-3.5,\"active\":true}").unwrap();
    assert_eq(p_fast.id, 7u32);
    assert_eq(p_fast.x, 1.25);
    assert_eq(p_fast.y, -3.5);
    assert_eq(p_fast.active, true);
    let p_slow = json::from_json::<Particle>(
        "{ \"active\": false, \"y\": 1.000000000000000000001e2, \"x\": -0.0, \"id\": 42 }",
    ).unwrap();
    assert_eq(p_slow.id, 42u32);
    assert_eq(p_slow.active, false);
    assert_eq(p_slow.x.to_bits(), 0x8000_0000_0000_0000u64);
    // Reject float in integer field cleanly (fallback must reject)
    assert(json::from_json::<Particle>("{\"id\":7.5,\"x\":1.0,\"y\":2.0,\"active\":true}").is_err());
}

@test
fn json_parallel_array_soa_and_pcore_topology() {
    let pc = topo::performance_cores();
    assert(pc >= 1usize);
    assert(pc <= topo::physical_cores());

    // Build > 64 KiB JSON array and NDJSON to exercise multi-core parallel split paths
    let n_rows: usize = 2500;
    let mut arr_s = String::with_capacity(n_rows * 56);
    let mut nd_s = String::with_capacity(n_rows * 56);
    arr_s.push_byte(b'[');
    for i in 0..n_rows {
        if i > 0 {
            arr_s.push_byte(b',');
        }
        let mut row = String::with_capacity(56);
        row.push_str("{\"id\":");
        json::format_u64_into(i as u64, &mut row);
        row.push_str(",\"x\":");
        json::format_f64_into(i as f64 * 0.25, &mut row);
        row.push_str(",\"y\":");
        json::format_f64_into(-(i as f64) * 0.5, &mut row);
        row.push_str(
            if (i & 1) == 0 {
                ",\"active\":true}"
            } else {
                ",\"active\":false}"
            },
        );
        arr_s.push_str(&row);
        nd_s.push_str(&row);
        nd_s.push_byte(b'\n');
    }
    arr_s.push_byte(b']');
    assert(arr_s.len() > 65536usize);

    let seq_vec = json::from_json::<Vector<Particle>>(&arr_s).unwrap();
    let par_vec = json::parse_json_array_parallel::<Particle>(&arr_s).unwrap();
    assert_eq(par_vec.len(), n_rows);
    for i in 0..n_rows {
        assert_eq(*par_vec.at(i), *seq_vec.at(i));
    }

    let par_soa = json::parse_json_array_soa_parallel::<Particle>(&arr_s).unwrap();
    assert_eq(par_soa.len(), n_rows);
    for i in 0..n_rows {
        assert_eq(par_soa.id[i], seq_vec.at(i).id);
        assert_eq(par_soa.x[i], seq_vec.at(i).x);
        assert_eq(par_soa.y[i], seq_vec.at(i).y);
        assert_eq(par_soa.active[i], seq_vec.at(i).active);
    }

    // Reusable output buffer for parallel NDJSON (2 consecutive calls, zero leaks)
    let mut reusable = Vector::<Particle>::new();
    json::parse_ndjson_parallel_into::<Particle>(&nd_s, &mut reusable).unwrap();
    assert_eq(reusable.len(), n_rows);
    assert_eq(*reusable.at(n_rows - 1), *seq_vec.at(n_rows - 1));
    json::parse_ndjson_parallel_into::<Particle>(&nd_s, &mut reusable).unwrap();
    assert_eq(reusable.len(), n_rows);
    assert_eq(*reusable.at(0), *seq_vec.at(0));

    // Small fallback (< 64 KiB) and error path
    let small = json::parse_json_array_parallel::<Particle>("[{\"id\":1,\"x\":2.0,\"y\":3.0,\"active\":true}]").unwrap();
    assert_eq(small.len(), 1usize);
    assert(json::parse_json_array_parallel::<Particle>("[{\"id\":1}").is_err());

    // New parallel scratch & zero-merge reduce APIs (2 consecutive calls, zero leaks)
    let mut nd_scratch = json::NdjsonParallelScratch::<Particle>::new();
    json::parse_ndjson_parallel_with_scratch::<Particle>(&nd_s, &mut reusable, &mut nd_scratch).unwrap();
    assert_eq(reusable.len(), n_rows);
    assert_eq(*reusable.at(0), *seq_vec.at(0));
    json::parse_ndjson_parallel_with_scratch::<Particle>(&nd_s, &mut reusable, &mut nd_scratch).unwrap();
    assert_eq(reusable.len(), n_rows);
    assert_eq(*reusable.at(n_rows - 1), *seq_vec.at(n_rows - 1));

    let mut expected_id_sum: u64 = 0;
    for i in 0..n_rows {
        expected_id_sum = expected_id_sum.wrapping_add(seq_vec.at(i).id);
    }
    let nd_sum = json::reduce_ndjson_parallel::<Particle, u64, _, _, _>(
        &nd_s,
        || 0u64,
        |p: &Particle, acc: &mut u64| {
            *acc = acc.wrapping_add(p.id);
        },
        |a: u64, b: u64| a.wrapping_add(b),
    ).unwrap();
    assert_eq(nd_sum, expected_id_sum);

    let chunk_sums = json::for_each_ndjson_parallel_chunks::<Particle, u64, _, _>(
        &nd_s,
        || 0u64,
        |p: &Particle, acc: &mut u64| {
            *acc = acc.wrapping_add(p.id);
        },
    ).unwrap();
    let mut merged_sum: u64 = 0;
    for i in 0..chunk_sums.len() {
        merged_sum = merged_sum.wrapping_add(*chunk_sums.at(i));
    }
    assert_eq(merged_sum, expected_id_sum);

    let mut arr_reusable = Vector::<Particle>::new();
    let mut arr_scratch = json::ArrayParallelScratch::<Particle>::new();
    json::parse_json_array_parallel_into::<Particle>(&arr_s, &mut arr_reusable).unwrap();
    assert_eq(arr_reusable.len(), n_rows);
    json::parse_json_array_parallel_with_scratch::<Particle>(&arr_s, &mut arr_reusable, &mut arr_scratch).unwrap();
    assert_eq(arr_reusable.len(), n_rows);
    assert_eq(*arr_reusable.at(n_rows - 1), *seq_vec.at(n_rows - 1));

    let arr_sum = json::reduce_json_array_parallel::<Particle, u64, _, _, _>(
        &arr_s,
        || 0u64,
        |p: &Particle, acc: &mut u64| {
            *acc = acc.wrapping_add(p.id);
        },
        |a: u64, b: u64| a.wrapping_add(b),
    ).unwrap();
    assert_eq(arr_sum, expected_id_sum);

    // Adversarial `},{` inside string values (> 64 KiB) forces exact SIMD fallback cleanly
    let mut adv_s = String::with_capacity(96000);
    adv_s.push_byte(b'[');
    for i in 0..2000usize {
        if i > 0 {
            adv_s.push_byte(b',');
        }
        adv_s.push_str("{\"name\":\"a},{b\",\"score\":");
        json::format_u64_into(i as u64, &mut adv_s);
        adv_s.push_str(",\"ok\":true}");
    }
    adv_s.push_byte(b']');
    assert(adv_s.len() > 65536usize);
    let adv_par = json::parse_json_array_parallel::<SampleItem>(&adv_s).unwrap();
    assert_eq(adv_par.len(), 2000usize);
    assert_eq(adv_par.at(0).name.as_str(), "a},{b");
    assert_eq(adv_par.at(1999).score, 1999i64);
    rt::shutdown();
}

@derive(Eq, Encode, Decode)
struct SampleItem {
    pub name: String,
    pub score: i64,
    pub ok: bool,
}

@test
fn json_tape_stage2_edge_cases() {
    // Build > 256 B compact JSON exercising Stage 1 -> Stage 2 (`HAS_ESCAPES == 0`):
    // 1..8-digit ints, 9..16-digit ints, negative ints, -0, 0, decimals, -0.0, exponents, bools, null.
    let mut doc = String::with_capacity(1024);
    doc.push_byte(b'[');
    for i in 0..8usize {
        if i > 0 {
            doc.push_byte(b',');
        }
        doc.push_str("{\"id\":");
        json::format_u64_into(i as u64, &mut doc);
        doc.push_str(",\"ts\":170000000");
        json::format_u64_into(i as u64, &mut doc);
        doc.push_str(",\"neg\":-");
        json::format_u64_into((i + 1) as u64 * 123456789u64, &mut doc);
        doc.push_str(",\"z\":0,\"nz\":-0,\"f\":");
        if (i & 1) == 0 {
            doc.push_str("52.75");
        } else {
            doc.push_str("-0.0");
        }
        doc.push_str(",\"exp\":1.5e2,\"ok\":");
        doc.push_str(
            if (i & 1) == 0 {
                "true"
            } else {
                "false"
            },
        );
        doc.push_str(",\"nil\":null}");
    }
    doc.push_byte(b']');
    assert(doc.len() >= 256usize);

    let mut tp = json::TapeParser::with_capacity(doc.len());
    let root = tp.parse(&doc).unwrap();
    let arr = root.as_array().unwrap();
    assert_eq(arr.len(), 8usize);
    let mut idx: usize = 0;
    for elem in arr.iter() {
        let obj = elem.as_object().unwrap();
        let mut cur = obj.cursor();
        assert_eq(cur.try_match_key_u64("id").unwrap(), idx as u64);
        assert_eq(cur.try_match_key_u64("ts").unwrap(), 1700000000u64 + idx as u64);
        assert_eq(cur.try_match_key_i64("neg").unwrap(), -((idx + 1) as i64 * 123456789i64));
        assert_eq(cur.try_match_key_u64("z").unwrap(), 0u64);
        let nz = cur.try_match_key_f64("nz").unwrap();
        assert_eq(nz.to_bits(), 0x8000_0000_0000_0000u64);
        let fv = cur.try_match_key_f64("f").unwrap();
        if (idx & 1) == 0 {
            assert_eq(fv, 52.75);
        } else {
            assert_eq(fv.to_bits(), 0x8000_0000_0000_0000u64);
        }
        assert_eq(cur.try_match_key_f64("exp").unwrap(), 150.0);
        assert_eq(cur.try_match_key_bool("ok").unwrap(), (idx & 1) == 0);
        assert(cur.try_match_key("nil").unwrap().is_null());
        assert(cur.is_done());
        idx += 1;
    }

    // Build > 256 B escaped & whitespace-formatted JSON (`HAS_ESCAPES == 1`) with arrays of ints/strings
    let mut esc_doc = String::with_capacity(1024);
    esc_doc.push_str("[ \n");
    for i in 0..5usize {
        if i > 0 {
            esc_doc.push_str(" , \n");
        }
        esc_doc.push_str(
            "  { \"k\" : \"line1\\n\\\"q\\\"\\u0041\" , \"plain12\" : \"abcdefghijkl\" , \"scores\" : [ 0 , 42 , 99999999 ] , \"tags\" : [ \"short\" , \"medium_tag_12\" , \"very_long_unescaped_tag_0123456789\" ] }",
        );
    }
    esc_doc.push_str("\n ]");
    assert(esc_doc.len() >= 256usize);
    let esc_root = tp.parse(&esc_doc).unwrap();
    let esc_arr = esc_root.as_array().unwrap();
    assert_eq(esc_arr.len(), 5usize);
    let first_obj = esc_arr.at(0).unwrap().as_object().unwrap();
    assert_eq(first_obj.get("k").unwrap().as_str().unwrap(), "line1\n\"q\"A");
    assert_eq(first_obj.get("plain12").unwrap().as_str().unwrap(), "abcdefghijkl");
    let scores = first_obj.get("scores").unwrap().as_array().unwrap();
    assert_eq(scores.len(), 3usize);
    assert_eq(scores.at(2).unwrap().as_u64().unwrap(), 99999999u64);

    // Reject malformed >= 256 B inputs cleanly in Stage 2
    let mut pad_ws = String::with_capacity(300);
    for _ in 0..260usize {
        pad_ws.push_byte(b' ');
    }
    let bad_cases: [str; 7] = [
        "{\"a\":01}",
        "{\"a\":1.}",
        "{\"a\":-}",
        "{\"a\":1.2.3}",
        "{\"a\":true} trailing",
        "{\"a\":1,}",
        "{\"a\":1",
    ];
    for i in 0..7usize {
        let mut s = String::from(&pad_ws);
        s.push_str(bad_cases[i]);
        assert(tp.parse(&s).is_err());
    }
}

@test
fn json_fast_prim_roundtrip_edge_cases() {
    // Empty, single, and tricky-float fast-prim struct arrays through encode_json, from_json, and from_json_soa
    let empty = Vector::<Particle>::new();
    let enc_empty = json::to_json(&empty);
    assert_eq(enc_empty.as_str(), "[]");
    let dec_empty = json::from_json::<Vector<Particle>>(&enc_empty).unwrap();
    assert_eq(dec_empty.len(), 0usize);
    let soa_empty = json::from_json_soa::<Particle>(&enc_empty).unwrap();
    assert_eq(soa_empty.len(), 0usize);

    let mut pts = Vector::<Particle>::new();
    pts.push(Particle { id: 0u32, x: 0.0, y: -0.0, active: false });
    pts.push(Particle { id: 1u32, x: 1.25, y: -12.375, active: true });
    pts.push(Particle { id: 4294967295u32, x: 1.2345, y: -98765.4321, active: true });
    pts.push(Particle { id: 7u32, x: 1.23456789012345, y: 1e20, active: false });
    pts.push(Particle { id: 8u32, x: 1e-12, y: -1e-12, active: true });

    let enc = json::to_json(&pts);
    let dec = json::from_json::<Vector<Particle>>(&enc).unwrap();
    assert_eq(dec.len(), pts.len());
    for i in 0..pts.len() {
        assert_eq(dec.at(i).id, pts.at(i).id);
        assert_eq(dec.at(i).x, pts.at(i).x);
        assert_eq(dec.at(i).y, pts.at(i).y);
        assert_eq(dec.at(i).active, pts.at(i).active);
    }
    let soa = json::from_json_soa::<Particle>(&enc).unwrap();
    assert_eq(soa.len(), pts.len());
    for i in 0..pts.len() {
        assert_eq(soa.id[i], pts.at(i).id);
        assert_eq(soa.x[i], pts.at(i).x);
        assert_eq(soa.y[i], pts.at(i).y);
        assert_eq(soa.active[i], pts.at(i).active);
    }
}
