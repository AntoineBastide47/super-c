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
fn json_value_arena_mutation_and_schema_edge_cases() {
    // 1. Mutating empty and parsed root arrays (`push`, `set_at`, `pop`, growth)
    let empty_arr = json::parse_value_arena("[]").unwrap();
    assert(empty_arr.push(json::ArenaValue::Int(10)));
    assert(empty_arr.push(json::ArenaValue::Int(20)));
    assert(empty_arr.push(json::ArenaValue::Int(30)));
    assert(empty_arr.push(json::ArenaValue::Int(40)));
    assert(empty_arr.push(json::ArenaValue::Int(50)));
    assert_eq(empty_arr.len(), 5usize);
    assert(empty_arr.set_at(2, json::ArenaValue::Int(300)));
    assert(!empty_arr.set_at(9, json::ArenaValue::Int(0)));
    assert_eq(empty_arr.at(2).unwrap().as_i64().unwrap(), 300);
    assert_eq(empty_arr.pop().unwrap().as_i64().unwrap(), 50);
    assert_eq(empty_arr.len(), 4usize);

    // 2. Mutating empty and parsed root objects (`insert`, overwrite, >16 hash spill, `remove`)
    let empty_obj = json::parse_value_arena("{}").unwrap();
    assert(empty_obj.insert("first", json::ArenaValue::Int(1)));
    assert(empty_obj.insert("second", json::ArenaValue::Str(empty_obj.arena().alloc_str("two"))));
    assert(empty_obj.insert("first", json::ArenaValue::Int(11)));
    assert_eq(empty_obj.len(), 2usize);
    assert_eq(empty_obj.get("first").unwrap().as_i64().unwrap(), 11);
    assert_eq(empty_obj.get("second").unwrap().as_str().unwrap(), "two");

    // Grow past ARENA_OBJ_HASH_THRESHOLD (16) and trigger rehash + order-preserving remove
    for i in 0..24 {
        let mut k = String::from_str("field_");
        json::format_i64_into(i, &mut k);
        assert(empty_obj.insert(&k, json::ArenaValue::Int(i * 10)));
    }
    assert_eq(empty_obj.len(), 26usize);
    assert(empty_obj.insert("field_7", json::ArenaValue::Int(777)));
    assert_eq(empty_obj.len(), 26usize);
    assert_eq(empty_obj.get("field_7").unwrap().as_i64().unwrap(), 777);
    assert_eq(empty_obj.remove("field_7").unwrap().as_i64().unwrap(), 777);
    assert(empty_obj.get("field_7").is_none());
    assert_eq(empty_obj.len(), 25usize);
    assert_eq(empty_obj.get("field_23").unwrap().as_i64().unwrap(), 230);
    assert_eq(empty_obj.remove("second").unwrap().as_str().unwrap(), "two");
    assert_eq(empty_obj.len(), 24usize);

    // 3. Nested mutation via `doc.arena()`
    let nested = json::parse_value_arena("{\"items\":[1,2],\"meta\":{\"ok\":false}}").unwrap();
    let a = nested.arena();
    let items = nested.get("items").unwrap().as_array().unwrap();
    let _ = a.array_push(items, json::ArenaValue::Int(3));
    assert(a.array_set(items, 0, json::ArenaValue::Int(100)));
    let meta = nested.get("meta").unwrap().as_object().unwrap();
    let _ = a.object_insert(meta, "ok", json::ArenaValue::Bool(true));
    let _ = a.object_insert(meta, "tag", json::ArenaValue::Str(a.alloc_str("fast")));
    assert_eq(nested.get("items").unwrap().len(), 3usize);
    assert_eq(nested.get("items").unwrap().at(0).unwrap().as_i64().unwrap(), 100);
    assert_eq(nested.get("items").unwrap().at(2).unwrap().as_i64().unwrap(), 3);
    assert_eq(nested.get("meta").unwrap().get("ok").unwrap().as_bool().unwrap(), true);
    assert_eq(nested.get("meta").unwrap().get("tag").unwrap().as_str().unwrap(), "fast");

    // 4. Schema-change + duplicate-key + whitespace + escaped-key edge cases for KeyPred
    let schema_mix = "[{\"a\":1,\"b\":2,\"c\":3},{\"a\":10,\"x\":20,\"b\":30},{\"a\":100,\"b\":200,\"a\":300},{\"a\" : 1 , \"b\" : -0.0 , \"big\" : 18446744073709551615}]";
    let sm = json::parse_value_arena(schema_mix).unwrap();
    assert_eq(sm.len(), 4usize);
    assert_eq(sm.at(1).unwrap().get("x").unwrap().as_i64().unwrap(), 20);
    assert_eq(sm.at(1).unwrap().get("b").unwrap().as_i64().unwrap(), 30);
    assert_eq(sm.at(2).unwrap().len(), 2usize);
    assert_eq(sm.at(2).unwrap().get("a").unwrap().as_i64().unwrap(), 300);
    assert_eq(sm.at(2).unwrap().get("b").unwrap().as_i64().unwrap(), 200);
    assert_eq(sm.at(3).unwrap().get("b").unwrap().as_f64().unwrap().to_bits(), 0x8000_0000_0000_0000u64);
    assert_eq(sm.at(3).unwrap().get("big").unwrap().as_u64().unwrap(), u64::MAX);

    // Escaped key collision deduplication
    let esc_dup = json::parse_value_arena("{\"a\\nb\":1,\"a\\u000ab\":2}").unwrap();
    assert_eq(esc_dup.len(), 1usize);
    assert_eq(esc_dup.get("a\nb").unwrap().as_i64().unwrap(), 2);

    // Malformed JSON edge cases
    assert(json::parse_value_arena("").is_err());
    assert(json::parse_value_arena("   ").is_err());
    assert(json::parse_value_arena("1 2").is_err());
    assert(json::parse_value_arena("01").is_err());
    assert(json::parse_value_arena("1.").is_err());
    assert(json::parse_value_arena("123abc").is_err());
    assert(json::parse_value_arena("\"unclosed").is_err());
    assert(json::parse_value_arena("\"bad\\q\"").is_err());
    assert(json::parse_value_arena("\"raw\nctrl\"").is_err());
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

struct ChunkedBytesReader {
    data: Vector<u8>,
    pos: usize,
    chunk_limit: usize,
}

extend ChunkedBytesReader {
    fn from_str(s: str, chunk_limit: usize) ChunkedBytesReader {
        let mut v = Vector::<u8>::with_capacity(s.len());
        v.resize_default(s.len());
        for i in 0..s.len() {
            v[i] = unsafe *(s.ptr() + i);
        }
        return ChunkedBytesReader { data: v, pos: 0, chunk_limit: chunk_limit };
    }
}

extend ChunkedBytesReader as Reader {
    pub fn read(self: &mut Self, buf: []mut u8) Result<usize, IoError> {
        let rem = self.data.len() - self.pos;
        if rem == 0 {
            return Ok(0usize);
        }
        let mut take = rem;
        if take > self.chunk_limit {
            take = self.chunk_limit;
        }
        if take > buf.len() {
            take = buf.len();
        }
        for i in 0..take {
            buf[i] = self.data[self.pos + i];
        }
        self.pos += take;
        return Ok(take);
    }
}

@test
fn json_stream_jsonl_and_reader_writer() {
    // 1. In-memory JSONL lines, typed parse, SoA parse, and serialization
    let sample_jsonl = "\n  {\"id\":1,\"x\":1.5,\"y\":-2.25,\"active\":true}\r\n\r\n{\"id\":2,\"x\":3.0,\"y\":4.5,\"active\":false}\n   \n{\"id\":3,\"x\":-0.5,\"y\":0.0,\"active\":true}  ";
    let mut line_count: usize = 0;
    for _ in json::jsonl_lines(sample_jsonl) {
        line_count += 1;
    }
    assert_eq(line_count, 3usize);

    let parsed = json::parse_jsonl::<Particle>(sample_jsonl).unwrap();
    assert_eq(parsed.len(), 3usize);
    assert_eq(parsed[0].id, 1u32);
    assert_eq(parsed[1].x, 3.0);
    assert_eq(parsed[2].active, true);

    let soa_p = json::parse_jsonl_soa::<Particle>(sample_jsonl).unwrap();
    assert_eq(soa_p.len(), 3usize);
    assert_eq(soa_p.id[2], 3u32);

    let emitted = json::to_jsonl(&parsed);
    let emitted_soa = json::to_jsonl_soa(&soa_p);
    assert_eq(emitted.as_str(), emitted_soa.as_str());
    let mut into_buf = String::new();
    json::to_jsonl_into(&parsed, &mut into_buf);
    assert_eq(into_buf.as_str(), emitted.as_str());

    // 2. Chunked streaming JsonlReader (3 bytes per read -> crosses every buffer boundary)
    let mut r1 = json::JsonlReader::<ChunkedBytesReader>::with_capacity(
        ChunkedBytesReader::from_str(sample_jsonl, 3),
        256,
    );
    let collected = r1.collect_decoded::<Particle>().unwrap();
    assert_eq(collected.len(), 3usize);
    assert_eq(collected[1], parsed[1]);

    // Stream as Value, ArenaDoc, and TapeRef
    let mut r2 = json::JsonlReader::<ChunkedBytesReader>::new(ChunkedBytesReader::from_str(sample_jsonl, 7));
    let v0 = r2.next_value().unwrap().unwrap();
    assert_eq(v0.get("id").unwrap().as_u64().unwrap(), 1u64);
    let a1 = r2.next_arena().unwrap().unwrap();
    assert_eq(a1.get("id").unwrap().as_u64().unwrap(), 2u64);
    let mut tp = json::TapeParser::new();
    let t2 = r2.next_tape(&mut tp).unwrap().unwrap();
    assert_eq(t2.get("id").unwrap().as_u64().unwrap(), 3u64);
    assert(r2.next_line().unwrap().is_none());

    // 3. Streaming JsonlWriter into String (implements Writer)
    let mut jw = json::JsonlWriter::<String>::with_capacity(String::new(), 256);
    jw.write_record(&parsed[0]).unwrap();
    jw.write_value(&v0).unwrap();
    jw.write_arena(&a1).unwrap();
    jw.write_tape(t2).unwrap();
    jw.write_raw_line("{\"raw\":true}").unwrap();
    jw.flush().unwrap();
    let written = jw.get_ref().as_str();
    let mut count_written: usize = 0;
    for _ in json::jsonl_lines(written) {
        count_written += 1;
    }
    assert_eq(count_written, 5usize);
    jw.finish().unwrap();

    // 4. Whole-document from_reader / parse_value_reader / parse_arena_reader / to_writer / to_writer_pretty
    let mut doc_out = String::new();
    json::to_writer(&mut doc_out, &parsed).unwrap();
    let mut cr = ChunkedBytesReader::from_str(&doc_out, 5);
    let rt_vec = json::from_reader::<Vector<Particle>, ChunkedBytesReader>(&mut cr).unwrap();
    assert_eq(rt_vec.len(), 3usize);
    assert_eq(rt_vec[2], parsed[2]);

    let mut pretty_out = String::new();
    json::to_writer_pretty(&mut pretty_out, &parsed[0], 2).unwrap();
    assert(pretty_out.len() > json::to_json(&parsed[0]).len());
    let mut cr_v = ChunkedBytesReader::from_str(&pretty_out, 4);
    let val_r = json::parse_value_reader(&mut cr_v).unwrap();
    assert_eq(val_r.get("id").unwrap().as_u64().unwrap(), 1u64);
    let mut cr_a = ChunkedBytesReader::from_str(&pretty_out, 4);
    let arena_r = json::parse_arena_reader(&mut cr_a).unwrap();
    assert_eq(arena_r.get("x").unwrap().as_f64().unwrap(), 1.5);
}

@test
fn json_pointer_merge_patch_and_json_patch() {
    // 1. RFC 6901 JSON Pointer across Value, ArenaDoc, TapeRef, and OnDemandCursor
    let doc_src = "{\"foo\":[\"bar\",\"baz\"],\"\":0,\"a/b\":1,\"c%d\":2,\"m~n\":8,\"~1\":9,\"nested\":{\"k\":[10,20,30]}}";
    let mut val = json::parse_value(doc_src).unwrap();
    let arena_doc = json::parse_value_arena(doc_src).unwrap();
    let mut tp = json::TapeParser::new();
    let tref = tp.parse(doc_src).unwrap();

    // Root pointer ""
    assert(json::value_at_pointer(&val, "").unwrap().as_object().is_some());
    assert_eq(json::value_at_pointer(&val, "/foo/0").unwrap().as_str().unwrap(), "bar");
    assert_eq(json::value_at_pointer(&val, "/foo/1").unwrap().as_str().unwrap(), "baz");
    assert_eq(json::value_at_pointer(&val, "/").unwrap().as_u64().unwrap(), 0u64);
    assert_eq(json::value_at_pointer(&val, "/a~1b").unwrap().as_u64().unwrap(), 1u64);
    assert_eq(json::value_at_pointer(&val, "/m~0n").unwrap().as_u64().unwrap(), 8u64);
    // ~01 MUST decode to "~1", NOT "/"!
    assert_eq(json::value_at_pointer(&val, "/~01").unwrap().as_u64().unwrap(), 9u64);
    assert_eq(json::value_at_pointer(&val, "/nested/k/2").unwrap().as_u64().unwrap(), 30u64);
    // Invalid pointers rejected
    assert(json::value_at_pointer(&val, "foo").is_none());
    assert(json::value_at_pointer(&val, "/foo/01").is_none());
    assert(json::value_at_pointer(&val, "/foo/2").is_none());
    assert(json::value_at_pointer(&val, "/~2").is_none());

    // Arena + Tape + OnDemand parity
    assert_eq(json::arena_at_pointer(arena_doc.root(), "/a~1b").unwrap().as_u64().unwrap(), 1u64);
    assert_eq(json::arena_at_pointer(arena_doc.root(), "/nested/k/1").unwrap().as_u64().unwrap(), 20u64);
    assert_eq(json::tape_at_pointer(tref, "/m~0n").unwrap().as_u64().unwrap(), 8u64);
    assert_eq(json::tape_at_pointer(tref, "/nested/k/2").unwrap().as_u64().unwrap(), 30u64);

    let mut od = json::OnDemandParser::new();
    let mut cur = od.iterate(doc_src).unwrap();
    assert(cur.at_pointer("/nested/k/2").unwrap());
    assert_eq(cur.read_u64().unwrap(), 30u64);
    let mut cur2 = od.iterate(doc_src).unwrap();
    assert(cur2.at_pointer("/a~1b").unwrap());
    assert_eq(cur2.read_u64().unwrap(), 1u64);

    // Mutable pointer update
    if let Some(slot) = json::value_at_pointer_mut(&mut val, "/nested/k/0") {
        *slot = json::Value::Int(999);
    }
    assert_eq(json::value_at_pointer(&val, "/nested/k/0").unwrap().as_i64().unwrap(), 999i64);

    // 2. RFC 7396 Merge Patch (Value + ArenaDoc)
    let mut mp_target = json::parse_value(
        "{\"title\":\"Goodbye!\",\"author\":{\"givenName\":\"John\",\"familyName\":\"Doe\"},\"tags\":[\"example\",\"sample\"],\"content\":\"This will be unchanged\"}",
    ).unwrap();
    let mp_patch = json::parse_value(
        "{\"title\":\"Hello!\",\"phoneNumber\":\"+01-123-456-7890\",\"author\":{\"familyName\":null},\"tags\":[\"example\"]}",
    ).unwrap();
    json::merge_patch_value(&mut mp_target, &mp_patch);
    assert_eq(json::value_at_pointer(&mp_target, "/title").unwrap().as_str().unwrap(), "Hello!");
    assert_eq(json::value_at_pointer(&mp_target, "/phoneNumber").unwrap().as_str().unwrap(), "+01-123-456-7890");
    assert(json::value_at_pointer(&mp_target, "/author/familyName").is_none());
    assert_eq(json::value_at_pointer(&mp_target, "/author/givenName").unwrap().as_str().unwrap(), "John");
    assert_eq(json::value_at_pointer(&mp_target, "/tags").unwrap().len(), 1usize);

    let mp_arena = json::parse_value_arena("{\"a\":\"b\",\"c\":{\"d\":\"e\",\"f\":\"g\"}}").unwrap();
    json::merge_patch_doc(&mp_arena, "{\"a\":\"z\",\"c\":{\"f\":null,\"h\":42}}").unwrap();
    assert_eq(json::arena_at_pointer(mp_arena.root(), "/a").unwrap().as_str().unwrap(), "z");
    assert(json::arena_at_pointer(mp_arena.root(), "/c/f").is_none());
    assert_eq(json::arena_at_pointer(mp_arena.root(), "/c/h").unwrap().as_u64().unwrap(), 42u64);

    // 3. RFC 6902 JSON Patch + atomicity + diff_values
    let mut doc = json::parse_value("{\"a\":\"foo\",\"b\":[1,2,3]}").unwrap();
    let patch_s = "[{\"op\":\"test\",\"path\":\"/a\",\"value\":\"foo\"},{\"op\":\"replace\",\"path\":\"/a\",\"value\":\"bar\"},{\"op\":\"add\",\"path\":\"/b/-\",\"value\":4},{\"op\":\"copy\",\"from\":\"/a\",\"path\":\"/c\"},{\"op\":\"move\",\"from\":\"/b/0\",\"path\":\"/moved\"},{\"op\":\"remove\",\"path\":\"/b/0\"}]";
    json::apply_patch_str(&mut doc, patch_s).unwrap();
    assert_eq(json::value_at_pointer(&doc, "/a").unwrap().as_str().unwrap(), "bar");
    assert_eq(json::value_at_pointer(&doc, "/c").unwrap().as_str().unwrap(), "bar");
    assert_eq(json::value_at_pointer(&doc, "/moved").unwrap().as_u64().unwrap(), 1u64);
    assert_eq(json::value_at_pointer(&doc, "/b").unwrap().len(), 2usize);
    assert_eq(json::value_at_pointer(&doc, "/b/0").unwrap().as_u64().unwrap(), 3u64);

    // Atomic rollback when a later op fails
    let before = doc.clone();
    let failing_patch = "[{\"op\":\"replace\",\"path\":\"/a\",\"value\":\"mutated\"},{\"op\":\"test\",\"path\":\"/a\",\"value\":\"wrong\"}]";
    let err = json::apply_patch_str(&mut doc, failing_patch).unwrap_err();
    assert_eq(err.kind, json::PatchErrorKind::TestFailed);
    assert_eq(err.op_index, 1usize);
    assert(doc.equals(&before));

    // Move into self rejected
    let bad_move = "[{\"op\":\"move\",\"from\":\"/b\",\"path\":\"/b/0\"}]";
    assert_eq(json::apply_patch_str(&mut doc, bad_move).unwrap_err().kind, json::PatchErrorKind::MoveIntoSelf);

    // diff_values round-trip
    let from_v = json::parse_value("{\"keep\":1,\"drop\":2,\"arr\":[10,20,30],\"obj\":{\"x\":1,\"y\":2}}").unwrap();
    let to_v = json::parse_value("{\"keep\":1,\"add\":\"hi\",\"arr\":[10,99],\"obj\":{\"x\":1,\"z\":3}}").unwrap();
    let diff = json::diff_values(&from_v, &to_v);
    let mut patched = from_v.clone();
    json::apply_patch_value(&mut patched, &diff).unwrap();
    assert(patched.equals(&to_v));
}

@test
fn json_relaxed_jsonc_and_json5() {
    let jsonc_doc = "{\n  // line comment with \"quotes\" and }\n  \"url\": \"https://example.com/*not-comment*/\",\n  /* block\n     comment */\n  \"arr\": [1, 2, 3,],\n}\n";
    // Strict rejects JSONC
    assert(json::parse_value_with(jsonc_doc, json::ParseOptions::strict()).is_err());
    let v_jsonc = json::parse_value_with(jsonc_doc, json::ParseOptions::jsonc()).unwrap();
    assert_eq(v_jsonc.get("url").unwrap().as_str().unwrap(), "https://example.com/*not-comment*/");
    assert_eq(v_jsonc.get("arr").unwrap().len(), 3usize);

    let a_jsonc = json::parse_arena_with(jsonc_doc, json::ParseOptions::jsonc()).unwrap();
    assert_eq(a_jsonc.get("arr").unwrap().len(), 3usize);

    // JSON5: unquoted keys, single quotes, trailing commas, hex, +num, .5, 5., NaN, Infinity, -Infinity
    let json5_doc = "{ unquoted_key: 'it\\'s \"quoted\"', $hex: 0xFF, plus: +42, lead: .5, trail: 5., nan: NaN, inf: Infinity, ninf: -Infinity, }";
    let v5 = json::parse_value_with(json5_doc, json::ParseOptions::json5()).unwrap();
    assert_eq(v5.get("unquoted_key").unwrap().as_str().unwrap(), "it's \"quoted\"");
    assert_eq(v5.get("$hex").unwrap().as_i64().unwrap(), 255i64);
    assert_eq(v5.get("plus").unwrap().as_i64().unwrap(), 42i64);
    assert_eq(v5.get("lead").unwrap().as_f64().unwrap(), 0.5);
    assert_eq(v5.get("trail").unwrap().as_f64().unwrap(), 5.0);
    assert(v5.get("nan").unwrap().as_f64().unwrap().is_nan());
    assert(v5.get("inf").unwrap().as_f64().unwrap().is_infinite());
    assert(v5.get("ninf").unwrap().as_f64().unwrap() < 0.0);

    let a5 = json::parse_arena_with(json5_doc, json::ParseOptions::json5()).unwrap();
    assert(a5.get("nan").unwrap().as_f64().unwrap().is_nan());
    assert(a5.get("inf").unwrap().as_f64().unwrap().is_infinite());

    // Typed from_json_with and TapeParser parse_tape_with on JSONC/JSON5 finite subset
    let typed_src = "{ /* comment */ id: 7, x: +.5, y: -2., active: true, }";
    let p = json::from_json_with::<Particle>(typed_src, json::ParseOptions::json5()).unwrap();
    assert_eq(p.id, 7u32);
    assert_eq(p.x, 0.5);
    assert_eq(p.y, -2.0);
    assert(p.active);

    let mut tp = json::TapeParser::new();
    let tr = json::parse_tape_with(&mut tp, typed_src, json::ParseOptions::json5()).unwrap();
    assert_eq(tr.get("id").unwrap().as_u64().unwrap(), 7u64);
}

@derive(Eq, Encode, Decode)
struct FinancialEnvelope {
    pub amount: json::RawNumber,
    pub payload: json::RawJson,
}

@test
fn json_raw_number_raw_json_and_dom_serialize() {
    // 1. RawNumber + RawJson exact preservation across JSON and Binary codecs
    let raw_src = "{\"amount\":999999999999999999999999.1234500,\"payload\":{\"nested\":[1,true,\"ok\"]}}";
    let env = json::from_json::<FinancialEnvelope>(raw_src).unwrap();
    assert_eq(env.amount.as_str(), "999999999999999999999999.1234500");
    assert_eq(env.payload.as_str(), "{\"nested\":[1,true,\"ok\"]}");
    let re_json = json::to_json(&env);
    assert_eq(re_json.as_str(), raw_src);

    let rn_int = json::RawNumber::parse("-42").unwrap();
    assert_eq(rn_int.parse_i64().unwrap(), -42i64);
    assert(rn_int.parse_u64().is_none());
    assert_eq(rn_int.parse_f64().unwrap(), -42.0);
    assert(json::RawNumber::parse("01").is_none());
    assert(json::RawNumber::parse("1.").is_none());

    let p_raw = json::RawJson::parse("{\"id\":5,\"x\":1.25,\"y\":2.5,\"active\":true}").unwrap();
    let p_dec = p_raw.decode::<Particle>().unwrap();
    assert_eq(p_dec.id, 5u32);

    // 2. OnDemandCursor::read_raw_number and read_raw_json (zero-copy)
    let mut od = json::OnDemandParser::new();
    let mut cur = od.iterate(raw_src).unwrap();
    assert(cur.find_field("amount").unwrap());
    assert_eq(cur.read_raw_number().unwrap(), "999999999999999999999999.1234500");
    let mut cur2 = od.iterate(raw_src).unwrap();
    assert(cur2.find_field("payload").unwrap());
    assert_eq(cur2.read_raw_json().unwrap(), "{\"nested\":[1,true,\"ok\"]}");

    // 3. TapeRef::dump_into / to_string_pretty / raw_str and ArenaDoc wire::Encode
    let mut tp = json::TapeParser::new();
    let tref = tp.parse(raw_src).unwrap();
    assert_eq(tref.get("payload").unwrap().get("nested").unwrap().at(2).unwrap().raw_str().unwrap(), "ok");
    assert(tref.get("amount").unwrap().raw_str().is_none());
    let mut dumped = String::new();
    tref.dump_into(&mut dumped);
    let reparsed_val = json::parse_value(&dumped).unwrap();
    assert(reparsed_val.get("payload").is_some());
    let pretty_tape = tref.to_string_pretty(2);
    assert(pretty_tape.len() > dumped.len());

    let adoc = json::parse_value_arena("{\"a\":1,\"b\":[true,\"hi\"]}").unwrap();
    let enc_adoc = json::to_json(&adoc);
    assert_eq(enc_adoc.as_str(), adoc.to_string().as_str());
    let pretty_typed = json::to_json_pretty(&env, 2);
    assert(pretty_typed.len() > re_json.len());
    let env2 = json::from_json::<FinancialEnvelope>(&pretty_typed).unwrap();
    assert_eq(env2, env);
}

@test
fn json_parallel_arena_dom_and_parallel_serialize() {
    let n_rows: usize = 2000;
    let mut pts = Vector::<Particle>::with_capacity(n_rows);
    for i in 0..n_rows {
        pts.push(
            Particle { id: i as u32, x: (i % 100) as f64 * 0.25, y: -((i % 50) as f64) * 0.5, active: (i & 1) == 0 },
        );
    }

    // Parallel array serialize matches single-threaded `to_json` byte-for-byte
    let seq_arr = json::to_json(&pts);
    let par_arr = json::to_json_parallel(&pts);
    assert_eq(par_arr.as_str(), seq_arr.as_str());
    assert(par_arr.len() > 65536usize);

    // Parallel JSONL serialize matches single-threaded `to_jsonl` byte-for-byte
    let seq_jsonl = json::to_jsonl(&pts);
    let par_jsonl = json::to_jsonl_parallel(&pts);
    assert_eq(par_jsonl.as_str(), seq_jsonl.as_str());

    // Parallel SoA serialize matches single-threaded `to_json_soa` / `to_jsonl_soa` byte-for-byte
    let soa_pts = json::from_json_soa::<Particle>(&seq_arr).unwrap();
    assert_eq(json::to_json_soa_parallel(&soa_pts).as_str(), json::to_json_soa(&soa_pts).as_str());
    assert_eq(json::to_jsonl_soa_parallel(&soa_pts).as_str(), json::to_jsonl_soa(&soa_pts).as_str());

    // Parallel Arena DOM over JSONL and JSON array
    let jsonl_chunks = json::parse_jsonl_arena_parallel(&par_jsonl).unwrap();
    let mut total_jsonl: usize = 0;
    let mut id_sum_jsonl: u64 = 0;
    for c in 0..jsonl_chunks.len() {
        let arr = jsonl_chunks[c].root().as_array().unwrap();
        let mut it = arr.iter();
        while let Some(item) = it.next() {
            id_sum_jsonl += item.get("id").unwrap().as_u64().unwrap();
            total_jsonl += 1;
        }
    }
    assert_eq(total_jsonl, n_rows);
    let expected_sum = n_rows as u64 * (n_rows - 1) as u64 / 2u64;
    assert_eq(id_sum_jsonl, expected_sum);

    let arr_chunks = json::parse_json_array_arena_parallel(&par_arr).unwrap();
    let mut total_arr: usize = 0;
    let mut id_sum_arr: u64 = 0;
    for c in 0..arr_chunks.len() {
        let arr = arr_chunks[c].root().as_array().unwrap();
        let mut it = arr.iter();
        while let Some(item) = it.next() {
            id_sum_arr += item.get("id").unwrap().as_u64().unwrap();
            total_arr += 1;
        }
    }
    assert_eq(total_arr, n_rows);
    assert_eq(id_sum_arr, expected_sum);
    rt::shutdown();
}
