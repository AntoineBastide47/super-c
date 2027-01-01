// High-performance SIMD RFC 8259 JSON library for Super-C (`std::json`).
//
// Exposes five integrated layers over a shared SIMD/Dragonbox/Eisel-Lemire engine:
// 1. Typed single-pass schema-specialized codecs (`from_json`, `to_json`, `to_json_pretty`)
// 2. Direct-to-`SoA<T>` columnar decoding (`from_json_soa`, `from_ndjson_soa`, `to_json_soa`)
// 3. Flat 64-bit word Tape DOM (`TapeParser`, `TapeRef`, `TapeObject`, `TapeArray`) with O(1) reuse
// 4. Zero-copy On-Demand streaming (`OnDemandParser`, `OnDemandCursor`, `JsonStr`)
// 5. Compact 16-byte owned DOM (`Value`, 8-byte `CompactStr`, `SmallMap<CompactStr, Value, 6>`, `parse_value`)
// 6. Multi-core NDJSON (`parse_ndjson_parallel`) & speculative 2-state parallel Stage 1 (`index_parallel`)
import std::json::num as *;
import std::json::pad as *;
import std::json::utf8 as *;
import std::json::stage1 as *;
import std::json::tape as *;
import std::json::ondemand as *;
import std::json::value as *;
import std::json::soa as *;
import std::json::parallel as *;
import std::json::stream as *;
import std::json::pointer as *;
import std::json::relaxed as *;
import std::json::raw as *;
import std::wire as wire;

/// Deserialize a `T: wire::Decode` from compact or formatted RFC 8259 JSON `s`.
pub fn from_json<T: wire::Decode>(s: str) Result<T, wire::WireError> {
    return wire::from_json::<T>(s);
}

/// Serialize `v: &T` into a compact UTF-8 JSON `String`.
pub fn to_json<T: wire::Encode>(v: &T) String {
    return wire::to_json(v);
}

/// Serialize `v: &T` into a pretty-printed UTF-8 JSON `String` indented by `indent` spaces per level.
pub fn to_json_pretty<T: wire::Encode>(v: &T, indent: usize) String {
    return wire::to_json_pretty(v, indent);
}

/// Append the compact UTF-8 JSON encoding of `v` into `out`.
pub fn encode_json_into<T: wire::Encode>(v: &T, out: &mut String) {
    wire::encode_json_into(v, out);
}
