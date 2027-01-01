// Exact raw JSON number and raw JSON value preservation for `std::json` and `std::wire`.
//
// `RawNumber` preserves exact arbitrary-precision decimal/bigint JSON numbers across decode and
// encode without `f64` rounding (critical for financial amounts, 64-bit snowflake IDs, and
// canonical signing). `RawJson` captures and replays any validated RFC 8259 JSON subtree verbatim.
import std::json::num as jnum;
import std::json::ondemand as od;
import std::wire as wire;

/// Owned validated RFC 8259 JSON number preserving exact source spelling (e.g. `"123.4500"`,
/// `"999999999999999999999999999999"`). Implements `wire::Decode` and `wire::Encode`.
@derive(Clone, Eq, Format)
pub struct RawNumber {
    raw: String,
}

extend RawNumber {
    /// Construct a `RawNumber` after validating `s` against strict RFC 8259 number grammar.
    pub fn parse(s: str) Option<RawNumber> {
        let end = switch od::scan_json_number_end(s.ptr(), 0, s.len()) {
            Some(e) => e,
            None => {
                return None;
            },
        };
        if end != s.len() {
            return None;
        }
        return Some(RawNumber { raw: String::from_str(s) });
    }

    /// Borrow the exact raw JSON number text.
    pub const fn as_str(self: &Self) str {
        return self.raw.as_str();
    }

    /// Parse the raw number as an exact `i64` if it represents an in-range signed integer.
    pub const fn parse_i64(self: &Self) Option<i64> {
        return jnum::parse_json_i64(&self.raw);
    }

    /// Parse the raw number as an exact `u64` if it represents an in-range unsigned integer.
    pub const fn parse_u64(self: &Self) Option<u64> {
        return jnum::parse_json_u64(&self.raw);
    }

    /// Parse the raw number as an IEEE 754 `f64` using Eisel-Lemire + exact fallback.
    pub fn parse_f64(self: &Self) Option<f64> {
        return jnum::parse_json_f64(&self.raw);
    }
}

extend RawNumber as wire::Encode {
    pub fn encode_json(self: &Self, w: &mut wire::JsonWriter) {
        w.write_raw_json(&self.raw);
    }

    pub fn encode_bin(self: &Self, w: &mut wire::BinWriter) {
        w.write_str(&self.raw);
    }
}

extend RawNumber as wire::Decode {
    pub fn decode_json(r: &mut wire::JsonReader) Result<RawNumber, wire::WireError> {
        r.skip_ws();
        let src = r.source();
        let start = r.offset();
        let n = src.len();
        if start >= n {
            return Err(wire::WireError::new(UnexpectedEof, n));
        }
        let end = switch od::scan_json_number_end(src.ptr(), start, n) {
            Some(e) => e,
            None => {
                return Err(wire::WireError::new(InvalidNumber, start));
            },
        };
        if end < n {
            let stop = unsafe *(src.ptr() + end);
            if stop != b' ' && stop != b'\t' && stop != b'\n' && stop != b'\r' && stop != b',' && stop != b']' && stop != b'}' {
                return Err(wire::WireError::new(InvalidNumber, start));
            }
        }
        r.set_offset(end);
        let slice = unsafe str::from_raw(src.ptr() + start, end - start);
        return Ok(RawNumber { raw: String::from_str(slice) });
    }

    pub fn decode_bin(r: &mut wire::BinReader) Result<RawNumber, wire::WireError> {
        let s = r.read_string()?;
        let ok = switch od::scan_json_number_end(s.as_str().ptr(), 0, s.len()) {
            Some(e) => e == s.len(),
            None => false,
        };
        if !ok {
            return Err(wire::WireError::new(InvalidNumber, r.offset()));
        }
        return Ok(RawNumber { raw: s });
    }
}

/// Owned validated raw RFC 8259 JSON value captured verbatim during typed `wire::Decode` and
/// re-emitted verbatim during `wire::Encode` (equivalent to Go's `json.RawMessage` / Rust's `RawValue`).
@derive(Clone, Eq, Format)
pub struct RawJson {
    raw: String,
}

extend RawJson {
    /// Construct a `RawJson` after validating that `s` contains exactly one RFC 8259 JSON value.
    pub fn parse(s: str) Option<RawJson> {
        let mut r = wire::JsonReader::new(s);
        r.skip_ws();
        let start = r.offset();
        if start >= s.len() {
            return None;
        }
        switch r.skip_value() {
            Ok(_) => {},
            Err(_) => {
                return None;
            },
        }
        let end = r.offset();
        if r.expect_eof().is_err() {
            return None;
        }
        let slice = unsafe str::from_raw(s.ptr() + start, end - start);
        return Some(RawJson { raw: String::from_str(slice) });
    }

    /// Borrow the verbatim raw JSON text.
    pub const fn as_str(self: &Self) str {
        return self.raw.as_str();
    }

    /// Decode the captured raw JSON payload into a concrete typed `T: wire::Decode`.
    pub fn decode<T: wire::Decode>(self: &Self) Result<T, wire::WireError> {
        return wire::from_json::<T>(&self.raw);
    }
}

extend RawJson as wire::Encode {
    pub fn encode_json(self: &Self, w: &mut wire::JsonWriter) {
        w.write_raw_json(&self.raw);
    }

    pub fn encode_bin(self: &Self, w: &mut wire::BinWriter) {
        w.write_str(&self.raw);
    }
}

extend RawJson as wire::Decode {
    pub fn decode_json(r: &mut wire::JsonReader) Result<RawJson, wire::WireError> {
        r.skip_ws();
        let start = r.offset();
        r.skip_value()?;
        let end = r.offset();
        let src = r.source();
        let slice = unsafe str::from_raw(src.ptr() + start, end - start);
        return Ok(RawJson { raw: String::from_str(slice) });
    }

    pub fn decode_bin(r: &mut wire::BinReader) Result<RawJson, wire::WireError> {
        let s = r.read_string()?;
        return Ok(RawJson { raw: s });
    }
}
