// Direct-to-SoA JSON decoding and encoding for columnar SIMD analytics.
// Decodes JSON arrays (`[{...}, ...]`) and NDJSON streams directly into `std::collections::soa::SoA<T>`,
// storing every reflected struct field in its own 64-byte-aligned contiguous column slab without
// allocating an intermediate Array-of-Structures (`Vector<T>`).
import std::collections::soa as soa;
import std::json::stage1 as s1;
import std::mem::ptr;
import std::wire as wire;

/// Estimate row count from JSON byte length to pre-size `SoA<T>` slabs with minimal reallocations.
@always_inline
const fn estimate_soa_rows<T>(byte_len: usize) usize {
    let sz = sizeof(T);
    let est_per_row = if sz > 16 {
        sz + 24
    } else {
        24
    };
    let est = byte_len / est_per_row;
    return if est < 16 {
        16
    } else {
        est
    };
}

/// Decode a JSON array of `T` directly into a 64-byte-aligned `SoA<T>` column container
/// with pre-reserved capacity `cap`.
///
/// Errors: returns `WireError` on malformed JSON, type mismatch, or trailing tokens.
pub fn from_json_soa_with_capacity<T: wire::Decode>(src: str, cap: usize) Result<soa::SoA<T>, wire::WireError> {
    let mut r = wire::JsonReader::new(src);
    r.expect_byte(b'[')?;
    if r.peek() == Some(b']') {
        let _ = r.expect_byte(b']');
        r.expect_eof()?;
        return Ok(soa::SoA::<T>::new());
    }
    let mut out = if cap > 0 {
        soa::SoA::<T>::with_capacity(cap)
    } else {
        soa::SoA::<T>::new()
    };
    if wire::is_fast_prim_struct::<T>() {
        let p_in = src.ptr();
        let n_in = src.len();
        let max_struct_bytes = wire::fast_prim_struct_max_bytes::<T>();
        if likely(n_in >= max_struct_bytes) {
            let safe_end = n_in.wrapping_sub(max_struct_bytes);
            let mut pos = r.offset();
            if likely(pos <= safe_end && unsafe *(p_in + pos) == b'{') {
                let mut cur = pos.wrapping_add(1);
                loop {
                    let mut item_u = Uninit::<T> { none: 0 };
                    let (ok, end_cur) = unsafe wire::decode_fast_prim_fields_at(&mut item_u.value, p_in, cur);
                    if unlikely(!ok) {
                        break;
                    }
                    let tail = unsafe ptr::read_unaligned::<u32>(p_in + end_cur);
                    if likely((tail & 0x00FF_FFFFu32) == 0x007B_2C7Du32) {
                        out.push(unsafe item_u.value);
                        pos = end_cur.wrapping_add(2);
                        if likely(pos <= safe_end) {
                            cur = end_cur.wrapping_add(3);
                            continue;
                        }
                        break;
                    }
                    if unlikely(tail as u8 != b'}') {
                        break;
                    }
                    out.push(unsafe item_u.value);
                    let after_brace = end_cur.wrapping_add(1);
                    let sep = (tail >> 8u32) as u8;
                    if sep == b']' {
                        r.set_offset(after_brace.wrapping_add(1));
                        r.expect_eof()?;
                        return Ok(out);
                    }
                    r.set_offset(after_brace);
                    let sep2 = r.consume_array_sep();
                    if likely(sep2 == 1u8) {
                        pos = r.offset();
                        if likely(pos <= safe_end && unsafe *(p_in + pos) == b'{') {
                            cur = pos.wrapping_add(1);
                            continue;
                        }
                        break;
                    }
                    if sep2 == 2u8 {
                        r.expect_eof()?;
                        return Ok(out);
                    }
                    return Err(wire::WireError::new(wire::WireErrorKind::UnexpectedToken, r.offset()));
                }
            }
            r.set_offset(pos);
        }
    }
    loop {
        let item = T::decode_json(&mut r)?;
        out.push(item);
        let sep = r.consume_array_sep();
        if likely(sep == 1u8) {
            continue;
        }
        if sep == 2u8 {
            break;
        }
        return Err(wire::WireError::new(wire::WireErrorKind::UnexpectedToken, r.offset()));
    }
    r.expect_eof()?;
    return Ok(out);
}

/// Decode a JSON array of `T` (`[{...}, ...]`) directly into a `SoA<T>` column container.
///
/// Errors: returns `WireError` on malformed JSON, type mismatch, or trailing tokens.
pub fn from_json_soa<T: wire::Decode>(src: str) Result<soa::SoA<T>, wire::WireError> {
    let cap = estimate_soa_rows::<T>(src.len());
    return from_json_soa_with_capacity::<T>(src, cap);
}

/// Decode newline-delimited JSON (NDJSON) records of `T` directly into a `SoA<T>` column container.
/// Blank and whitespace-only lines are skipped.
///
/// Errors: returns `WireError` with the global byte offset in `src` on any malformed line.
pub fn from_ndjson_soa<T: wire::Decode>(src: str) Result<soa::SoA<T>, wire::WireError> {
    let p = src.ptr();
    let n = src.len();
    let mut out = soa::SoA::<T>::with_capacity(estimate_soa_rows::<T>(n));
    let mut i: usize = 0;
    while i < n {
        let line_start = i;
        while i < n && unsafe *(p + i) != b'\n' {
            i += 1;
        }
        let mut line_end = i;
        if i < n && unsafe *(p + i) == b'\n' {
            i += 1;
        }
        if line_end > line_start && unsafe *(p + line_end - 1) == b'\r' {
            line_end -= 1;
        }
        let first_non_ws = s1::skip_ws_fast(p, line_start, line_end);
        if first_non_ws >= line_end {
            continue;
        }
        let line = unsafe str::from_raw(p + first_non_ws, line_end - first_non_ws);
        switch wire::from_json::<T>(line) {
            Ok(item) => out.push(item),
            Err(e) => {
                return Err(wire::WireError::new(e.kind, first_non_ws + e.offset));
            },
        }
    }
    return Ok(out);
}

/// Serialize a `SoA<T>` column container into a compact JSON array `[{...}, ...]`.
pub fn to_json_soa<T: wire::Encode + Copy>(s: &soa::SoA<T>) String {
    let mut w = wire::JsonWriter::new();
    w.reserve(s.len() * (sizeof(T) * 2 + 24) + 2);
    w.write_byte(b'[');
    for i in 0..s.len() {
        if i > 0 {
            w.write_byte(b',');
        }
        let row = s.get(i);
        row.encode_json(&mut w);
    }
    w.write_byte(b']');
    return w.into_string();
}
