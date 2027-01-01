// Comprehensive tests for `std::compress::zstd` and `std::compress::checksum::xxh64`.
// Covers official XXH64 vectors, RFC 8878 golden frames from `zstd` v1.6.0, levels 1..=19,
// raw and formatted dictionaries, skippable/concatenated frames, streaming I/O, parallel frames,
// and malformed/truncated/`DecodeLimits` error handling.
import std::compress as compress;
import std::compress::checksum as ck;
import std::compress::error as cerr;
import std::compress::zstd as zstd;
import std::mem::ptr;
import std::parallel::runtime as prt;

struct ChunkedWriter {
    buf: Vector<u8>,
    max_chunk: usize,
}

extend ChunkedWriter {
    fn new(max_chunk: usize) ChunkedWriter {
        return ChunkedWriter { buf: Vector::<u8>::new(), max_chunk: max_chunk };
    }
}

extend ChunkedWriter as Writer {
    pub fn write(self: &mut ChunkedWriter, bytes: []u8) Result<usize, IoError> {
        let take = if bytes.len() > self.max_chunk {
            self.max_chunk
        } else {
            bytes.len()
        };
        self.buf.extend_from_slice(bytes[0..take]);
        return Ok(take);
    }
}

const fn sbytes(s: str) []u8 {
    return unsafe Slice::<u8> { ptr: s.ptr(), len: s.len() };
}

struct ChunkedReader {
    data: Vector<u8>,
    pos: usize,
    max_chunk: usize,
}

extend ChunkedReader {
    const fn new(data: Vector<u8>, max_chunk: usize) ChunkedReader {
        return ChunkedReader { data: data, pos: 0, max_chunk: max_chunk };
    }
}

extend ChunkedReader as Reader {
    pub fn read(self: &mut ChunkedReader, buf: []mut u8) Result<usize, IoError> {
        let rem = self.data.len().wrapping_sub(self.pos);
        if rem == 0 {
            return Ok(0);
        }
        let mut take = if buf.len() < rem {
            buf.len()
        } else {
            rem
        };
        if take > self.max_chunk {
            take = self.max_chunk;
        }
        unsafe ptr::copy_nonoverlapping(self.data.as_ptr() + self.pos, buf.as_mut_ptr(), take);
        self.pos = self.pos.wrapping_add(take);
        return Ok(take);
    }
}

fn make_mixed_data(len: usize) Vector<u8> {
    let mut out = Vector::<u8>::with_capacity(len);
    let pat = "the quick brown fox jumps over the lazy dog 0123456789! {\"id\":42,\"ok\":true}\n";
    let mut state: u64 = 0x9E3779B97F4A7C15;
    let mut i: usize = 0;
    while i < len {
        let mode = i / 1024 % 4;
        if mode == 0 {
            out.push(pat.byte_at(i % pat.len()));
        } else if mode == 1 {
            out.push(b'A' + (i / 64 % 4) as u8);
        } else if mode == 2 {
            // Structured repeating records with changing numbers.
            let c = pat.byte_at((i + i / 128 * 7) % pat.len());
            out.push(c);
        } else {
            // Pseudo-random incompressible segment.
            state = state.wrapping_mul(6364136223846793005u64).wrapping_add(1442695040888963407u64);
            out.push((state >> 32) as u8);
        }
        i = i.wrapping_add(1);
    }
    return out;
}

@test
fn xxh64_rfc_and_sanity_vectors() {
    let empty: [u8; 0] = [];
    assert_eq(ck::xxh64(0, &empty[0..0]), 0xEF46DB3751D8E999u64);
    let hello = sbytes("Hello, Zstandard!");
    assert_eq(ck::xxh64(0, hello), 0xA1379237BFE4E5ACu64);

    // Official xxHash sanity buffer vectors.
    let mut sanity: [u8; 256] = [0; 256];
    let mut bg: u64 = 2654435761u64;
    for i in 0..256usize {
        sanity[i] = (bg >> 24) as u8;
        bg = bg.wrapping_mul(bg);
    }
    assert_eq(ck::xxh64(0, &sanity[0..1]), 0x4FCE394CC88952D8u64);
    assert_eq(ck::xxh64(0, &sanity[0..14]), 0xCFFA8DB881BC3A3Du64);
    assert_eq(ck::xxh64(0, &sanity[0..222]), 0x9DD507880DEBB03Du64);
    assert_eq(ck::xxh64(2654435761u64, &sanity[0..222]), 0xDC515172B8EE0600u64);
}

@test
fn xxh64_streaming_chunk_splits() {
    // Streaming `Xxh64` must agree across arbitrary chunk sizes spanning > 3 32-byte stripes.
    let mut big: [u8; 97] = [0; 97];
    for i in 0..97usize {
        big[i] = (i.wrapping_mul(37).wrapping_add(13) & 0xFF) as u8;
    }
    let want = ck::xxh64(0x123456789ABCDEF0u64, &big[0..97]);
    let steps: [usize; 4] = [7, 31, 32, 65];
    for si in 0..4usize {
        let step = steps[si];
        let mut st = ck::Xxh64::new(0x123456789ABCDEF0u64);
        let mut pos: usize = 0;
        while pos < 97 {
            let end = if pos + step > 97 {
                97
            } else {
                pos + step
            };
            st.update(&big[pos..end]);
            pos = end;
        }
        assert_eq(st.digest(), want);
    }
}

@test
fn zstd_parse_frame_header_fcs_and_dict_widths() {
    // 1-byte dict ID + 4-byte FCS (`fhd = 0xA1`: fcs_flag=2, single_segment=1, did_flag=1).
    let v_d1_f4: [u8; 10] = [0x28, 0xB5, 0x2F, 0xFD, 0xA1, 0x7F, 0x00, 0x10, 0x00, 0x00];
    let h1 = zstd::parse_frame_header(&v_d1_f4[0..10]).unwrap();
    assert(h1.single_segment, "single segment");
    assert_eq(h1.dict_id.unwrap(), 0x7Fu32);
    assert_eq(h1.content_size.unwrap(), 4096u64);
    assert_eq(h1.window_size, 4096u64);
    assert_eq(h1.header_size, 10usize);

    // 2-byte dict ID + 8-byte FCS (`fhd = 0xE2`: fcs_flag=3, single_segment=1, did_flag=2).
    let v_d2_f8: [u8; 15] = [0x28, 0xB5, 0x2F, 0xFD, 0xE2, 0x34, 0x12, 0x01, 0x02, 0x03, 0x04, 0x00, 0x00, 0x00, 0x00];
    let h2 = zstd::parse_frame_header(&v_d2_f8[0..15]).unwrap();
    assert_eq(h2.dict_id.unwrap(), 0x1234u32);
    assert_eq(h2.content_size.unwrap(), 0x04030201u64);
    assert_eq(h2.header_size, 15usize);
}

@test
fn zstd_parse_frame_header_valid_and_errors() {
    // Single-segment empty frame with 1-byte FCS = 0 and content checksum.
    let v_empty: [u8; 13] = [0x28, 0xB5, 0x2F, 0xFD, 0x24, 0x00, 0x01, 0x00, 0x00, 0x99, 0xE9, 0xD8, 0x51];
    let h0 = zstd::parse_frame_header(&v_empty[0..13]).unwrap();
    assert(h0.single_segment, "single segment");
    assert(h0.content_checksum, "checksum flag");
    assert_eq(h0.content_size.unwrap(), 0u64);
    assert_eq(h0.header_size, 6usize);

    // Multi-segment frame with Window_Descriptor (`0x58` -> 11 + 10 = 21 => 2 MiB) and checksum.
    let v_hello: [u8; 10] = [0x28, 0xB5, 0x2F, 0xFD, 0x04, 0x58, 0x89, 0x00, 0x00, 0x48];
    let h1 = zstd::parse_frame_header(&v_hello[0..10]).unwrap();
    assert(!h1.single_segment, "window descriptor present");
    assert(h1.content_checksum, "checksum flag");
    assert_eq(h1.window_size, 2u64 * 1024 * 1024);
    assert_eq(h1.header_size, 6usize);

    // 4-byte dict ID + 2-byte FCS (`fhd = 0x43`: fcs_flag=1, did_flag=3) + Window_Descriptor.
    let v_dict_fcs: [u8; 12] = [0x28, 0xB5, 0x2F, 0xFD, 0x43, 0x00, 0x4D, 0xC6, 0x01, 0x02, 0x10, 0x00];
    let h2 = zstd::parse_frame_header(&v_dict_fcs[0..12]).unwrap();
    assert_eq(h2.dict_id.unwrap(), 0x0201C64Du32);
    assert_eq(h2.content_size.unwrap(), 272u64);
    assert_eq(h2.header_size, 12usize);

    // Bad magic, reserved bit (`0x08`), truncated header, and window_log > 30 must fail.
    let bad_magic: [u8; 8] = [0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07];
    assert_eq(zstd::parse_frame_header(&bad_magic[0..8]).unwrap_err().kind, cerr::CompressErrorKind::InvalidHeader);

    let bad_fhd: [u8; 8] = [0x28, 0xB5, 0x2F, 0xFD, 0x08, 0x00, 0x01, 0x00];
    assert_eq(zstd::parse_frame_header(&bad_fhd[0..8]).unwrap_err().kind, cerr::CompressErrorKind::InvalidHeader);

    let short_hdr: [u8; 4] = [0x28, 0xB5, 0x2F, 0xFD];
    assert_eq(zstd::parse_frame_header(&short_hdr[0..4]).unwrap_err().kind, cerr::CompressErrorKind::UnexpectedEof);

    let huge_win: [u8; 6] = [0x28, 0xB5, 0x2F, 0xFD, 0x00, 0xF8];
    assert_eq(zstd::parse_frame_header(&huge_win[0..6]).unwrap_err().kind, cerr::CompressErrorKind::UnsupportedFeature);
}

@test
fn zstd_options_and_xxh64_edge_cases() {
    let d = zstd::ZstdOptions::default_options();
    assert_eq(d.level, 3u32);
    assert(!d.checksum, "default checksum false");
    assert(d.write_content_size, "default write_content_size true");
    assert_eq(d.window_log, 0u32);

    let hi = zstd::ZstdOptions::with_level(19);
    assert_eq(hi.level, 19u32);

    // `Xxh64` empty update, seed sensitivity, and reset.
    let mut h = ck::Xxh64::new(42);
    let empty: [u8; 0] = [];
    h.update(&empty[0..0]);
    let d_empty = h.digest();
    assert_eq(d_empty, ck::xxh64(42, &empty[0..0]));
    assert(d_empty != ck::xxh64(0, &empty[0..0]), "seed must affect empty digest");
    let msg = sbytes("zstd-seed-check-0123456789abcdef0123456789abcdef");
    h.update(msg);
    assert_eq(h.digest(), ck::xxh64(42, msg));
    let mut h0 = ck::Xxh64::new(0);
    h0.update(msg);
    assert_eq(h0.digest(), ck::xxh64(0, msg));
    assert(h0.digest() != h.digest(), "seed must affect non-empty digest");
}

@test
fn zstd_golden_rfc8878_vectors() {
    // Vectors generated by reference `zstd` v1.6.0.
    let v_empty: [u8; 13] = [0x28, 0xB5, 0x2F, 0xFD, 0x24, 0x00, 0x01, 0x00, 0x00, 0x99, 0xE9, 0xD8, 0x51];
    let d0 = zstd::decompress(&v_empty[0..13]).unwrap();
    assert_eq(d0.len(), 0usize);

    let v_hello: [u8; 30] = [
        0x28,
        0xB5,
        0x2F,
        0xFD,
        0x04,
        0x58,
        0x89,
        0x00,
        0x00,
        0x48,
        0x65,
        0x6C,
        0x6C,
        0x6F,
        0x2C,
        0x20,
        0x5A,
        0x73,
        0x74,
        0x61,
        0x6E,
        0x64,
        0x61,
        0x72,
        0x64,
        0x21,
        0xAC,
        0xE5,
        0xE4,
        0xBF,
    ];
    let d1 = zstd::decompress(&v_hello[0..30]).unwrap();
    assert(d1.as_slice() == sbytes("Hello, Zstandard!"), "hello vector");

    let v_rle: [u8; 21] = [
        0x28,
        0xB5,
        0x2F,
        0xFD,
        0x04,
        0x58,
        0x45,
        0x00,
        0x00,
        0x10,
        0x41,
        0x41,
        0x01,
        0x00,
        0x3F,
        0x01,
        0x2C,
        0xD3,
        0x72,
        0x47,
        0x5E,
    ];
    let d2 = zstd::decompress(&v_rle[0..21]).unwrap();
    assert_eq(d2.len(), 100usize);
    for i in 0..100usize {
        assert_eq(d2[i], b'A');
    }

    let v_rep: [u8; 28] = [
        0x28,
        0xB5,
        0x2F,
        0xFD,
        0x04,
        0x58,
        0x7D,
        0x00,
        0x00,
        0x40,
        0x61,
        0x62,
        0x63,
        0x64,
        0x31,
        0x32,
        0x33,
        0x34,
        0x01,
        0x00,
        0xF5,
        0x51,
        0x85,
        0x0B,
        0xC0,
        0x5A,
        0x3F,
        0x49,
    ];
    let d3 = zstd::decompress(&v_rep[0..28]).unwrap();
    assert_eq(d3.len(), 256usize);
    for i in 0..32usize {
        assert(d3.as_slice()[i * 8..i * 8 + 8] == sbytes("abcd1234"), "rep pattern");
    }

    let v_text: [u8; 68] = [
        0x28,
        0xB5,
        0x2F,
        0xFD,
        0x04,
        0x58,
        0xBD,
        0x01,
        0x00,
        0xC4,
        0x02,
        0x74,
        0x68,
        0x65,
        0x20,
        0x71,
        0x75,
        0x69,
        0x63,
        0x6B,
        0x20,
        0x62,
        0x72,
        0x6F,
        0x77,
        0x6E,
        0x20,
        0x66,
        0x6F,
        0x78,
        0x20,
        0x6A,
        0x75,
        0x6D,
        0x70,
        0x73,
        0x20,
        0x6F,
        0x76,
        0x65,
        0x72,
        0x20,
        0x74,
        0x68,
        0x65,
        0x20,
        0x6C,
        0x61,
        0x7A,
        0x79,
        0x20,
        0x64,
        0x6F,
        0x67,
        0x2E,
        0x02,
        0x00,
        0x9C,
        0xA0,
        0x2A,
        0xC0,
        0x68,
        0x67,
        0x19,
        0x2F,
        0x2A,
        0xD0,
        0x35,
    ];
    let d4 = zstd::decompress(&v_text[0..68]).unwrap();
    let line = sbytes("the quick brown fox jumps over the lazy dog. ");
    assert_eq(d4.len(), line.len() * 16);
    for i in 0..16usize {
        assert(d4.as_slice()[i * line.len()..(i + 1) * line.len()] == line, "text repeat");
    }
}

@test
fn zstd_roundtrip_all_levels_and_edge_cases() {
    let empty: [u8; 0] = [];
    let ce = compress::zstd_compress(&empty[0..0]);
    let de = compress::zstd_decompress(&ce).unwrap();
    assert_eq(de.len(), 0usize);

    // RLE block (single byte repeated 5000 times).
    let mut rle = Vector::<u8>::new();
    for _ in 0..5000usize {
        rle.push(0x5A);
    }
    let cr = zstd::compress(&rle);
    assert(cr.len() < 32, "RLE block should compress tightly");
    let dr = zstd::decompress(&cr).unwrap();
    assert(dr.as_slice() == rle.as_slice(), "RLE roundtrip");

    // Multi-block mixed corpus (> 256 KiB so multiple 128 KiB blocks exercise Repeat_Mode!).
    let big = make_mixed_data(280 * 1024);
    let levels: [u32; 7] = [1, 2, 3, 6, 9, 13, 19];
    let mut comp = zstd::ZstdCompressor::new();
    let mut dec = zstd::ZstdDecompressor::new();
    let mut cbuf = Vector::<u8>::new();
    let mut dbuf = Vector::<u8>::new();

    for li in 0..7usize {
        let lv = levels[li];
        // Test full 280 KiB on fast/lazy levels, 24 KiB on optimal DP levels to keep unit tests fast.
        let slice: []u8 = if lv >= 13 {
            &big[0..24 * 1024]
        } else {
            &big[0..big.len()]
        };
        let opts = zstd::ZstdOptions {
            level: lv,
            checksum: (li & 1) == 0,
            write_content_size: li % 3 != 0,
            window_log: 0,
        };
        cbuf.clear();
        let _ = comp.compress_into(slice, opts, None, &mut cbuf);
        assert(cbuf.len() < slice.len(), "mixed data should compress");
        dbuf.clear();
        let n = dec.decompress_into(&cbuf, None, cerr::DecodeLimits::default_limits(), &mut dbuf).unwrap();
        assert_eq(n, slice.len());
        assert(dbuf.as_slice() == slice, "level roundtrip mismatch");
    }
}

@test
fn zstd_skippable_concatenated_and_dict() {
    let a = sbytes("First Zstd frame payload with repeated text repeated text repeated text!");
    let b = sbytes("Second Zstd frame payload following a skippable frame!");
    let mut stream = Vector::<u8>::new();
    let ca = zstd::compress(a);
    stream.extend_from_slice(&ca);
    // Insert a valid RFC 8878 skippable frame (`0x184D2A53`, length = 5).
    stream.push(0x53);
    stream.push(0x2A);
    stream.push(0x4D);
    stream.push(0x18);
    stream.push(5);
    stream.push(0);
    stream.push(0);
    stream.push(0);
    stream.extend_from_slice(sbytes("SKIP!"));
    let cb = zstd::compress(b);
    stream.extend_from_slice(&cb);

    let out = zstd::decompress(&stream).unwrap();
    let mut expect = Vector::<u8>::new();
    expect.extend_from_slice(a);
    expect.extend_from_slice(b);
    assert(out.as_slice() == expect.as_slice(), "concat + skippable");

    // Raw content dictionary roundtrip.
    let dict_raw = sbytes("service:checkout-api region:eu-west-1 status:200 items:[sku-1,sku-2,sku-3]");
    let dict = zstd::ZstdDict::parse(dict_raw).unwrap();
    let sample = sbytes("service:checkout-api region:eu-west-1 status:200 items:[sku-1,sku-2,sku-3] user=99");
    let cdict = zstd::compress_with_dict(sample, &dict, zstd::ZstdOptions::with_level(3));
    let cplain = zstd::compress_level(sample, 3);
    assert(cdict.len() < cplain.len(), "dictionary should shrink sample");
    let dec_dict = zstd::decompress_with_dict(&cdict, &dict, cerr::DecodeLimits::default_limits()).unwrap();
    assert(dec_dict.as_slice() == sample, "dict roundtrip");
}

@test
fn zstd_streaming_and_parallel_and_errors() {
    let data = make_mixed_data(320 * 1024);

    // Parallel frame compression decodes bit-identically with serial decompressor.
    let par = zstd::compress_parallel(
        &data,
        zstd::ZstdOptions { level: 1, checksum: true, write_content_size: true, window_log: 0 },
        4,
    );
    let par_dec = zstd::decompress(&par).unwrap();
    assert(par_dec.as_slice() == data.as_slice(), "parallel roundtrip");
    prt::shutdown();

    // Streaming `ZstdEncoder` + `ZstdDecoder` with odd chunk sizes.
    let small: []u8 = &data[0..20000];
    let mut enc = zstd::ZstdEncoder::<ChunkedWriter>::new(ChunkedWriter::new(137));
    let mut off: usize = 0;
    while off < small.len() {
        let end = if off + 333 > small.len() {
            small.len()
        } else {
            off + 333
        };
        let w = enc.write(small[off..end]).unwrap();
        assert_eq(w, end - off);
        off = end;
    }
    let sink = enc.finish().unwrap();
    let mut encoded_copy = Vector::<u8>::new();
    encoded_copy.extend_from_slice(&sink.buf);
    let mut dec = zstd::ZstdDecoder::<ChunkedReader>::new(ChunkedReader::new(encoded_copy, 113));
    let mut got = Vector::<u8>::new();
    let mut tmp: [u8; 251] = [0; 251];
    loop {
        let r = dec.read(&mut tmp[0..251]).unwrap();
        if r == 0 {
            break;
        }
        got.extend_from_slice(&tmp[0..r]);
    }
    assert(got.as_slice() == small, "streaming roundtrip");

    // Error checks: bad magic, checksum corruption, DecodeLimits exceeded, truncated frame.
    let bad_magic: [u8; 8] = [0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07];
    assert_eq(zstd::decompress(&bad_magic[0..8]).unwrap_err().kind, cerr::CompressErrorKind::InvalidHeader);

    let mut with_ck = zstd::compress_with_options(
        small,
        zstd::ZstdOptions { level: 3, checksum: true, write_content_size: true, window_log: 0 },
    );
    let last_idx = with_ck.len() - 1;
    with_ck[last_idx] ^= 0xFF;
    assert_eq(zstd::decompress(&with_ck).unwrap_err().kind, cerr::CompressErrorKind::ChecksumMismatch);

    with_ck[last_idx] ^= 0xFF;
    let lim_err = zstd::decompress_with_limits(&with_ck, cerr::DecodeLimits::with_max_output(1000)).unwrap_err();
    assert_eq(lim_err.kind, cerr::CompressErrorKind::OutputLimitExceeded);

    let trunc_err = zstd::decompress(&with_ck[0..with_ck.len() - 10]).unwrap_err();
    assert(
        trunc_err.kind == cerr::CompressErrorKind::UnexpectedEof || trunc_err.kind == cerr::CompressErrorKind::CorruptData,
        "truncated frame must fail",
    );
}

@test
fn zstd_formatted_trained_dict_roundtrip() {
    // Real RFC 8878 formatted dictionary (`0xEC30A437`) generated by `zstd --train --maxdict=320`.
    let dict_bytes: [u8; 320] = [
        0x37,
        0xA4,
        0x30,
        0xEC,
        0x4D,
        0xC6,
        0x01,
        0x02,
        0x27,
        0x10,
        0xB8,
        0x6C,
        0x38,
        0xFC,
        0xFF,
        0xFF,
        0xFF,
        0xFF,
        0xFF,
        0xFF,
        0xFF,
        0xFF,
        0xFF,
        0xFF,
        0x7F,
        0x63,
        0xD7,
        0x44,
        0x4A,
        0x29,
        0x53,
        0x92,
        0xA9,
        0x85,
        0xC2,
        0x2E,
        0x0F,
        0xBB,
        0x3C,
        0xEC,
        0xF2,
        0xB0,
        0xCB,
        0xC3,
        0x2E,
        0x0F,
        0xDB,
        0x0F,
        0x23,
        0x22,
        0x10,
        0x08,
        0x04,
        0x66,
        0x4D,
        0x37,
        0x25,
        0x49,
        0xD2,
        0x01,
        0x34,
        0x60,
        0xC0,
        0x80,
        0x01,
        0x0B,
        0x1A,
        0x03,
        0x1A,
        0x0A,
        0x03,
        0x03,
        0x03,
        0x03,
        0x40,
        0x1A,
        0x05,
        0x03,
        0x03,
        0x03,
        0x03,
        0x03,
        0x03,
        0x03,
        0x23,
        0x06,
        0x05,
        0x21,
        0x93,
        0x02,
        0x50,
        0x65,
        0x30,
        0x18,
        0x0C,
        0x43,
        0x51,
        0x0C,
        0xC3,
        0x30,
        0x4C,
        0xED,
        0x99,
        0x99,
        0x6D,
        0x1B,
        0xB4,
        0x11,
        0xEB,
        0x27,
        0x0D,
        0xC3,
        0x30,
        0xC6,
        0x18,
        0x63,
        0x8C,
        0x31,
        0xC6,
        0x18,
        0x63,
        0x8C,
        0x31,
        0x33,
        0x33,
        0x33,
        0xB3,
        0x6D,
        0x03,
        0x01,
        0x00,
        0x00,
        0x00,
        0x04,
        0x00,
        0x00,
        0x00,
        0x08,
        0x00,
        0x00,
        0x00,
        0x74,
        0x68,
        0x22,
        0x2C,
        0x22,
        0x65,
        0x6E,
        0x76,
        0x22,
        0x3A,
        0x22,
        0x70,
        0x72,
        0x6F,
        0x64,
        0x22,
        0x2C,
        0x22,
        0x69,
        0x64,
        0x61,
        0x75,
        0x74,
        0x68,
        0x22,
        0x2C,
        0x22,
        0x65,
        0x6E,
        0x76,
        0x22,
        0x3A,
        0x22,
        0x70,
        0x72,
        0x6F,
        0x64,
        0x22,
        0x2C,
        0x22,
        0x69,
        0x64,
        0x22,
        0x3A,
        0x32,
        0x33,
        0x2C,
        0x22,
        0x6F,
        0x6B,
        0x22,
        0x3A,
        0x74,
        0x72,
        0x75,
        0x65,
        0x2C,
        0x22,
        0x6D,
        0x73,
        0x22,
        0x3A,
        0x36,
        0x39,
        0x2E,
        0x35,
        0x7D,
        0x0A,
        0x7B,
        0x22,
        0x75,
        0x74,
        0x68,
        0x22,
        0x2C,
        0x22,
        0x65,
        0x6E,
        0x76,
        0x22,
        0x3A,
        0x22,
        0x70,
        0x72,
        0x6F,
        0x64,
        0x22,
        0x2C,
        0x22,
        0x69,
        0x64,
        0x22,
        0x3A,
        0x31,
        0x30,
        0x2C,
        0x22,
        0x6F,
        0x6B,
        0x22,
        0x3A,
        0x74,
        0x72,
        0x75,
        0x65,
        0x2C,
        0x22,
        0x6D,
        0x73,
        0x22,
        0x3A,
        0x33,
        0x30,
        0x2E,
        0x35,
        0x7D,
        0x0A,
        0x7B,
        0x22,
        0x73,
        0x74,
        0x68,
        0x22,
        0x2C,
        0x22,
        0x65,
        0x6E,
        0x76,
        0x22,
        0x3A,
        0x22,
        0x70,
        0x72,
        0x6F,
        0x64,
        0x22,
        0x2C,
        0x22,
        0x69,
        0x64,
        0x22,
        0x3A,
        0x35,
        0x31,
        0x2C,
        0x22,
        0x6F,
        0x6B,
        0x22,
        0x3A,
        0x74,
        0x72,
        0x75,
        0x65,
        0x2C,
        0x22,
        0x6D,
        0x73,
        0x22,
        0x3A,
        0x31,
        0x35,
        0x33,
        0x2E,
        0x35,
        0x7D,
        0x0A,
        0x7B,
        0x22,
        0x73,
        0x75,
        0x74,
        0x68,
        0x22,
        0x2C,
        0x22,
        0x65,
        0x6E,
        0x76,
    ];
    // Frame produced by `zstd -3 -D dict` for `want_probe`.
    let cli_comp: [u8; 53] = [
        0x28,
        0xB5,
        0x2F,
        0xFD,
        0x07,
        0x58,
        0x4D,
        0xC6,
        0x01,
        0x02,
        0x25,
        0x01,
        0x00,
        0xA0,
        0x7B,
        0x22,
        0x73,
        0x76,
        0x63,
        0x22,
        0x3A,
        0x22,
        0x39,
        0x39,
        0x32,
        0x39,
        0x37,
        0x31,
        0x30,
        0x30,
        0x2E,
        0x35,
        0x7D,
        0x0A,
        0x05,
        0xFC,
        0xB3,
        0xCD,
        0xCD,
        0x49,
        0x07,
        0x8C,
        0x9E,
        0x55,
        0x15,
        0x16,
        0x16,
        0xAC,
        0x01,
        0xAB,
        0xC4,
        0x14,
        0xA8,
    ];
    let want_probe = sbytes(
        "{\"svc\":\"auth\",\"env\":\"prod\",\"id\":99,\"ok\":true,\"ms\":297.5}\n{\"svc\":\"auth\",\"env\":\"prod\",\"id\":100,\"ok\":true,\"ms\":300.5}\n",
    );
    let dict = zstd::ZstdDict::parse(&dict_bytes[0..320]).unwrap();
    assert_eq(dict.id(), 0x0201C64Du32);

    let d_cli = zstd::decompress_with_dict(&cli_comp[0..53], &dict, cerr::DecodeLimits::default_limits()).unwrap();
    assert(d_cli.as_slice() == want_probe, "CLI formatted dict frame decode mismatch");

    let levels: [u32; 3] = [1, 3, 19];
    for li in 0..3usize {
        let c = zstd::compress_with_dict(want_probe, &dict, zstd::ZstdOptions::with_level(levels[li]));
        assert(c.len() < want_probe.len(), "formatted dict should compress probe");
        let d = zstd::decompress_with_dict(&c, &dict, cerr::DecodeLimits::default_limits()).unwrap();
        assert(d.as_slice() == want_probe, "Super-C formatted dict roundtrip mismatch");
    }
}

@test
fn zstd_medium_offset_overlap_regression() {
    // Regression for `16 <= offset < 64` with long overlapping matches (`ml > 64`).
    let periods: [usize; 10] = [16, 17, 19, 24, 31, 32, 33, 47, 48, 63];
    let levels: [u32; 5] = [1, 3, 6, 9, 19];
    let mut comp = zstd::ZstdCompressor::new();
    let mut dec = zstd::ZstdDecompressor::new();
    let mut cbuf = Vector::<u8>::new();
    let mut dbuf = Vector::<u8>::new();
    for pi in 0..10usize {
        let period = periods[pi];
        let mut pat = Vector::<u8>::new();
        for i in 0..320usize {
            let p = i % period;
            pat.push((33 + (p * 7 + pi * 13) % 90) as u8);
        }
        for li in 0..5usize {
            cbuf.clear();
            let _ = comp.compress_into(&pat, zstd::ZstdOptions::with_level(levels[li]), None, &mut cbuf);
            dbuf.clear();
            let n = dec.decompress_into(&cbuf, None, cerr::DecodeLimits::default_limits(), &mut dbuf).unwrap();
            assert_eq(n, pat.len());
            assert(dbuf.as_slice() == pat.as_slice(), "medium-offset overlap mismatch");
        }
    }
}
