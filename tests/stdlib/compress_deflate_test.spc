// Comprehensive tests for std::compress::deflate (RFC 1951), std::compress::zlib (RFC 1950),
// and std::compress::gzip (RFC 1952): levels 0..=12, reusable codecs, streaming adapters,
// multi-member and parallel gzip, golden external interop vectors, and adversarial inputs.
import std::compress::deflate as deflate;
import std::compress::error as cerr;
import std::compress::gzip as gzip;
import std::compress::zlib as zlib;
import std::mem::ptr;
import std::parallel::data as pdata;
import std::parallel::runtime as prt;

const GOLDEN_ZLIB_HELLO: [u8; 51] = [
    0x78,
    0x9C,
    0xF3,
    0x48,
    0xCD,
    0xC9,
    0xC9,
    0xD7,
    0x51,
    0x08,
    0x2E,
    0x2D,
    0x48,
    0x2D,
    0xD2,
    0x75,
    0x56,
    0x70,
    0x71,
    0x75,
    0xF3,
    0x71,
    0x0C,
    0x71,
    0xD5,
    0xAF,
    0xCA,
    0xC9,
    0x4C,
    0xD2,
    0x4F,
    0xAF,
    0xCA,
    0x2C,
    0x50,
    0x28,
    0xCF,
    0x2F,
    0xCA,
    0x49,
    0x51,
    0x54,
    0xF0,
    0x18,
    0x26,
    0xEA,
    0x00,
    0x1E,
    0xEF,
    0x4E,
    0xE5,
];

const GOLDEN_ZLIB_STORED: [u8; 37] = [
    0x78,
    0x01,
    0x01,
    0x1A,
    0x00,
    0xE5,
    0xFF,
    0x73,
    0x74,
    0x6F,
    0x72,
    0x65,
    0x64,
    0x20,
    0x62,
    0x6C,
    0x6F,
    0x63,
    0x6B,
    0x20,
    0x70,
    0x61,
    0x79,
    0x6C,
    0x6F,
    0x61,
    0x64,
    0x20,
    0x31,
    0x32,
    0x33,
    0x34,
    0x35,
    0x84,
    0x9B,
    0x08,
    0xE6,
];

const GOLDEN_ZLIB_EMPTY: [u8; 8] = [0x78, 0x9C, 0x03, 0x00, 0x00, 0x00, 0x00, 0x01];

const GOLDEN_GZIP_ALL_FLAGS: [u8; 99] = [
    0x1F,
    0x8B,
    0x08,
    0x1F,
    0x00,
    0xF1,
    0x53,
    0x65,
    0x02,
    0x03,
    0x06,
    0x00,
    0x41,
    0x42,
    0x02,
    0x00,
    0x68,
    0x69,
    0x68,
    0x65,
    0x6C,
    0x6C,
    0x6F,
    0x2E,
    0x74,
    0x78,
    0x74,
    0x00,
    0x74,
    0x65,
    0x73,
    0x74,
    0x20,
    0x63,
    0x6F,
    0x6D,
    0x6D,
    0x65,
    0x6E,
    0x74,
    0x00,
    0xC2,
    0x21,
    0x0B,
    0x2E,
    0x2D,
    0x48,
    0x2D,
    0xD2,
    0x75,
    0x56,
    0x48,
    0xAF,
    0xCA,
    0x2C,
    0x50,
    0xC8,
    0x48,
    0x4D,
    0x4C,
    0x49,
    0x2D,
    0x52,
    0x48,
    0xCB,
    0x49,
    0x4C,
    0x2F,
    0x56,
    0xC8,
    0xCC,
    0x2B,
    0x49,
    0x2D,
    0xCA,
    0x2F,
    0x50,
    0x28,
    0x48,
    0xAC,
    0xCC,
    0xC9,
    0x4F,
    0x4C,
    0x51,
    0x54,
    0x08,
    0x1E,
    0x68,
    0xA5,
    0x00,
    0xC1,
    0x68,
    0x1F,
    0x91,
    0xAC,
    0x00,
    0x00,
    0x00,
];

const GOLDEN_GZIP_MULTI: [u8; 87] = [
    0x1F,
    0x8B,
    0x08,
    0x00,
    0x00,
    0x00,
    0x00,
    0x00,
    0x00,
    0xFF,
    0xCB,
    0x4D,
    0xCD,
    0x4D,
    0x4A,
    0x2D,
    0x52,
    0xC8,
    0xCF,
    0x4B,
    0x55,
    0x54,
    0x00,
    0x00,
    0xB6,
    0x81,
    0x01,
    0x67,
    0x0C,
    0x00,
    0x00,
    0x00,
    0x1F,
    0x8B,
    0x08,
    0x00,
    0x00,
    0x00,
    0x00,
    0x00,
    0x02,
    0xFF,
    0xCB,
    0x4D,
    0xCD,
    0x4D,
    0x4A,
    0x2D,
    0x52,
    0x28,
    0x29,
    0xCF,
    0x57,
    0x54,
    0xC8,
    0x25,
    0x91,
    0x0D,
    0x00,
    0xD2,
    0x19,
    0xEB,
    0xB9,
    0x3C,
    0x00,
    0x00,
    0x00,
    0x1F,
    0x8B,
    0x08,
    0x00,
    0x00,
    0x00,
    0x00,
    0x00,
    0x04,
    0xFF,
    0x03,
    0x00,
    0x00,
    0x00,
    0x00,
    0x00,
    0x00,
    0x00,
    0x00,
    0x00,
];

const GOLDEN_RAW_SKEW: [u8; 127] = [
    0x95,
    0xC1,
    0x87,
    0x02,
    0x81,
    0x50,
    0x14,
    0x00,
    0x50,
    0x51,
    0xB2,
    0x85,
    0x9E,
    0x9D,
    0xEC,
    0xD5,
    0x30,
    0x93,
    0x22,
    0xFE,
    0xFF,
    0xAF,
    0xEC,
    0x34,
    0xDE,
    0xB8,
    0x9D,
    0x93,
    0xE2,
    0xD2,
    0x19,
    0x5E,
    0xC8,
    0x8A,
    0xB9,
    0x7C,
    0xA1,
    0x58,
    0x2A,
    0x57,
    0xAA,
    0x52,
    0xAD,
    0xDE,
    0x90,
    0x65,
    0x84,
    0x50,
    0xF3,
    0xA9,
    0xF5,
    0xD2,
    0x7E,
    0xEB,
    0x7C,
    0x74,
    0xBF,
    0x7A,
    0x3F,
    0x7D,
    0x9F,
    0xF2,
    0x37,
    0x08,
    0x50,
    0x83,
    0x86,
    0x21,
    0xA3,
    0xB0,
    0x71,
    0xC4,
    0x24,
    0x6A,
    0x1A,
    0x33,
    0x8B,
    0x9B,
    0x63,
    0x2C,
    0x70,
    0x96,
    0x58,
    0x2B,
    0xBC,
    0x35,
    0x81,
    0x46,
    0xA2,
    0x13,
    0x19,
    0x64,
    0x26,
    0xC5,
    0x86,
    0x66,
    0x4B,
    0xB5,
    0xA3,
    0xDB,
    0x33,
    0x1C,
    0x58,
    0x8E,
    0x4C,
    0x16,
    0xDB,
    0x09,
    0xC0,
    0x86,
    0x38,
    0x83,
    0x38,
    0x30,
    0x2E,
    0xD0,
    0x05,
    0xEA,
    0x0A,
    0xE6,
    0xC1,
    0xDD,
    0x12,
    0xB8,
    0x27,
    0xF1,
    0x00,
];

const GOLDEN_USR_BIN_GZIP: [u8; 321] = [
    0x1F,
    0x8B,
    0x08,
    0x00,
    0x00,
    0x00,
    0x00,
    0x00,
    0x00,
    0x03,
    0x4B,
    0xAF,
    0xCA,
    0x2C,
    0xD0,
    0x4D,
    0xCE,
    0xC9,
    0xD4,
    0xCD,
    0xCC,
    0x2B,
    0x49,
    0x2D,
    0xCA,
    0x2F,
    0xD0,
    0x2D,
    0x49,
    0x2D,
    0x2E,
    0xD1,
    0x4D,
    0x1F,
    0x15,
    0x1D,
    0x15,
    0x1D,
    0x15,
    0xA5,
    0x81,
    0x28,
    0x03,
    0x23,
    0x13,
    0x33,
    0x0B,
    0x2B,
    0x1B,
    0x3B,
    0x07,
    0x27,
    0x17,
    0x37,
    0x0F,
    0x2F,
    0x1F,
    0xBF,
    0x80,
    0xA0,
    0x90,
    0xB0,
    0x88,
    0xA8,
    0x98,
    0xB8,
    0x84,
    0xA4,
    0x94,
    0xB4,
    0x8C,
    0xAC,
    0x9C,
    0xBC,
    0x82,
    0xA2,
    0x92,
    0xB2,
    0x8A,
    0xAA,
    0x9A,
    0xBA,
    0x86,
    0xA6,
    0x96,
    0xB6,
    0x8E,
    0xAE,
    0x9E,
    0xBE,
    0x81,
    0xA1,
    0x91,
    0xB1,
    0x89,
    0xA9,
    0x99,
    0xB9,
    0x85,
    0xA5,
    0x95,
    0xB5,
    0x8D,
    0xAD,
    0x9D,
    0xBD,
    0x83,
    0xA3,
    0x93,
    0xB3,
    0x8B,
    0xAB,
    0x9B,
    0xBB,
    0x87,
    0xA7,
    0x97,
    0xB7,
    0x8F,
    0xAF,
    0x9F,
    0x7F,
    0x40,
    0x60,
    0x50,
    0x70,
    0x48,
    0x68,
    0x58,
    0x78,
    0x44,
    0x64,
    0x54,
    0x74,
    0x4C,
    0x6C,
    0x5C,
    0x7C,
    0x42,
    0x62,
    0x52,
    0x72,
    0x4A,
    0x6A,
    0x5A,
    0x7A,
    0x46,
    0x66,
    0x56,
    0x76,
    0x4E,
    0x6E,
    0x5E,
    0x7E,
    0x41,
    0x61,
    0x51,
    0x71,
    0x49,
    0x69,
    0x59,
    0x79,
    0x45,
    0x65,
    0x55,
    0x75,
    0x4D,
    0x6D,
    0x5D,
    0x7D,
    0x43,
    0x63,
    0x53,
    0x73,
    0x4B,
    0x6B,
    0x5B,
    0x7B,
    0x47,
    0x67,
    0x57,
    0x77,
    0x4F,
    0x6F,
    0x5F,
    0xFF,
    0x84,
    0x89,
    0x93,
    0x26,
    0x4F,
    0x99,
    0x3A,
    0x6D,
    0xFA,
    0x8C,
    0x99,
    0xB3,
    0x66,
    0xCF,
    0x99,
    0x3B,
    0x6F,
    0xFE,
    0x82,
    0x85,
    0x8B,
    0x16,
    0x2F,
    0x59,
    0xBA,
    0x6C,
    0xF9,
    0x8A,
    0x95,
    0xAB,
    0x56,
    0xAF,
    0x59,
    0xBB,
    0x6E,
    0xFD,
    0x86,
    0x8D,
    0x9B,
    0x36,
    0x6F,
    0xD9,
    0xBA,
    0x6D,
    0xFB,
    0x8E,
    0x9D,
    0xBB,
    0x76,
    0xEF,
    0xD9,
    0xBB,
    0x6F,
    0xFF,
    0x81,
    0x83,
    0x87,
    0x0E,
    0x1F,
    0x39,
    0x7A,
    0xEC,
    0xF8,
    0x89,
    0x93,
    0xA7,
    0x4E,
    0x9F,
    0x39,
    0x7B,
    0xEE,
    0xFC,
    0x85,
    0x8B,
    0x97,
    0x2E,
    0x5F,
    0xB9,
    0x7A,
    0xED,
    0xFA,
    0x8D,
    0x9B,
    0xB7,
    0x6E,
    0xDF,
    0xB9,
    0x7B,
    0xEF,
    0xFE,
    0x83,
    0x87,
    0x8F,
    0x1E,
    0x3F,
    0x79,
    0xFA,
    0xEC,
    0xF9,
    0x8B,
    0x97,
    0xAF,
    0x5E,
    0xBF,
    0x79,
    0xFB,
    0xEE,
    0xFD,
    0x87,
    0x8F,
    0x9F,
    0x3E,
    0x7F,
    0xF9,
    0xFA,
    0xED,
    0xFB,
    0x8F,
    0x9F,
    0xBF,
    0x7E,
    0xFF,
    0xF9,
    0xFB,
    0xEF,
    0x3F,
    0x00,
    0x85,
    0x6D,
    0xCD,
    0x4C,
    0x70,
    0x04,
    0x00,
    0x00,
];

const fn str_bytes(s: str) []u8 {
    return unsafe Slice::<u8> { ptr: s.ptr(), len: s.len() };
}

fn assert_bytes_eq(a: []u8, b: []u8) {
    assert_eq(a.len(), b.len());
    for i in 0..a.len() {
        assert_eq(a[i], b[i]);
    }
}

fn make_text_corpus(len: usize) Vector<u8> {
    let mut out = Vector::<u8>::with_capacity(len);
    let phrases: [str; 4] = [
        "{\"id\":12345,\"name\":\"super-c-deflate\",\"active\":true,\"tags\":[\"fast\",\"simd\",\"rfc1951\"]}\n",
        "The quick brown fox jumps over the lazy dog 0123456789! Compression ratios matter.\n",
        "fn inflate_fastloop(bitbuf: u64, bitsleft: u32) -> Result<usize, CompressError> {}\n",
        "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA_BBBBBBBBBBBBBBBB_1234123412341234_xyzxyzxyzxyz\n",
    ];
    let mut k: usize = 0;
    while out.len() < len {
        let p = str_bytes(phrases[k % 4]);
        let mut take = p.len();
        if out.len() + take > len {
            take = len - out.len();
        }
        out.extend_from_slice(p[0..take]);
        // Inject periodic pseudo-random variation to test dynamic Huffman & back-references.
        if out.len() + 4 <= len && k % 3 == 1 {
            out.push((k * 37 + 11 & 0x7F) as u8);
            out.push((k * 53 + 29 & 0x7F) as u8);
        }
        k += 1;
    }
    return out;
}

fn make_random_bytes(len: usize, seed: u32) Vector<u8> {
    let mut out = Vector::<u8>::with_capacity(len);
    let mut s = seed;
    for _ in 0..len {
        s = s.wrapping_mul(1664525).wrapping_add(1013904223);
        out.push((s >> 24) as u8);
    }
    return out;
}

// Chunked in-memory Writer/Reader adapters for testing streaming encoders & decoders.
struct ChunkedWriter {
    buf: Vector<u8>,
    max_chunk: usize,
}

extend ChunkedWriter as Writer {
    pub fn write(self: &mut ChunkedWriter, bytes: []u8) Result<usize, IoError> {
        if bytes.len() == 0 {
            return Ok(0);
        }
        let take = if bytes.len() > self.max_chunk {
            self.max_chunk
        } else {
            bytes.len()
        };
        self.buf.extend_from_slice(bytes[0..take]);
        return Ok(take);
    }
}

struct ChunkedReader {
    data: Vector<u8>,
    pos: usize,
    max_chunk: usize,
}

extend ChunkedReader as Reader {
    pub fn read(self: &mut ChunkedReader, buf: []mut u8) Result<usize, IoError> {
        if self.pos >= self.data.len() || buf.len() == 0 {
            return Ok(0);
        }
        let avail = self.data.len() - self.pos;
        let mut take = buf.len();
        if take > avail {
            take = avail;
        }
        if take > self.max_chunk {
            take = self.max_chunk;
        }
        unsafe ptr::copy_nonoverlapping(self.data.as_ptr() + self.pos, buf.as_mut_ptr(), take);
        self.pos += take;
        return Ok(take);
    }
}

@test
fn deflate_tables_and_slot_luts() {
    // Verify length LUT covers 3..=258 identically to LEN_BASE + LEN_EXTRA.
    for l in 3..259usize {
        let sym = deflate::LEN_SYM_LUT[l] as usize;
        assert(sym >= 257 && sym <= 285);
        let idx = sym - 257;
        let ex_bits = deflate::LEN_EXTRA_BITS_LUT[l];
        let ex_val = deflate::LEN_EXTRA_VAL_LUT[l] as usize;
        assert_eq(ex_bits, deflate::LEN_EXTRA[idx]);
        assert_eq(deflate::LEN_BASE[idx] as usize + ex_val, l);
    }
    // Verify distance slot lookup covers 1..=32768 identically to DIST_BASE + DIST_EXTRA.
    for d in 1..32769u32 {
        let sym = deflate::dist_sym(d) as usize;
        assert(sym < 30);
        let base: u32 = deflate::DIST_BASE[sym];
        let span: u32 = 1u32 << deflate::DIST_EXTRA[sym];
        assert(d >= base && d < base + span);
    }
}

@test
fn deflate_zlib_gzip_roundtrips_all_levels() {
    let levels: [u32; 7] = [0, 1, 3, 6, 9, 12, 99];
    let text = make_text_corpus(24000);
    let rand_in = make_random_bytes(8192, 0xDEADBEEF);
    let empty: [u8; 0] = [];

    let mut dcomp = deflate::DeflateCompressor::new();
    let mut ddec = deflate::InflateDecompressor::new();
    let mut zcomp = zlib::ZlibCompressor::new();
    let mut zdec = zlib::ZlibDecompressor::new();
    let mut gcomp = gzip::GzipCompressor::new();
    let mut gdec = gzip::GzipDecompressor::new();

    for li in 0..7usize {
        let lvl = levels[li];

        // Empty payload across all 3 formats.
        let cd0 = dcomp.compress_level(empty, lvl);
        let dd0 = ddec.decompress(&cd0).unwrap();
        assert_eq(dd0.len(), 0);

        let cz0 = zcomp.compress_level(empty, lvl);
        let dz0 = zdec.decompress(&cz0).unwrap();
        assert_eq(dz0.len(), 0);

        let cg0 = gcomp.compress_level(empty, lvl);
        let dg0 = gdec.decompress(&cg0).unwrap();
        assert_eq(dg0.len(), 0);

        // Structured compressible text corpus.
        let cd = dcomp.compress_level(&text, lvl);
        let dd = ddec.decompress(&cd).unwrap();
        assert_bytes_eq(&dd, &text);
        if lvl >= 1 {
            assert(cd.len() < text.len() / 2);
        }

        let cz = zcomp.compress_level(&text, lvl);
        let dz = zdec.decompress(&cz).unwrap();
        assert_bytes_eq(&dz, &text);

        let cg = gcomp.compress_level(&text, lvl);
        let dg = gdec.decompress(&cg).unwrap();
        assert_bytes_eq(&dg, &text);

        // Random / incompressible bytes (exercises stored-block fallback).
        let cr = dcomp.compress_level(&rand_in, lvl);
        let dr = ddec.decompress(&cr).unwrap();
        assert_bytes_eq(&dr, &rand_in);
        // Stored fallback must not expand random data by more than tiny block header overhead.
        assert(cr.len() <= rand_in.len() + 32);
    }

    // Optimal level 12 must beat or match level 1 on compressible text.
    let c1 = deflate::compress_level(&text, 1);
    let c6 = deflate::compress_level(&text, 6);
    let c12 = deflate::compress_level(&text, 12);
    assert(c12.len() <= c6.len() + 64);
    assert(c12.len() <= c1.len());
}

@test
fn deflate_edge_sizes_rle_offsets_and_multiblock() {
    let mut comp = deflate::DeflateCompressor::new();
    let mut dec = deflate::InflateDecompressor::new();

    // Small lengths 1..=128.
    for n in 1..129usize {
        let mut buf = Vector::<u8>::with_capacity(n);
        for i in 0..n {
            buf.push((i * 17 + 3 & 0xFF) as u8);
        }
        let c = comp.compress_level(&buf, 6);
        let d = dec.decompress(&c).unwrap();
        assert_bytes_eq(&d, &buf);
    }

    // Overlapping RLE patterns for every offset 1..=16 (exercises SIMD `tbl` overlap copy!).
    for period in 1..17usize {
        let mut pat = Vector::<u8>::with_capacity(4096);
        for i in 0..4096usize {
            pat.push((0x30 + i % period * 5) as u8);
        }
        let c1 = comp.compress_level(&pat, 1);
        let d1 = dec.decompress(&c1).unwrap();
        assert_bytes_eq(&d1, &pat);

        let c6 = comp.compress_level(&pat, 6);
        let d6 = dec.decompress(&c6).unwrap();
        assert_bytes_eq(&d6, &pat);

        let c12 = comp.compress_level(&pat, 12);
        let d12 = dec.decompress(&c12).unwrap();
        assert_bytes_eq(&d12, &pat);
    }

    // Multi-block > 128 KiB (exercises 32 KiB window wrap & multi-block deflate/inflate).
    let big = make_text_corpus(180 * 1024);
    let cb1 = comp.compress_level(&big, 1);
    let db1 = dec.decompress(&cb1).unwrap();
    assert_bytes_eq(&db1, &big);
    let cb6 = comp.compress_level(&big, 6);
    let db6 = dec.decompress(&cb6).unwrap();
    assert_bytes_eq(&db6, &big);
    let cb0 = comp.compress_level(&big, 0);
    let db0 = dec.decompress(&cb0).unwrap();
    assert_bytes_eq(&db0, &big);

    // Skewed Fibonacci-like frequencies forcing 15-bit length-limiting + Huffman subtables.
    let mut skew = Vector::<u8>::with_capacity(35000);
    let mut fa: usize = 1;
    let mut fb: usize = 1;
    for sym in 0..24usize {
        let cnt = if fa > 3500 {
            3500usize
        } else {
            fa
        };
        for _ in 0..cnt {
            skew.push(sym as u8);
        }
        let next = fa + fb;
        fa = fb;
        fb = next;
    }
    // Pseudo-shuffle so LZ77 cannot collapse all symbols.
    let mut rng: u32 = 0x12345678;
    let mut idx = skew.len();
    while idx > 1 {
        idx -= 1;
        rng = rng.wrapping_mul(1664525).wrapping_add(1013904223);
        let j = rng as usize % (idx + 1);
        let tmp = skew[idx];
        skew[idx] = skew[j];
        skew[j] = tmp;
    }
    let cs = comp.compress_level(&skew, 6);
    let ds = dec.decompress(&cs).unwrap();
    assert_bytes_eq(&ds, &skew);
}

@test
fn golden_interop_zlib_and_gzip_vectors() {
    // Python zlib vectors.
    let mut want_hello = Vector::<u8>::new();
    let p = str_bytes("Hello, Super-C DEFLATE/zlib/gzip world! ");
    for _ in 0..6usize {
        want_hello.extend_from_slice(p);
    }
    let got_hello = zlib::decompress(GOLDEN_ZLIB_HELLO).unwrap();
    assert_bytes_eq(&got_hello, &want_hello);

    let got_stored = zlib::decompress(GOLDEN_ZLIB_STORED).unwrap();
    assert_bytes_eq(&got_stored, str_bytes("stored block payload 12345"));

    let got_empty = zlib::decompress(GOLDEN_ZLIB_EMPTY).unwrap();
    assert_eq(got_empty.len(), 0);

    // Raw DEFLATE skewed dynamic tree.
    let mut want_skew = Vector::<u8>::new();
    for i in 0..64usize {
        let rep = if i < 20 {
            1usize
        } else {
            i - 18
        };
        for _ in 0..rep {
            want_skew.push(i as u8);
        }
    }
    let got_skew = deflate::decompress(GOLDEN_RAW_SKEW).unwrap();
    assert_bytes_eq(&got_skew, &want_skew);

    // RFC 1952 gzip with ALL header flags (FTEXT | FHCRC | FEXTRA | FNAME | FCOMMENT).
    let (hdr, hdr_len) = gzip::parse_header(GOLDEN_GZIP_ALL_FLAGS).unwrap();
    assert_eq(hdr.mtime, 1700000000);
    assert_eq(hdr.xfl, 2);
    assert_eq(hdr.os, 3);
    assert_eq(hdr.extra.len(), 6);
    assert_bytes_eq(&hdr.extra, [0x41, 0x42, 0x02, 0x00, 0x68, 0x69]);
    assert_eq(hdr.name.as_ref().unwrap().as_str(), "hello.txt");
    assert_eq(hdr.comment.as_ref().unwrap().as_str(), "test comment");
    assert(hdr_len > 10);

    let mut want_flags_payload = Vector::<u8>::new();
    let fp = str_bytes("Super-C gzip header flags interop payload! ");
    for _ in 0..4usize {
        want_flags_payload.extend_from_slice(fp);
    }
    let got_flags = gzip::decompress(GOLDEN_GZIP_ALL_FLAGS).unwrap();
    assert_bytes_eq(&got_flags, &want_flags_payload);

    // Multi-member gzip vector from Python `gzip`.
    let mut want_multi = Vector::<u8>::new();
    want_multi.extend_from_slice(str_bytes("member one! "));
    for _ in 0..5usize {
        want_multi.extend_from_slice(str_bytes("member two! "));
    }
    let got_multi = gzip::decompress(GOLDEN_GZIP_MULTI).unwrap();
    assert_bytes_eq(&got_multi, &want_multi);

    // Real `/usr/bin/gzip -c -n` output vector.
    let mut want_cli = Vector::<u8>::new();
    let cp = str_bytes("gzip-cli-interop-test-");
    for _ in 0..40usize {
        want_cli.extend_from_slice(cp);
    }
    for i in 0..256usize {
        want_cli.push(i as u8);
    }
    let got_cli = gzip::decompress(GOLDEN_USR_BIN_GZIP).unwrap();
    assert_bytes_eq(&got_cli, &want_cli);
}

@test
fn gzip_custom_headers_multimember_and_parallel() {
    // Custom header encode + parse + decode round-trip.
    let mut hdr = gzip::GzipHeader::new();
    hdr.mtime = 1712345678;
    hdr.os = 3;
    hdr.name = Some(String::from_str("archive.bin"));
    hdr.comment = Some(String::from_str("created by super-c"));
    hdr.extra.extend_from_slice(str_bytes("SC\x04\x00data"));

    let payload = make_text_corpus(4096);
    let gz = gzip::compress_with_header(&payload, 6, &hdr);
    let (parsed, _) = gzip::parse_header(&gz).unwrap();
    assert_eq(parsed.mtime, 1712345678);
    assert_eq(parsed.os, 3);
    assert_eq(parsed.name.as_ref().unwrap().as_str(), "archive.bin");
    assert_eq(parsed.comment.as_ref().unwrap().as_str(), "created by super-c");
    assert_bytes_eq(&parsed.extra, &hdr.extra);
    let gz_dec = gzip::decompress(&gz).unwrap();
    assert_bytes_eq(&gz_dec, &payload);

    // Concatenated multi-member gzip created by our compressor.
    let mut concat = Vector::<u8>::new();
    gzip::compress_into(str_bytes("part-A "), 1, &mut concat);
    gzip::compress_into(str_bytes("part-B "), 6, &mut concat);
    gzip::compress_into(str_bytes("part-C"), 0, &mut concat);
    let decoded = gzip::decompress(&concat).unwrap();
    assert_bytes_eq(&decoded, str_bytes("part-A part-B part-C"));

    // Parallel gzip (both forced multi-chunk via threshold and default 300 KiB path).
    let big = make_text_corpus(320 * 1024);
    let par_gz = gzip::compress_parallel(&big, 6);
    assert(par_gz.len() < big.len() / 2);
    let par_dec = gzip::decompress(&par_gz).unwrap();
    assert_bytes_eq(&par_dec, &big);

    // Force multi-chunk parallel path on smaller input with level 1.
    let small_par = gzip::compress_parallel_with(&payload, 1, pdata::Options::physical_cores(), 1024);
    let small_par_dec = gzip::decompress(&small_par).unwrap();
    assert_bytes_eq(&small_par_dec, &payload);
    prt::shutdown();
}

@test
fn streaming_zlib_and_gzip_chunked_io() {
    let payload = make_text_corpus(90 * 1024);
    let chunk_sizes: [usize; 4] = [1, 17, 512, 4096];

    for ci in 0..4usize {
        let cs = chunk_sizes[ci];

        // Zlib streaming encode (chunked writer) + streaming decode (chunked reader).
        let w_sink = ChunkedWriter { buf: Vector::<u8>::new(), max_chunk: cs };
        let mut zenc = zlib::ZlibEncoder::<ChunkedWriter>::with_level(w_sink, 6);
        let mut pos: usize = 0;
        while pos < payload.len() {
            let mut take = cs * 3 + 11;
            if pos + take > payload.len() {
                take = payload.len() - pos;
            }
            let written = zenc.write(payload.as_slice()[pos..pos + take]).unwrap();
            assert_eq(written, take);
            pos += take;
        }
        let z_out = zenc.finish().unwrap();
        let z_dec_oneshot = zlib::decompress(&z_out.buf).unwrap();
        assert_bytes_eq(&z_dec_oneshot, &payload);

        let mut z_copy = Vector::<u8>::with_capacity(z_out.buf.len());
        z_copy.extend_from_slice(&z_out.buf);
        let r_src = ChunkedReader { data: z_copy, pos: 0, max_chunk: cs };
        let mut zdec = zlib::ZlibDecoder::<ChunkedReader>::new(r_src);
        let mut decoded = Vector::<u8>::new();
        let mut rbuf: [u8; 257] = [0; 257];
        loop {
            let lim = if cs < 257 {
                cs
            } else {
                257usize
            };
            let n = zdec.read(rbuf[0..lim]).unwrap();
            if n == 0 {
                break;
            }
            decoded.extend_from_slice(rbuf[0..n]);
        }
        assert_bytes_eq(&decoded, &payload);

        // Gzip streaming encode + streaming decode.
        let gw_sink = ChunkedWriter { buf: Vector::<u8>::new(), max_chunk: cs };
        let mut genc = gzip::GzipEncoder::<ChunkedWriter>::with_level(gw_sink, 1);
        pos = 0;
        while pos < payload.len() {
            let mut take = cs * 5 + 7;
            if pos + take > payload.len() {
                take = payload.len() - pos;
            }
            let written = genc.write(payload.as_slice()[pos..pos + take]).unwrap();
            assert_eq(written, take);
            pos += take;
        }
        let g_out = genc.finish().unwrap();
        let g_dec_oneshot = gzip::decompress(&g_out.buf).unwrap();
        assert_bytes_eq(&g_dec_oneshot, &payload);

        let mut g_copy = Vector::<u8>::with_capacity(g_out.buf.len());
        g_copy.extend_from_slice(&g_out.buf);
        let gr_src = ChunkedReader { data: g_copy, pos: 0, max_chunk: cs };
        let mut gdec = gzip::GzipDecoder::<ChunkedReader>::new(gr_src);
        let mut gdecoded = Vector::<u8>::new();
        loop {
            let lim = if cs < 257 {
                cs
            } else {
                257usize
            };
            let n = gdec.read(rbuf[0..lim]).unwrap();
            if n == 0 {
                break;
            }
            gdecoded.extend_from_slice(rbuf[0..n]);
        }
        assert_bytes_eq(&gdecoded, &payload);
    }

    // Empty streaming zlib & gzip round-trip.
    let ze = zlib::ZlibEncoder::<ChunkedWriter>::new(ChunkedWriter { buf: Vector::<u8>::new(), max_chunk: 8 });
    let zempty = ze.finish().unwrap();
    assert_eq(zlib::decompress(&zempty.buf).unwrap().len(), 0);

    let ge = gzip::GzipEncoder::<ChunkedWriter>::new(ChunkedWriter { buf: Vector::<u8>::new(), max_chunk: 8 });
    let gempty = ge.finish().unwrap();
    assert_eq(gzip::decompress(&gempty.buf).unwrap().len(), 0);
}

@test
fn adversarial_malformed_deflate_zlib_and_gzip() {
    // --- Raw DEFLATE malformed streams ---
    // 1. Empty stream -> UnexpectedEof.
    let empty: [u8; 0] = [];
    assert_eq(deflate::decompress(empty).unwrap_err().kind, UnexpectedEof);

    // 2. BTYPE = 3 (reserved/illegal): BFINAL=1, BTYPE=11 -> byte 0x07.
    let bad_btype: [u8; 2] = [0x07, 0x00];
    assert_eq(deflate::decompress(bad_btype).unwrap_err().kind, CorruptData);

    // 3. Stored block with bad NLEN != ~LEN.
    let bad_nlen: [u8; 8] = [0x01, 0x03, 0x00, 0x00, 0x00, 0x41, 0x42, 0x43];
    assert_eq(deflate::decompress(bad_nlen).unwrap_err().kind, CorruptData);

    // 4. Dynamic block with HLIT > 286: BFINAL=1, BTYPE=10 (0b101), HLIT-257=30 (0b11110) -> bits 0..7 = 0xF5.
    let bad_hlit: [u8; 4] = [0xF5, 0x00, 0x00, 0x00];
    assert_eq(deflate::decompress(bad_hlit).unwrap_err().kind, CorruptData);

    // 5. Dynamic block with HDIST > 30: BFINAL=1, BTYPE=10 (0b101), HLIT-257=0 (00000), HDIST-1=30 (11110).
    let bad_hdist: [u8; 4] = [0x05, 0x1E, 0x00, 0x00];
    assert_eq(deflate::decompress(bad_hdist).unwrap_err().kind, CorruptData);

    // 6. Over-subscribed precode tree: HLIT=257, HDIST=1, HCLEN=4, all 4 precode lengths = 1 (4 * 1/2 = 2 > 1).
    let oversub_pre: [u8; 5] = [0x05, 0x00, 0x92, 0x24, 0x00];
    assert_eq(deflate::decompress(oversub_pre).unwrap_err().kind, CorruptData);

    // 7. Incomplete precode tree: HCLEN=4, precode lengths = [1, 0, 0, 0] (only 1 symbol of len 1).
    let incomp_pre: [u8; 5] = [0x05, 0x00, 0x02, 0x00, 0x00];
    assert_eq(deflate::decompress(incomp_pre).unwrap_err().kind, CorruptData);

    // 8. Fixed Huffman block with out-of-window distance (back-reference at byte 0).
    let bad_dist: [u8; 4] = [0x03, 0x02, 0x00, 0x00];
    assert_eq(deflate::decompress(bad_dist).unwrap_err().kind, CorruptData);

    // 9. Truncated prefixes of a valid stream -> error on every proper prefix.
    let valid_raw = deflate::compress(str_bytes("The quick brown fox jumps over the lazy dog!"));
    for cut in 0..valid_raw.len() {
        let res = deflate::decompress(valid_raw.as_slice()[0..cut]);
        assert(res.is_err());
    }

    // 10. Output limit exceeded -> OutputLimitExceeded.
    let big_src = make_text_corpus(2048);
    let big_raw = deflate::compress(&big_src);
    let lim_err = deflate::decompress_with(&big_raw, cerr::DecodeLimits::with_max_output(100)).unwrap_err();
    assert_eq(lim_err.kind, OutputLimitExceeded);

    // --- Zlib malformed streams ---
    // Bad FCHECK.
    let bad_fcheck: [u8; 8] = [0x78, 0x9D, 0x03, 0x00, 0x00, 0x00, 0x00, 0x01];
    assert_eq(zlib::decompress(bad_fcheck).unwrap_err().kind, InvalidHeader);

    // Bad CM != 8 (0x79, FCHECK adjusted: 0x7900 % 31 = 7 -> flg=24=0x18).
    let bad_cm: [u8; 8] = [0x79, 0x18, 0x03, 0x00, 0x00, 0x00, 0x00, 0x01];
    assert_eq(zlib::decompress(bad_cm).unwrap_err().kind, InvalidHeader);

    // Bad CINFO > 7 (0x88, 0x8800 % 31 = 3 -> flg=28=0x1C).
    let bad_cinfo: [u8; 8] = [0x88, 0x1C, 0x03, 0x00, 0x00, 0x00, 0x00, 0x01];
    assert_eq(zlib::decompress(bad_cinfo).unwrap_err().kind, InvalidHeader);

    // FDICT set (0x78, 0xBB -> (0x78BB % 31) == 0, bit 5 = 1 -> UnsupportedFeature).
    let fdict_zlib: [u8; 12] = [0x78, 0xBB, 0x00, 0x00, 0x00, 0x01, 0x03, 0x00, 0x00, 0x00, 0x00, 0x01];
    assert_eq(zlib::decompress(fdict_zlib).unwrap_err().kind, UnsupportedFeature);

    // Bad Adler-32 trailer.
    let mut bad_adler = Vector::<u8>::new();
    bad_adler.extend_from_slice(GOLDEN_ZLIB_HELLO);
    let last_z = bad_adler.len() - 1;
    bad_adler[last_z] ^= 0x01;
    assert_eq(zlib::decompress(&bad_adler).unwrap_err().kind, ChecksumMismatch);

    // Truncated Adler-32 trailer.
    assert_eq(zlib::decompress(GOLDEN_ZLIB_HELLO[0..49]).unwrap_err().kind, UnexpectedEof);

    // --- Gzip malformed streams ---
    // Bad magic.
    let bad_magic: [u8; 20] = [0x1F, 0x8C, 0x08, 0x00, 0, 0, 0, 0, 0, 0, 0x03, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    assert_eq(gzip::decompress(bad_magic).unwrap_err().kind, InvalidHeader);

    // Reserved flag bit set.
    let bad_rsv: [u8; 20] = [0x1F, 0x8B, 0x08, 0x20, 0, 0, 0, 0, 0, 0, 0x03, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    assert_eq(gzip::decompress(bad_rsv).unwrap_err().kind, InvalidHeader);

    // Bad FHCRC checksum.
    let mut bad_hcrc = Vector::<u8>::new();
    bad_hcrc.extend_from_slice(GOLDEN_GZIP_ALL_FLAGS);
    bad_hcrc[41] ^= 0xFF;
    assert_eq(gzip::decompress(&bad_hcrc).unwrap_err().kind, InvalidHeader);

    // Bad CRC-32 trailer.
    let mut bad_crc = Vector::<u8>::new();
    bad_crc.extend_from_slice(GOLDEN_USR_BIN_GZIP);
    let clen = bad_crc.len();
    bad_crc[clen - 6] ^= 0x01;
    assert_eq(gzip::decompress(&bad_crc).unwrap_err().kind, ChecksumMismatch);

    // Bad ISIZE trailer.
    let mut bad_isize = Vector::<u8>::new();
    bad_isize.extend_from_slice(GOLDEN_USR_BIN_GZIP);
    bad_isize[clen - 1] ^= 0x01;
    assert_eq(gzip::decompress(&bad_isize).unwrap_err().kind, ChecksumMismatch);

    // Multi-member gzip exceeding DecodeLimits on second member.
    let multi_lim = gzip::decompress_with(GOLDEN_GZIP_MULTI, cerr::DecodeLimits::with_max_output(20)).unwrap_err();
    assert_eq(multi_lim.kind, OutputLimitExceeded);

    // Streaming decoder surfaces malformed data as IoError::InvalidData.
    let bad_r = ChunkedReader { data: bad_adler, pos: 0, max_chunk: 4 };
    let mut bad_zdec = zlib::ZlibDecoder::<ChunkedReader>::new(bad_r);
    let mut out_tmp: [u8; 32] = [0; 32];
    let io_err = bad_zdec.read(out_tmp).unwrap_err();
    assert_eq(io_err.kind, InvalidData);
}

@test
fn deflate_multiblock_reuse_bt_and_parallel_l1_l6() {
    // 140 KiB mixed corpus: crosses 32 KiB window, 44 KiB L1 blocks, 64 KiB L6/L9 blocks,
    // and multiple 32 KiB L12 binary-tree blocks with repetitive, text, and high-entropy spans.
    let mut corpus = make_text_corpus(60000);
    for i in 0..40000usize {
        corpus.push((i / 17 & 0x0F) as u8);
    }
    let mut st: u32 = 0x1357_9BDF;
    for _ in 0..40000usize {
        st ^= st << 13;
        st ^= st >> 17;
        st ^= st << 5;
        corpus.push((st & 0xFF) as u8);
    }

    // Reuse ONE DeflateCompressor across L1 -> L6 -> L9 -> L12 -> L1 -> L6 to verify lazy table
    // allocation (`head1`, `head4`, `head3`, `prev`, `bt_child`) and epoch/window safety.
    let mut comp = deflate::DeflateCompressor::new();
    let mut dec = deflate::InflateDecompressor::new();
    let mut cbuf = Vector::<u8>::new();
    let mut dbuf = Vector::<u8>::new();
    let levels: [u32; 6] = [1, 6, 9, 12, 1, 6];
    let mut len_l1: usize = 0;
    let mut len_l12: usize = 0;

    for lvl in levels {
        cbuf.clear();
        comp.compress_into(&corpus, lvl, &mut cbuf);
        if lvl == 1 {
            len_l1 = cbuf.len();
        } else if lvl == 12 {
            len_l12 = cbuf.len();
        }
        dbuf.clear();
        let got = dec.decompress_into(&cbuf, &mut dbuf, cerr::DecodeLimits::unlimited()).unwrap();
        assert_eq(got, corpus.len());
        assert_bytes_eq(&dbuf, &corpus);
    }
    assert(len_l12 < len_l1);

    // Multi-member parallel gzip at L1 and L6 on > 280 KiB (exercises multi-chunk work stealing).
    let mut big = Vector::<u8>::with_capacity(corpus.len() * 2);
    big.extend_from_slice(&corpus);
    big.extend_from_slice(&corpus);
    for lvl in [1u32, 6u32] {
        let gz = gzip::compress_parallel(&big, lvl);
        let plain = gzip::decompress_with(&gz, cerr::DecodeLimits::unlimited()).unwrap();
        assert_bytes_eq(&plain, &big);
    }
    prt::shutdown();
}
