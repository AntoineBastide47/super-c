// Tests for std::compress shared checksums (IEEE CRC-32, Adler-32, XXH32) and LZ primitives.
import std::compress::checksum as ck;
import std::compress::error as cerr;
import std::compress::lz as lz;
import std::hash::crc as crc;

const fn ieee_crc32_bitwise(data: []u8) u32 {
    let mut c: u32 = 0xFFFFFFFF;
    for i in 0..data.len() {
        c ^= data[i];
        for _ in 0..8 {
            c = if (c & 1) != 0 {
                c >> 1 ^ 0xEDB88320
            } else {
                c >> 1
            };
        }
    }
    return ~c;
}

const fn adler32_reference(adler: u32, data: []u8) u32 {
    let mut s1 = adler & 0xFFFF;
    let mut s2 = adler >> 16 & 0xFFFF;
    for i in 0..data.len() {
        s1 = (s1 + data[i]) % 65521;
        s2 = (s2 + s1) % 65521;
    }
    return s2 << 16 | s1;
}

@test
fn ieee_crc32_vectors_lengths_and_splits() {
    let check: [u8; 9] = [b'1', b'2', b'3', b'4', b'5', b'6', b'7', b'8', b'9'];
    assert_eq(crc::crc32(0, check), 0xCBF43926);
    assert_eq(ck::crc32(0, check), 0xCBF43926);
    assert_eq(crc::crc32(0, check[0..0]), 0);

    let mut big = Vector::<u8>::with_capacity(8200);
    let mut y: u32 = 0x13579BDF;
    for _ in 0..8200usize {
        y = y.wrapping_mul(1664525).wrapping_add(1013904223);
        big.push((y >> 24) as u8);
    }
    let lengths: [usize; 16] = [0, 1, 7, 8, 15, 63, 64, 65, 383, 384, 385, 1024, 3071, 3072, 3073, 8192];
    for i in 0..16usize {
        let n = lengths[i];
        let off = i % 8;
        let d = big.as_slice()[off..off + n];
        let want = ieee_crc32_bitwise(d);
        assert_eq(crc::crc32(0, d), want);
        let mid = n / 2;
        assert_eq(crc::crc32(crc::crc32(0, d[0..mid]), d[mid..n]), want);
    }
}

@test
fn adler32_vectors_simd_boundaries_and_splits() {
    let wiki: [u8; 9] = [b'W', b'i', b'k', b'i', b'p', b'e', b'd', b'i', b'a'];
    assert_eq(ck::adler32(1, wiki), 0x11E60398);
    let nums: [u8; 9] = [b'1', b'2', b'3', b'4', b'5', b'6', b'7', b'8', b'9'];
    assert_eq(ck::adler32(1, nums), 0x091E01DE);
    assert_eq(ck::adler32(1, wiki[0..0]), 1);

    // Exercise 64B NEON DotProd blocks, 5504B/5552B NMAX rollovers, all-0xFF worst case, and splits.
    let mut big = Vector::<u8>::with_capacity(17000);
    for i in 0..17000usize {
        big.push(
            if i < 12000 {
                0xFFu8
            } else {
                (i * 73 + 19 & 0xFF) as u8
            },
        );
    }
    let lengths: [usize; 14] = [1, 15, 16, 31, 32, 63, 64, 65, 128, 5504, 5552, 5553, 11104, 16991];
    for i in 0..14usize {
        let n = lengths[i];
        let off = i % 7;
        let d = big.as_slice()[off..off + n];
        let want = adler32_reference(1, d);
        assert_eq(ck::adler32(1, d), want);
        let mid = n / 3;
        assert_eq(ck::adler32(ck::adler32(1, d[0..mid]), d[mid..n]), want);
    }
}

@test
fn xxh32_vectors_and_streaming() {
    let empty: [u8; 0] = [];
    assert_eq(ck::xxh32(0, empty), 0x02CC5D05);
    assert_eq(ck::xxh32(0x9E3779B1, empty), 0x36B78AE7);

    // Standard xxHash sanity buffer: buf[i] = (i * PRIME) >> 24
    let mut buf: [u8; 101] = [0; 101];
    let mut byte_gen: u32 = 0x9E3779B1;
    for i in 0..101usize {
        buf[i] = (byte_gen >> 24) as u8;
        byte_gen = byte_gen.wrapping_mul(byte_gen);
    }
    assert_eq(ck::xxh32(0, buf[0..1]), 0xB85CBEE5);
    assert_eq(ck::xxh32(0, buf[0..14]), 0xE5AA0AB4);
    assert_eq(ck::xxh32(0, buf[0..101]), 0x1F1AA412);

    // Streaming equivalence across arbitrary split sizes.
    let want = ck::xxh32(0x12345678, buf);
    for step in 1..25usize {
        let mut h = ck::Xxh32::new(0x12345678);
        let mut pos: usize = 0;
        while pos < 101 {
            let end = if pos + step > 101 {
                101
            } else {
                pos + step
            };
            h.update(buf[pos..end]);
            pos = end;
        }
        assert_eq(h.digest(), want);
    }
}

@test
fn lz_match_len_and_overlap_copy() {
    let mut a: [u8; 96] = [0; 96];
    let mut b: [u8; 96] = [0; 96];
    for i in 0..96usize {
        a[i] = (i * 13 + 7) as u8;
        b[i] = a[i];
    }
    for pos in 0..96usize {
        b[pos] ^= 1;
        let ml = unsafe lz::match_len(&a[0], &b[0], 96);
        assert_eq(ml, pos);
        b[pos] ^= 1;
    }
    assert_eq(unsafe lz::match_len(&a[0], &b[0], 96), 96);

    // Verify SIMD overlap copy (`copy_match_wild`) for every offset 1..=24 and lengths 1..=70.
    let mut out_wild: [u8; 160] = [0; 160];
    let mut out_ref: [u8; 160] = [0; 160];
    for off in 1..25usize {
        for len in 1..71usize {
            for k in 0..160usize {
                out_wild[k] = 0xAA;
                out_ref[k] = 0xAA;
            }
            for k in 0..off {
                let v = (0x20 + k * 7) as u8;
                out_wild[k] = v;
                out_ref[k] = v;
            }
            unsafe lz::copy_match_wild((&mut out_wild[0]) as *mut u8 + off, off, len);
            unsafe lz::copy_match_exact((&mut out_ref[0]) as *mut u8 + off, off, len);
            for k in 0..off + len {
                assert_eq(out_wild[k], out_ref[k]);
            }
        }
    }

    let e = cerr::CompressError::new(cerr::CompressErrorKind::UnexpectedEof, 42);
    assert_eq(e.to_io_error(IoOp::Read).kind, UnexpectedEnd);
}
