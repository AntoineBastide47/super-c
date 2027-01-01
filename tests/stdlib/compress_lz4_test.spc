// Comprehensive tests for `std::compress::lz4`:
// - Fast block, HC (levels 3..=12), reusable `Lz4Compressor`, and dictionary decoding
// - LZ4 Frame v1.6.4 (independent/linked blocks, checksums, content size, dict ID, skippable, concat)
// - Multi-core parallel frame compression (bit-exact vs single-threaded)
// - Streaming `Lz4Encoder`/`Lz4Decoder` across adversarial chunk sizes (1B..4KB)
// - Hermetic golden vectors from reference `lz4 v1.11.1` and adversarial/malformed rejection
import std::compress::error as cerr;
import std::compress::lz4 as lz4;
import std::mem::endian as endian;
import std::mem::ptr;
import std::parallel::runtime as rt;

fn make_prng_bytes(n: usize, seed: u64) Vector<u8> {
    let mut v = Vector::<u8>::with_capacity(n);
    let mut x = seed;
    for _ in 0..n {
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        v.push((x.wrapping_mul(0x2545F4914F6CDD1Du64) >> 56) as u8);
    }
    return v;
}

fn make_text_like_corpus(n: usize) Vector<u8> {
    let phrases = [
        "struct Lz4Compressor { hash_table: [u32; 4096], epoch: u32 }\n",
        "fn decompress_block_fast(src: []u8, out: &mut Vector<u8>) Result<usize, CompressError>\n",
        "The quick brown fox jumps over the lazy dog while compressing frames at 1000 MB/s!\n",
        "import std::compress::lz4; // Frame v1.6.4 with XXH32 checksums and linked blocks\n",
        "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\n",
    ];
    let mut v = Vector::<u8>::with_capacity(n);
    let mut state: u32 = 0x12345678;
    while v.len() < n {
        state = state.wrapping_mul(1664525).wrapping_add(1013904223);
        let idx = (state >> 24) as usize % 5;
        let s = phrases[idx];
        let mut rem = n - v.len();
        if rem > s.len() {
            rem = s.len();
        }
        v.extend_from_slice(unsafe Slice::<u8> { ptr: s.ptr(), len: rem });
        if (state & 7) == 0 && v.len() < n {
            // Sprinkle small mutations so HC lazy/optimal matching has varied candidates.
            v.push(b'a' + (state >> 8 & 15) as u8);
        }
    }
    return v;
}

fn assert_bytes_eq(a: []u8, b: []u8) {
    assert_eq(a.len(), b.len());
    for i in 0..a.len() {
        assert_eq(a[i], b[i]);
    }
}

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
        if bytes.len() == 0 {
            return Ok(0);
        }
        let n = if bytes.len() > self.max_chunk {
            self.max_chunk
        } else {
            bytes.len()
        };
        self.buf.extend_from_slice(bytes[0..n]);
        return Ok(n);
    }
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
        if buf.len() == 0 || self.pos >= self.data.len() {
            return Ok(0);
        }
        let rem = self.data.len() - self.pos;
        let mut n = if buf.len() < rem {
            buf.len()
        } else {
            rem
        };
        if n > self.max_chunk {
            n = self.max_chunk;
        }
        unsafe ptr::copy_nonoverlapping(self.data.as_ptr() + self.pos, buf.as_mut_ptr(), n);
        self.pos += n;
        return Ok(n);
    }
}

fn read_all_chunked<R: Reader>(r: &mut R, chunk: usize) Result<Vector<u8>, IoError> {
    let mut out = Vector::<u8>::new();
    let mut buf = Vector::<u8>::with_capacity(chunk);
    buf.resize_default(chunk);
    loop {
        let n = r.read(&mut buf)?;
        if n == 0 {
            break;
        }
        out.extend_from_slice(buf.as_slice()[0..n]);
    }
    return Ok(out);
}

@test
fn block_roundtrip_small_rle_and_random() {
    assert_eq(lz4::compress_block_bound(0), 16);
    assert(lz4::compress_block_bound(65536) >= 65536);

    // Every length 0..=64.
    let src64 = make_text_like_corpus(64);
    for len in 0..65usize {
        let sub = src64.as_slice()[0..len];
        let c = lz4::compress_block(sub);
        if len == 0 {
            assert_eq(c.len(), 0);
        }
        let d = lz4::decompress_block(&c, len).unwrap();
        assert_bytes_eq(&d, sub);
    }

    // RLE / overlapping matches for every offset 1..=20, long runs (> 300 bytes).
    for off in 1..21usize {
        let mut rle = Vector::<u8>::with_capacity(1024);
        for i in 0..1024usize {
            rle.push((0x30 + i % off * 11 & 0xFF) as u8);
        }
        let c = lz4::compress_block(&rle);
        assert(c.len() * 8 < rle.len(), "RLE compresses >8x");
        let d = lz4::decompress_block(&c, rle.len()).unwrap();
        assert_bytes_eq(&d, &rle);
    }

    // Incompressible random data both <= 64 KiB (`u16` kernel) and > 64 KiB (`u32` kernel).
    let rnd_small = make_prng_bytes(16384, 0x9E3779B97F4A7C15u64);
    let c_small = lz4::compress_block(&rnd_small);
    let d_small = lz4::decompress_block(&c_small, rnd_small.len()).unwrap();
    assert_bytes_eq(&d_small, &rnd_small);

    let rnd_big = make_prng_bytes(100000, 0xD1B54A32D192ED03u64);
    let mut c_big = Vector::<u8>::new();
    lz4::compress_block_with_accel(&rnd_big, 4, &mut c_big);
    let d_big = lz4::decompress_block(&c_big, rnd_big.len()).unwrap();
    assert_bytes_eq(&d_big, &rnd_big);

    // Reusable `Lz4Compressor` across multiple varied calls.
    let mut comp = lz4::Lz4Compressor::new();
    let corpus = make_text_like_corpus(80000);
    for step in 0..8usize {
        let lo = step * 1000;
        let hi = lo + 40000;
        let slice = corpus.as_slice()[lo..hi];
        let c = comp.compress_block(slice);
        let d = lz4::decompress_block(&c, slice.len()).unwrap();
        assert_bytes_eq(&d, slice);
    }
}

@test
fn block_hc_levels_and_ratio() {
    let corpus = make_text_like_corpus(96 * 1024);
    let c_fast = lz4::compress_block(&corpus);
    let mut comp = lz4::Lz4Compressor::new();

    let mut c9_len: usize = 0;
    let mut c12_len: usize = 0;
    for level in 3..13u32 {
        let c = comp.compress_block_hc(&corpus, level);
        let d = lz4::decompress_block(&c, corpus.len()).unwrap();
        assert_bytes_eq(&d, &corpus);
        if level == 9 {
            c9_len = c.len();
        }
        if level == 12 {
            c12_len = c.len();
        }
    }
    assert(c9_len <= c_fast.len(), "HC level 9 beats or matches fast encoder");
    assert(c12_len <= c9_len + 64, "HC level 12 matches or beats level 9");

    // One-shot `compress_block_hc` on small & edge inputs (0, 1, 12, 13, 64, RLE).
    for len in [0usize, 1usize, 12usize, 13usize, 64usize] {
        let sub = corpus.as_slice()[0..len];
        let c9 = lz4::compress_block_hc(sub, 9);
        let d9 = lz4::decompress_block(&c9, len).unwrap();
        assert_bytes_eq(&d9, sub);
        let c12 = lz4::compress_block_hc(sub, 12);
        let d12 = lz4::decompress_block(&c12, len).unwrap();
        assert_bytes_eq(&d12, sub);
    }

    // Long RLE run through HC lazy & optimal.
    let mut zeros = Vector::<u8>::with_capacity(8192);
    zeros.resize_default(8192);
    let z9 = lz4::compress_block_hc(&zeros, 9);
    assert(z9.len() < 64, "HC -9 compresses 8 KiB zeros tightly");
    let dz9 = lz4::decompress_block(&z9, 8192).unwrap();
    assert_bytes_eq(&dz9, &zeros);
    let z12 = lz4::compress_block_hc(&zeros, 12);
    assert(z12.len() < 64, "HC -12 compresses 8 KiB zeros tightly");
    let dz12 = lz4::decompress_block(&z12, 8192).unwrap();
    assert_bytes_eq(&dz12, &zeros);
}

@test
fn block_external_dictionary_decoding() {
    // Construct a 70 KiB dictionary (last 64 KiB active) and a block referencing its tail.
    let mut dict = Vector::<u8>::with_capacity(70000);
    for i in 0..70000usize {
        dict.push((i * 29 + 3 & 0xFF) as u8);
    }
    // Hand-craft a valid LZ4 block: 2 literals "HI", match offset = 12 (10 bytes into dict + 2 in block) len 16,
    // followed by 5 trailing literals "WORLD".
    // At op = 2, offset = 12 -> dict_back = 10 -> copies dict[69990..70000] (10B), then block[0..6] (6B).
    let raw_blk: [u8; 11] = [0x2C, b'H', b'I', 12, 0, 0x50, b'W', b'O', b'R', b'L', b'D'];
    let mut out = Vector::<u8>::new();
    let n = lz4::decompress_block_with_dict(raw_blk, &dict, 1024, &mut out).unwrap();
    assert_eq(n, 23);

    let mut want = Vector::<u8>::new();
    want.push(b'H');
    want.push(b'I');
    want.extend_from_slice(dict.as_slice()[69990..70000]);
    for k in 0..6usize {
        let b = want[k];
        want.push(b);
    }
    want.extend_from_slice([b'W', b'O', b'R', b'L', b'D']);
    assert_bytes_eq(&out, &want);

    // Offset beyond 64 KiB window into truncated dict prefix must fail.
    let bad_blk: [u8; 5] = [0x00, 0xFF, 0xFF, 0x00, 0x00];
    let mut out2 = Vector::<u8>::new();
    assert(lz4::decompress_block_with_dict(bad_blk, &dict, 1024, &mut out2).is_err(), "oob dict offset rejected");
}

@test
fn frame_roundtrip_all_options_linked_skippable_and_concat() {
    let data = make_text_like_corpus(200 * 1024);

    // Default frame round-trip + empty frame.
    let empty: [u8; 0] = [];
    let ef = lz4::compress_frame(empty);
    let ed = lz4::decompress_frame(&ef).unwrap();
    assert_eq(ed.len(), 0);

    let f_def = lz4::compress_frame(&data);
    let d_def = lz4::decompress_frame(&f_def).unwrap();
    assert_bytes_eq(&d_def, &data);

    // Independent vs Linked across 64 KiB blocks, with block/content checksums, content_size, dict_id, HC.
    let mut opts_indep = lz4::FrameOptions::default_options();
    opts_indep.block_max_size = lz4::BlockMaxSize::Kb64;
    opts_indep.block_independent = true;
    opts_indep.block_checksum = true;
    opts_indep.content_checksum = true;
    opts_indep.content_size = Some(data.len() as u64);
    opts_indep.dict_id = Some(0xCAFEBABEu32);
    opts_indep.level = 1;

    let f_indep = lz4::compress_frame_with(&data, &opts_indep);
    let (hdr, hlen) = lz4::decode_frame_header(&f_indep).unwrap();
    assert_eq(hdr.block_max_size, lz4::BlockMaxSize::Kb64);
    assert(hdr.block_independent);
    assert(hdr.block_checksum);
    assert(hdr.content_checksum);
    assert_eq(hdr.content_size.unwrap(), data.len() as u64);
    assert_eq(hdr.dict_id.unwrap(), 0xCAFEBABEu32);
    assert_eq(hlen, 19);
    let d_indep = lz4::decompress_frame(&f_indep).unwrap();
    assert_bytes_eq(&d_indep, &data);

    // Linked blocks (`B.Indep = 0`) across 64 KiB boundary where block 1 repeats block 0's random tail.
    let cross = make_prng_bytes(65536, 0xA1B2C3D4E5F60718u64);
    let tail_copy = cross.as_slice()[64000..65536];
    let mut cross_full = Vector::<u8>::with_capacity(65536 + 1536 * 4);
    cross_full.extend_from_slice(&cross);
    for _ in 0..4usize {
        cross_full.extend_from_slice(tail_copy);
    }

    let mut opts_link = lz4::FrameOptions::default_options();
    opts_link.block_max_size = lz4::BlockMaxSize::Kb64;
    opts_link.block_independent = false;
    opts_link.block_checksum = true;
    opts_link.content_checksum = true;
    opts_link.content_size = Some(cross_full.len() as u64);
    opts_link.level = 1;

    let f_link = lz4::compress_frame_with(&cross_full, &opts_link);
    let d_link = lz4::decompress_frame(&f_link).unwrap();
    assert_bytes_eq(&d_link, &cross_full);

    // Linked HC level 9.
    opts_link.level = 9;
    let f_link_hc = lz4::compress_frame_with(&cross_full, &opts_link);
    let d_link_hc = lz4::decompress_frame(&f_link_hc).unwrap();
    assert_bytes_eq(&d_link_hc, &cross_full);
    assert(f_link_hc.len() < cross_full.len(), "linked HC compresses cross-block history");

    // Incompressible frame exercises uncompressed block flag (`0x80000000`).
    let rnd = make_prng_bytes(80000, 0x5555AAAA1111EEEEu64);
    let mut opts_rnd = opts_indep;
    opts_rnd.content_size = Some(rnd.len() as u64);
    let f_rnd2 = lz4::compress_frame_with(&rnd, &opts_rnd);
    let d_rnd2 = lz4::decompress_frame(&f_rnd2).unwrap();
    assert_bytes_eq(&d_rnd2, &rnd);

    // Skippable frames + concatenated multi-frame stream.
    let mut concat = Vector::<u8>::new();
    // Leading skippable frame (`0x184D2A50`, 5 bytes payload).
    endian::append_le::<u32>(&mut concat, lz4::LZ4F_SKIPPABLE_MAGIC_MIN);
    endian::append_le::<u32>(&mut concat, 5u32);
    concat.extend_from_slice([1, 2, 3, 4, 5]);
    // Frame 1.
    let p1 = make_text_like_corpus(4096);
    let def_opts = lz4::FrameOptions::default_options();
    lz4::compress_frame_into(&p1, &def_opts, &mut concat);
    // Middle skippable frame (`0x184D2A5F`, 0 bytes payload).
    endian::append_le::<u32>(&mut concat, lz4::LZ4F_SKIPPABLE_MAGIC_MAX);
    endian::append_le::<u32>(&mut concat, 0u32);
    // Frame 2 (no content checksum, linked, HC level 6).
    let p2 = make_text_like_corpus(70000);
    let mut o2 = lz4::FrameOptions::default_options();
    o2.block_max_size = lz4::BlockMaxSize::Kb64;
    o2.block_independent = false;
    o2.content_checksum = false;
    o2.level = 6;
    lz4::compress_frame_into(&p2, &o2, &mut concat);

    let dec_concat = lz4::decompress_frame(&concat).unwrap();
    let mut want_concat = Vector::<u8>::with_capacity(p1.len() + p2.len());
    want_concat.extend_from_slice(&p1);
    want_concat.extend_from_slice(&p2);
    assert_bytes_eq(&dec_concat, &want_concat);
}

@test
fn frame_parallel_is_bit_exact_with_serial() {
    let data = make_text_like_corpus(320 * 1024);

    // Fast independent multi-block (5 x 64 KiB blocks) with block + content checksums.
    let mut opts = lz4::FrameOptions::default_options();
    opts.block_max_size = lz4::BlockMaxSize::Kb64;
    opts.block_independent = true;
    opts.block_checksum = true;
    opts.content_checksum = true;
    opts.content_size = Some(data.len() as u64);
    opts.level = 1;

    let serial = lz4::compress_frame_with(&data, &opts);
    let par = lz4::compress_frame_parallel(&data, &opts);
    assert_bytes_eq(&par, &serial);
    let d_par = lz4::decompress_frame(&par).unwrap();
    assert_bytes_eq(&d_par, &data);

    // HC level 9 multi-block parallel vs serial bit-exact.
    opts.level = 9;
    let serial_hc = lz4::compress_frame_with(&data, &opts);
    let par_hc = lz4::compress_frame_parallel(&data, &opts);
    assert_bytes_eq(&par_hc, &serial_hc);
    let d_par_hc = lz4::decompress_frame(&par_hc).unwrap();
    assert_bytes_eq(&d_par_hc, &data);

    // Fallback paths: linked blocks and < 2 * block_size.
    opts.block_independent = false;
    opts.level = 1;
    let par_link = lz4::compress_frame_parallel(&data, &opts);
    let d_par_link = lz4::decompress_frame(&par_link).unwrap();
    assert_bytes_eq(&d_par_link, &data);

    let small = data.as_slice()[0..1000];
    let mut opts_small = lz4::FrameOptions::default_options();
    opts_small.block_max_size = lz4::BlockMaxSize::Kb64;
    let par_small = lz4::compress_frame_parallel(small, &opts_small);
    let d_par_small = lz4::decompress_frame(&par_small).unwrap();
    assert_bytes_eq(&d_par_small, small);
    rt::shutdown();
}

@test
fn streaming_encoder_and_decoder_chunked_roundtrip() {
    let data = make_text_like_corpus(150 * 1024);

    // Test both independent and linked streaming with small partial writes & reads (1B..4KB).
    for mode in 0..2usize {
        let mut opts = lz4::FrameOptions::default_options();
        opts.block_max_size = lz4::BlockMaxSize::Kb64;
        opts.block_independent = mode == 0;
        opts.block_checksum = true;
        opts.content_checksum = true;
        opts.level = if mode == 0 {
            1
        } else {
            6
        };

        let mut enc = lz4::Lz4Encoder::<ChunkedWriter>::with_options(ChunkedWriter::new(137), opts);
        let mut pos: usize = 0;
        let write_steps: [usize; 5] = [1, 7, 64, 1021, 4096];
        let mut step_idx: usize = 0;
        while pos < data.len() {
            let mut take = write_steps[step_idx % 5];
            step_idx += 1;
            if pos + take > data.len() {
                take = data.len() - pos;
            }
            let wn = enc.write(data.as_slice()[pos..pos + take]).unwrap();
            assert_eq(wn, take);
            pos += take;
            if step_idx == 10 {
                enc.flush().unwrap();
            }
        }
        let cw = enc.finish().unwrap();

        // One-shot decode matches streaming encode.
        let one_shot = lz4::decompress_frame(&cw.buf).unwrap();
        assert_bytes_eq(&one_shot, &data);

        // Streaming decode with tiny 13-byte underlying reader & 19-byte caller buffer.
        let mut dec = lz4::Lz4Decoder::<ChunkedReader>::new(ChunkedReader::new(cw.buf.clone(), 13));
        let out = read_all_chunked(&mut dec, 19).unwrap();
        assert_bytes_eq(&out, &data);
        let _inner = dec.into_inner();
    }

    // Empty streaming encode -> streaming decode (1-byte chunks).
    let enc_empty = lz4::Lz4Encoder::<ChunkedWriter>::new(ChunkedWriter::new(1));
    let cw_empty = enc_empty.finish().unwrap();
    let mut dec_empty = lz4::Lz4Decoder::<ChunkedReader>::new(ChunkedReader::new(cw_empty.buf.clone(), 1));
    let out_empty = read_all_chunked(&mut dec_empty, 1).unwrap();
    assert_eq(out_empty.len(), 0);
}

@test
fn reference_lz4_cli_golden_interop() {
    // Golden frames generated by `/opt/homebrew/bin/lz4 v1.11.1`.
    let golden_empty: [u8; 15] = [4, 34, 77, 24, 100, 64, 167, 0, 0, 0, 0, 5, 93, 204, 2];
    assert_eq(lz4::decompress_frame(golden_empty).unwrap().len(), 0);

    let unit = "Hello, Super-C LZ4 Frame interop! ";
    let mut want_hello = Vector::<u8>::with_capacity(272);
    for _ in 0..8usize {
        want_hello.extend_from_slice(unsafe Slice::<u8> { ptr: unit.ptr(), len: unit.len() });
    }

    // `lz4 -1`
    let golden_fast: [u8; 64] = [
        4,
        34,
        77,
        24,
        100,
        64,
        167,
        45,
        0,
        0,
        0,
        255,
        19,
        72,
        101,
        108,
        108,
        111,
        44,
        32,
        83,
        117,
        112,
        101,
        114,
        45,
        67,
        32,
        76,
        90,
        52,
        32,
        70,
        114,
        97,
        109,
        101,
        32,
        105,
        110,
        116,
        101,
        114,
        111,
        112,
        33,
        32,
        34,
        0,
        214,
        80,
        114,
        111,
        112,
        33,
        32,
        0,
        0,
        0,
        0,
        170,
        30,
        99,
        111,
    ];
    let dfast = lz4::decompress_frame(golden_fast).unwrap();
    assert_bytes_eq(&dfast, &want_hello);

    // `lz4 -9 -BX` (HC + block checksum + content checksum)
    let golden_hc9_bck: [u8; 68] = [
        4,
        34,
        77,
        24,
        116,
        64,
        189,
        45,
        0,
        0,
        0,
        255,
        19,
        72,
        101,
        108,
        108,
        111,
        44,
        32,
        83,
        117,
        112,
        101,
        114,
        45,
        67,
        32,
        76,
        90,
        52,
        32,
        70,
        114,
        97,
        109,
        101,
        32,
        105,
        110,
        116,
        101,
        114,
        111,
        112,
        33,
        32,
        34,
        0,
        214,
        80,
        114,
        111,
        112,
        33,
        32,
        171,
        122,
        201,
        233,
        0,
        0,
        0,
        0,
        170,
        30,
        99,
        111,
    ];
    let dhc9 = lz4::decompress_frame(golden_hc9_bck).unwrap();
    assert_bytes_eq(&dhc9, &want_hello);

    // `lz4 -1 --no-frame-crc`
    let golden_nocrc: [u8; 60] = [
        4,
        34,
        77,
        24,
        96,
        64,
        130,
        45,
        0,
        0,
        0,
        255,
        19,
        72,
        101,
        108,
        108,
        111,
        44,
        32,
        83,
        117,
        112,
        101,
        114,
        45,
        67,
        32,
        76,
        90,
        52,
        32,
        70,
        114,
        97,
        109,
        101,
        32,
        105,
        110,
        116,
        101,
        114,
        111,
        112,
        33,
        32,
        34,
        0,
        214,
        80,
        114,
        111,
        112,
        33,
        32,
        0,
        0,
        0,
        0,
    ];
    let dnocrc = lz4::decompress_frame(golden_nocrc).unwrap();
    assert_bytes_eq(&dnocrc, &want_hello);

    // `lz4 -1 --content-size -BX`
    let golden_csize_bck: [u8; 76] = [
        4,
        34,
        77,
        24,
        124,
        64,
        16,
        1,
        0,
        0,
        0,
        0,
        0,
        0,
        208,
        45,
        0,
        0,
        0,
        255,
        19,
        72,
        101,
        108,
        108,
        111,
        44,
        32,
        83,
        117,
        112,
        101,
        114,
        45,
        67,
        32,
        76,
        90,
        52,
        32,
        70,
        114,
        97,
        109,
        101,
        32,
        105,
        110,
        116,
        101,
        114,
        111,
        112,
        33,
        32,
        34,
        0,
        214,
        80,
        114,
        111,
        112,
        33,
        32,
        171,
        122,
        201,
        233,
        0,
        0,
        0,
        0,
        170,
        30,
        99,
        111,
    ];
    let dcsize = lz4::decompress_frame(golden_csize_bck).unwrap();
    assert_bytes_eq(&dcsize, &want_hello);

    // Streaming `Lz4Decoder` decodes golden vector byte-by-byte.
    let mut gv = Vector::<u8>::new();
    gv.extend_from_slice(golden_csize_bck);
    let mut dec = lz4::Lz4Decoder::<ChunkedReader>::new(ChunkedReader::new(gv, 1));
    let dstream = read_all_chunked(&mut dec, 3).unwrap();
    assert_bytes_eq(&dstream, &want_hello);
}

@test
fn adversarial_and_malformed_inputs_rejected() {
    // --- Malformed blocks ---
    // Truncated literal length continuation.
    let trunc_lit: [u8; 2] = [0xF0, 0xFF];
    assert(lz4::decompress_block(trunc_lit, 300).is_err());

    // Overflow literal length (exceeds max_out).
    let mut ovf_lit = Vector::<u8>::new();
    ovf_lit.push(0xF0);
    for _ in 0..10usize {
        ovf_lit.push(0xFF);
    }
    let e_ovf = lz4::decompress_block(&ovf_lit, 64).unwrap_err();
    assert_eq(e_ovf.kind, cerr::CompressErrorKind::OutputLimitExceeded);

    // Zero offset.
    let zero_off: [u8; 4] = [0x10, b'A', 0x00, 0x00];
    assert_eq(lz4::decompress_block(zero_off, 10).unwrap_err().kind, cerr::CompressErrorKind::CorruptData);

    // Out-of-window offset (offset 5 when only 2 bytes written).
    let oob_off: [u8; 5] = [0x20, b'A', b'B', 5, 0];
    assert_eq(lz4::decompress_block(oob_off, 10).unwrap_err().kind, cerr::CompressErrorKind::CorruptData);

    // Truncated match length continuation.
    let trunc_ml: [u8; 5] = [0x1F, b'A', 1, 0, 0xFF];
    assert_eq(lz4::decompress_block(trunc_ml, 500).unwrap_err().kind, cerr::CompressErrorKind::UnexpectedEof);

    // Output limit exceeded on valid match.
    let big_rle: [u8; 5] = [0x1F, b'X', 1, 0, 50]; // 1 + 19 + 50 = 70 bytes
    let mut out = Vector::<u8>::new();
    out.push(0xEE); // verify error restores prior length
    let e_lim = lz4::decompress_block_with_limits(big_rle, 32, &mut out).unwrap_err();
    assert_eq(e_lim.kind, cerr::CompressErrorKind::OutputLimitExceeded);
    assert_eq(out.len(), 1);
    assert_eq(out[0], 0xEE);

    // --- Malformed frames ---
    let empty: [u8; 0] = [];
    assert_eq(lz4::decompress_frame(empty).unwrap_err().kind, cerr::CompressErrorKind::UnexpectedEof);

    // Bad magic.
    let bad_magic: [u8; 8] = [0xDE, 0xAD, 0xBE, 0xEF, 0x64, 0x40, 0xA7, 0x00];
    assert_eq(lz4::decompress_frame(bad_magic).unwrap_err().kind, cerr::CompressErrorKind::InvalidHeader);

    // Build a valid frame with block checksum + content checksum + content size, then flip each field.
    let payload = make_text_like_corpus(4096);
    let mut opts = lz4::FrameOptions::default_options();
    opts.block_checksum = true;
    opts.content_checksum = true;
    opts.content_size = Some(payload.len() as u64);
    let valid = lz4::compress_frame_with(&payload, &opts);

    // Bad header checksum (`HC` at byte 14).
    let mut bad_hc = valid.clone();
    bad_hc[14] ^= 0x01;
    assert_eq(lz4::decompress_frame(&bad_hc).unwrap_err().kind, cerr::CompressErrorKind::InvalidHeader);

    // Reserved FLG bit set.
    let mut bad_flg = valid.clone();
    bad_flg[4] |= 0x02;
    assert_eq(lz4::decompress_frame(&bad_flg).unwrap_err().kind, cerr::CompressErrorKind::InvalidHeader);

    // Bad content checksum (last byte).
    let mut bad_cck = valid.clone();
    let last = bad_cck.len() - 1;
    bad_cck[last] ^= 0xFF;
    assert_eq(lz4::decompress_frame(&bad_cck).unwrap_err().kind, cerr::CompressErrorKind::ChecksumMismatch);

    // Bad block checksum (4 bytes before EndMark + content checksum = last - 8).
    let mut bad_bck = valid.clone();
    let bck_idx = bad_bck.len() - 9;
    bad_bck[bck_idx] ^= 0x01;
    assert_eq(lz4::decompress_frame(&bad_bck).unwrap_err().kind, cerr::CompressErrorKind::ChecksumMismatch);

    // Truncated frame at every prefix length of a short valid frame.
    let short_valid = lz4::compress_frame([b'a', b'b', b'c', b'd']);
    for cut in 0..short_valid.len() {
        assert(lz4::decompress_frame(short_valid.as_slice()[0..cut]).is_err());
    }

    // `DecodeLimits` enforced both in one-shot and streaming `Lz4Decoder`.
    let e_flim = lz4::decompress_frame_with(&valid, cerr::DecodeLimits::with_max_output(1024)).unwrap_err();
    assert_eq(e_flim.kind, cerr::CompressErrorKind::OutputLimitExceeded);

    let mut dec_lim = lz4::Lz4Decoder::<ChunkedReader>::with_limits(
        ChunkedReader::new(valid.clone(), 64),
        cerr::DecodeLimits::with_max_output(1024),
    );
    let e_slim = read_all_chunked(&mut dec_lim, 64).unwrap_err();
    assert_eq(e_slim.kind, LimitExceeded);
}
