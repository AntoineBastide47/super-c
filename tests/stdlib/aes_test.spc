// std::crypto::aes against FIPS 197 (AES-128, AES-256) and NIST SP 800-38D (AES-128-GCM, AES-256-GCM)
// test vectors, verifying hardware-accelerated (AES-NI/PCLMULQDQ or FEAT_AES/FEAT_PMULL) and proved
// constant-time portable paths agree across lengths, boundaries, and tamper checks.
import std::crypto::secret as *;
import std::crypto::aes as aes;

const fn hex_nibble(c: u8) u8 {
    if c >= b'0' && c <= b'9' {
        return c - b'0';
    }
    if c >= b'a' && c <= b'f' {
        return c - b'a' + 10;
    }
    return c - b'A' + 10;
}

fn from_hex(s: str) Vector<u8> {
    let n = s.len() / 2;
    let mut v = Vector::<u8>::with_capacity(n);
    for i in 0..n {
        v.push(hex_nibble(s.byte_at(i * 2)) << 4 | hex_nibble(s.byte_at(i * 2 + 1)));
    }
    return v;
}

fn to_hex_secret(bs: []Secret<u8>) String {
    let digits = "0123456789abcdef";
    let mut s = String::new();
    for i in 0..bs.len() {
        let b = bs[i].declassify();
        s.push_byte(digits.byte_at((b >> 4) as usize));
        s.push_byte(digits.byte_at((b & 15) as usize));
    }
    return s;
}

fn secret_vec(hex: str) Vector<Secret<u8>> {
    let raw = from_hex(hex);
    let mut v = Vector::<Secret<u8>>::with_capacity(raw.len());
    for i in 0..raw.len() {
        v.push(Secret::new(raw[i]));
    }
    return v;
}

fn secret16(hex: str) [Secret<u8>; 16] {
    let raw = from_hex(hex);
    assert_eq(raw.len(), 16usize);
    let mut out: [Secret<u8>; 16] = [Secret::new(0u8); 16];
    for i in 0..16usize {
        out[i] = Secret::new(raw[i]);
    }
    return out;
}

fn secret32(hex: str) [Secret<u8>; 32] {
    let raw = from_hex(hex);
    assert_eq(raw.len(), 32usize);
    let mut out: [Secret<u8>; 32] = [Secret::new(0u8); 32];
    for i in 0..32usize {
        out[i] = Secret::new(raw[i]);
    }
    return out;
}

fn bytes12(hex: str) [u8; 12] {
    let raw = from_hex(hex);
    assert_eq(raw.len(), 12usize);
    let mut out: [u8; 12] = [0; 12];
    for i in 0..12usize {
        out[i] = raw[i];
    }
    return out;
}

fn check_gcm_128(key_h: str, iv_h: str, aad_h: str, pt_h: str, ct_h: str, tag_h: str) {
    let key = secret16(key_h);
    let iv = bytes12(iv_h);
    let aad = secret_vec(aad_h);
    let pt = secret_vec(pt_h);
    let mut ct_hw = Vector::<Secret<u8>>::with_capacity(pt.len());
    let mut ct_sw = Vector::<Secret<u8>>::with_capacity(pt.len());
    for _ in 0..pt.len() {
        ct_hw.push(Secret::new(0u8));
        ct_sw.push(Secret::new(0u8));
    }
    assert_eq(ct_hw.len(), pt.len());
    assert_eq(ct_sw.len(), pt.len());
    let tag_hw = aes::aes128_gcm_seal(key, iv, &aad, &pt, &mut ct_hw);
    let tag_sw = aes::aes128_gcm_seal_portable(key, iv, &aad, &pt, &mut ct_sw);
    assert_eq(to_hex_secret(&ct_hw).as_str(), ct_h);
    assert_eq(to_hex_secret(&ct_sw).as_str(), ct_h);
    assert_eq(to_hex_secret(tag_hw[0..]).as_str(), tag_h);
    assert_eq(to_hex_secret(tag_sw[0..]).as_str(), tag_h);

    let mut out_hw = Vector::<Secret<u8>>::with_capacity(pt.len());
    let mut out_sw = Vector::<Secret<u8>>::with_capacity(pt.len());
    for _ in 0..pt.len() {
        out_hw.push(Secret::new(0xA5u8));
        out_sw.push(Secret::new(0xA5u8));
    }
    assert_eq(out_hw.len(), ct_hw.len());
    assert_eq(out_sw.len(), ct_sw.len());
    assert(aes::aes128_gcm_open(key, iv, &aad, &ct_hw, tag_hw, &mut out_hw), "hw open");
    assert(aes::aes128_gcm_open_portable(key, iv, &aad, &ct_sw, tag_sw, &mut out_sw), "sw open");
    assert_eq(to_hex_secret(&out_hw).as_str(), pt_h);
    assert_eq(to_hex_secret(&out_sw).as_str(), pt_h);

    // Flipping a tag bit rejects and leaves plaintext untouched.
    let mut bad_tag = tag_hw;
    bad_tag[15] = bad_tag[15] ^ Secret::new(1u8);
    let mut untouched = Vector::<Secret<u8>>::with_capacity(pt.len());
    for _ in 0..pt.len() {
        untouched.push(Secret::new(0x5Au8));
    }
    assert_eq(untouched.len(), ct_hw.len());
    assert_eq(untouched.len(), ct_sw.len());
    assert(!aes::aes128_gcm_open(key, iv, &aad, &ct_hw, bad_tag, &mut untouched), "hw rejects bad tag");
    assert(!aes::aes128_gcm_open_portable(key, iv, &aad, &ct_sw, bad_tag, &mut untouched), "sw rejects bad tag");
    for i in 0..untouched.len() {
        assert_eq(untouched[i].declassify(), 0x5Au8);
    }
}

fn check_gcm_256(key_h: str, iv_h: str, aad_h: str, pt_h: str, ct_h: str, tag_h: str) {
    let key = secret32(key_h);
    let iv = bytes12(iv_h);
    let aad = secret_vec(aad_h);
    let pt = secret_vec(pt_h);
    let mut ct_hw = Vector::<Secret<u8>>::with_capacity(pt.len());
    let mut ct_sw = Vector::<Secret<u8>>::with_capacity(pt.len());
    for _ in 0..pt.len() {
        ct_hw.push(Secret::new(0u8));
        ct_sw.push(Secret::new(0u8));
    }
    assert_eq(ct_hw.len(), pt.len());
    assert_eq(ct_sw.len(), pt.len());
    let tag_hw = aes::aes256_gcm_seal(key, iv, &aad, &pt, &mut ct_hw);
    let tag_sw = aes::aes256_gcm_seal_portable(key, iv, &aad, &pt, &mut ct_sw);
    assert_eq(to_hex_secret(&ct_hw).as_str(), ct_h);
    assert_eq(to_hex_secret(&ct_sw).as_str(), ct_h);
    assert_eq(to_hex_secret(tag_hw[0..]).as_str(), tag_h);
    assert_eq(to_hex_secret(tag_sw[0..]).as_str(), tag_h);

    let mut out_hw = Vector::<Secret<u8>>::with_capacity(pt.len());
    let mut out_sw = Vector::<Secret<u8>>::with_capacity(pt.len());
    for _ in 0..pt.len() {
        out_hw.push(Secret::new(0xA5u8));
        out_sw.push(Secret::new(0xA5u8));
    }
    assert_eq(out_hw.len(), ct_hw.len());
    assert_eq(out_sw.len(), ct_sw.len());
    assert(aes::aes256_gcm_open(key, iv, &aad, &ct_hw, tag_hw, &mut out_hw), "hw open");
    assert(aes::aes256_gcm_open_portable(key, iv, &aad, &ct_sw, tag_sw, &mut out_sw), "sw open");
    assert_eq(to_hex_secret(&out_hw).as_str(), pt_h);
    assert_eq(to_hex_secret(&out_sw).as_str(), pt_h);

    let mut bad_tag = tag_hw;
    bad_tag[0] = bad_tag[0] ^ Secret::new(0x80u8);
    let mut untouched = Vector::<Secret<u8>>::with_capacity(pt.len());
    for _ in 0..pt.len() {
        untouched.push(Secret::new(0x3Cu8));
    }
    assert_eq(untouched.len(), ct_hw.len());
    assert(!aes::aes256_gcm_open(key, iv, &aad, &ct_hw, bad_tag, &mut untouched), "hw rejects bad tag");
    for i in 0..untouched.len() {
        assert_eq(untouched[i].declassify(), 0x3Cu8);
    }
}

@test
fn fips_197_block_vectors() {
    // Appendix B: AES-128
    let kb = secret16("2b7e151628aed2a6abf7158809cf4f3c");
    let pb = secret16("3243f6a8885a308d313198a2e0370734");
    let cb = aes::aes128_encrypt_block(kb, pb);
    let cb_sw = aes::aes128_encrypt_block_portable(kb, pb);
    assert_eq(to_hex_secret(cb[0..]).as_str(), "3925841d02dc09fbdc118597196a0b32");
    assert_eq(to_hex_secret(cb_sw[0..]).as_str(), "3925841d02dc09fbdc118597196a0b32");
    assert_eq(to_hex_secret(aes::aes128_decrypt_block(kb, cb)[0..]).as_str(), "3243f6a8885a308d313198a2e0370734");
    assert_eq(
        to_hex_secret(aes::aes128_decrypt_block_portable(kb, cb)[0..]).as_str(),
        "3243f6a8885a308d313198a2e0370734",
    );

    // Appendix C.1: AES-128
    let k1 = secret16("000102030405060708090a0b0c0d0e0f");
    let p1 = secret16("00112233445566778899aabbccddeeff");
    let c1 = aes::aes128_encrypt_block(k1, p1);
    let c1_sw = aes::aes128_encrypt_block_portable(k1, p1);
    assert_eq(to_hex_secret(c1[0..]).as_str(), "69c4e0d86a7b0430d8cdb78070b4c55a");
    assert_eq(to_hex_secret(c1_sw[0..]).as_str(), "69c4e0d86a7b0430d8cdb78070b4c55a");
    assert_eq(to_hex_secret(aes::aes128_decrypt_block(k1, c1)[0..]).as_str(), "00112233445566778899aabbccddeeff");
    assert_eq(
        to_hex_secret(aes::aes128_decrypt_block_portable(k1, c1)[0..]).as_str(),
        "00112233445566778899aabbccddeeff",
    );

    // Appendix C.3: AES-256
    let k3 = secret32("000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f");
    let c3 = aes::aes256_encrypt_block(k3, p1);
    let c3_sw = aes::aes256_encrypt_block_portable(k3, p1);
    assert_eq(to_hex_secret(c3[0..]).as_str(), "8ea2b7ca516745bfeafc49904b496089");
    assert_eq(to_hex_secret(c3_sw[0..]).as_str(), "8ea2b7ca516745bfeafc49904b496089");
    assert_eq(to_hex_secret(aes::aes256_decrypt_block(k3, c3)[0..]).as_str(), "00112233445566778899aabbccddeeff");
    assert_eq(
        to_hex_secret(aes::aes256_decrypt_block_portable(k3, c3)[0..]).as_str(),
        "00112233445566778899aabbccddeeff",
    );
}

@test
fn nist_sp_800_38d_gcm_128_vectors() {
    // Test Case 1: empty plaintext, empty AAD
    check_gcm_128(
        "00000000000000000000000000000000",
        "000000000000000000000000",
        "",
        "",
        "",
        "58e2fccefa7e3061367f1d57a4e7455a",
    );
    // Test Case 2: 16-byte zero plaintext, empty AAD
    check_gcm_128(
        "00000000000000000000000000000000",
        "000000000000000000000000",
        "",
        "00000000000000000000000000000000",
        "0388dace60b6a392f328c2b971b2fe78",
        "ab6e47d42cec13bdf53a67b21257bddf",
    );
    // Test Case 3: 64-byte plaintext, empty AAD
    check_gcm_128(
        "feffe9928665731c6d6a8f9467308308",
        "cafebabefacedbaddecaf888",
        "",
        "d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a721c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b391aafd255",
        "42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e091473f5985",
        "4d5c2af327cd64a62cf35abd2ba6fab4",
    );
    // Test Case 4: 60-byte plaintext, 20-byte AAD (both non-block-aligned)
    check_gcm_128(
        "feffe9928665731c6d6a8f9467308308",
        "cafebabefacedbaddecaf888",
        "feedfacedeadbeeffeedfacedeadbeefabaddad2",
        "d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a721c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b39",
        "42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e091",
        "5bc94fbc3221a5db94fae95ae7121a47",
    );
}

@test
fn nist_sp_800_38d_gcm_256_vectors() {
    // Test Case 13: empty plaintext, empty AAD
    check_gcm_256(
        "0000000000000000000000000000000000000000000000000000000000000000",
        "000000000000000000000000",
        "",
        "",
        "",
        "530f8afbc74536b9a963b4f1c4cb738b",
    );
    // Test Case 14: 16-byte zero plaintext, empty AAD
    check_gcm_256(
        "0000000000000000000000000000000000000000000000000000000000000000",
        "000000000000000000000000",
        "",
        "00000000000000000000000000000000",
        "cea7403d4d606b6e074ec5d3baf39d18",
        "d0d1c8a799996bf0265b98b5d48ab919",
    );
    // Test Case 15: 64-byte plaintext, empty AAD
    check_gcm_256(
        "feffe9928665731c6d6a8f9467308308feffe9928665731c6d6a8f9467308308",
        "cafebabefacedbaddecaf888",
        "",
        "d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a721c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b391aafd255",
        "522dc1f099567d07f47f37a32a84427d643a8cdcbfe5c0c97598a2bd2555d1aa8cb08e48590dbb3da7b08b1056828838c5f61e6393ba7a0abcc9f662898015ad",
        "b094dac5d93471bdec1a502270e3cc6c",
    );
    // Test Case 16: 60-byte plaintext, 20-byte AAD
    check_gcm_256(
        "feffe9928665731c6d6a8f9467308308feffe9928665731c6d6a8f9467308308",
        "cafebabefacedbaddecaf888",
        "feedfacedeadbeeffeedfacedeadbeefabaddad2",
        "d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a721c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b39",
        "522dc1f099567d07f47f37a32a84427d643a8cdcbfe5c0c97598a2bd2555d1aa8cb08e48590dbb3da7b08b1056828838c5f61e6393ba7a0abcc9f662",
        "76fc6ece0f4e1768cddf8853bb2d551b",
    );
}

@test
fn hardware_and_portable_agree_across_lengths() {
    let key128 = secret16("0f1e2d3c4b5a69788796a5b4c3d2e1f0");
    let key256 = secret32("0f1e2d3c4b5a69788796a5b4c3d2e1f0112233445566778899aabbccddeeff00");
    let iv = bytes12("102030405060708090a0b0c0");
    let lengths: [usize; 8] = [0, 1, 15, 16, 17, 31, 32, 100];
    for i in 0..8usize {
        let n = lengths[i];
        let mut aad = Vector::<Secret<u8>>::with_capacity(n);
        let mut pt = Vector::<Secret<u8>>::with_capacity(n);
        let mut ct_hw = Vector::<Secret<u8>>::with_capacity(n);
        let mut ct_sw = Vector::<Secret<u8>>::with_capacity(n);
        let mut out = Vector::<Secret<u8>>::with_capacity(n);
        for j in 0..n {
            aad.push(Secret::new((j * 3 + 5) as u8));
            pt.push(Secret::new((j * 7 + 11) as u8));
            ct_hw.push(Secret::new(0u8));
            ct_sw.push(Secret::new(0u8));
            out.push(Secret::new(0u8));
        }
        assert_eq(ct_hw.len(), pt.len());
        assert_eq(ct_sw.len(), pt.len());
        assert_eq(out.len(), ct_hw.len());
        let t1 = aes::aes128_gcm_seal(key128, iv, &aad, &pt, &mut ct_hw);
        let t2 = aes::aes128_gcm_seal_portable(key128, iv, &aad, &pt, &mut ct_sw);
        assert_eq(to_hex_secret(&ct_hw).as_str(), to_hex_secret(&ct_sw).as_str());
        assert_eq(to_hex_secret(t1[0..]).as_str(), to_hex_secret(t2[0..]).as_str());
        assert(aes::aes128_gcm_open(key128, iv, &aad, &ct_hw, t1, &mut out), "128 open");
        assert_eq(to_hex_secret(&out).as_str(), to_hex_secret(&pt).as_str());

        let t3 = aes::aes256_gcm_seal(key256, iv, &aad, &pt, &mut ct_hw);
        let t4 = aes::aes256_gcm_seal_portable(key256, iv, &aad, &pt, &mut ct_sw);
        assert_eq(to_hex_secret(&ct_hw).as_str(), to_hex_secret(&ct_sw).as_str());
        assert_eq(to_hex_secret(t3[0..]).as_str(), to_hex_secret(t4[0..]).as_str());
        assert(aes::aes256_gcm_open(key256, iv, &aad, &ct_hw, t3, &mut out), "256 open");
        assert_eq(to_hex_secret(&out).as_str(), to_hex_secret(&pt).as_str());
    }
}
