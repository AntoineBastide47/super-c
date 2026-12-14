// AES-128, AES-256 (FIPS 197) and AES-GCM (NIST SP 800-38D), proved: every entry point meets the
// standard's specification and runs in constant time on keys, blocks, plaintexts, ciphertexts, AAD and
// tags. Hardware AES-NI / PCLMULQDQ (x86-64 `x86-64-v2+` and above) and FEAT_AES / FEAT_PMULL (arm64)
// are used automatically when the CPU supports them; `_portable` runs the proved software path.
// Import with `import std::crypto::aes;`.

import std::cpu;
import std::cpu::detect;
import std::crypto::secret as *;
import std::spec::seq as *;

/// The values of a 32-byte secret key.
pub spec fn bytes32(x: [Secret<u8>; 32]) [u8; 32] {
    return [
        x[0].value(),
        x[1].value(),
        x[2].value(),
        x[3].value(),
        x[4].value(),
        x[5].value(),
        x[6].value(),
        x[7].value(),
        x[8].value(),
        x[9].value(),
        x[10].value(),
        x[11].value(),
        x[12].value(),
        x[13].value(),
        x[14].value(),
        x[15].value(),
        x[16].value(),
        x[17].value(),
        x[18].value(),
        x[19].value(),
        x[20].value(),
        x[21].value(),
        x[22].value(),
        x[23].value(),
        x[24].value(),
        x[25].value(),
        x[26].value(),
        x[27].value(),
        x[28].value(),
        x[29].value(),
        x[30].value(),
        x[31].value(),
    ];
}

// ---- FIPS 197 Key Expansion specifications ----

// Next 16-byte round key for AES-128 from the previous round key and round constant `rc`.
@opaque
pub spec fn key_step_128(p: [u8; 16], rc: u8) [u8; 16] {
    let w0 = p[0] ^ aes_sbox(p[13]) ^ rc;
    let w1 = p[1] ^ aes_sbox(p[14]);
    let w2 = p[2] ^ aes_sbox(p[15]);
    let w3 = p[3] ^ aes_sbox(p[12]);
    let w4 = p[4] ^ w0;
    let w5 = p[5] ^ w1;
    let w6 = p[6] ^ w2;
    let w7 = p[7] ^ w3;
    let w8 = p[8] ^ w4;
    let w9 = p[9] ^ w5;
    let w10 = p[10] ^ w6;
    let w11 = p[11] ^ w7;
    let w12 = p[12] ^ w8;
    let w13 = p[13] ^ w9;
    let w14 = p[14] ^ w10;
    let w15 = p[15] ^ w11;
    return [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15];
}

/// FIPS 197 AES-128 key schedule: 11 round keys from a 16-byte key.
@opaque
pub spec fn key_expand_128(key: [u8; 16]) [[u8; 16]; 11] {
    let k0 = key;
    let k1 = key_step_128(k0, 0x01);
    let k2 = key_step_128(k1, 0x02);
    let k3 = key_step_128(k2, 0x04);
    let k4 = key_step_128(k3, 0x08);
    let k5 = key_step_128(k4, 0x10);
    let k6 = key_step_128(k5, 0x20);
    let k7 = key_step_128(k6, 0x40);
    let k8 = key_step_128(k7, 0x80);
    let k9 = key_step_128(k8, 0x1b);
    let k10 = key_step_128(k9, 0x36);
    return [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10];
}

// Even round key for AES-256 (`i mod 8 == 0`): `SubWord(RotWord(prev1[12..16])) ^ rc` XOR `prev2`.
@opaque
pub spec fn key_step_256_even(prev2: [u8; 16], prev1: [u8; 16], rc: u8) [u8; 16] {
    let w0 = prev2[0] ^ aes_sbox(prev1[13]) ^ rc;
    let w1 = prev2[1] ^ aes_sbox(prev1[14]);
    let w2 = prev2[2] ^ aes_sbox(prev1[15]);
    let w3 = prev2[3] ^ aes_sbox(prev1[12]);
    let w4 = prev2[4] ^ w0;
    let w5 = prev2[5] ^ w1;
    let w6 = prev2[6] ^ w2;
    let w7 = prev2[7] ^ w3;
    let w8 = prev2[8] ^ w4;
    let w9 = prev2[9] ^ w5;
    let w10 = prev2[10] ^ w6;
    let w11 = prev2[11] ^ w7;
    let w12 = prev2[12] ^ w8;
    let w13 = prev2[13] ^ w9;
    let w14 = prev2[14] ^ w10;
    let w15 = prev2[15] ^ w11;
    return [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15];
}

// Odd round key for AES-256 (`i mod 8 == 4`): `SubWord(prev1[12..16])` XOR `prev2`.
@opaque
pub spec fn key_step_256_odd(prev2: [u8; 16], prev1: [u8; 16]) [u8; 16] {
    let w0 = prev2[0] ^ aes_sbox(prev1[12]);
    let w1 = prev2[1] ^ aes_sbox(prev1[13]);
    let w2 = prev2[2] ^ aes_sbox(prev1[14]);
    let w3 = prev2[3] ^ aes_sbox(prev1[15]);
    let w4 = prev2[4] ^ w0;
    let w5 = prev2[5] ^ w1;
    let w6 = prev2[6] ^ w2;
    let w7 = prev2[7] ^ w3;
    let w8 = prev2[8] ^ w4;
    let w9 = prev2[9] ^ w5;
    let w10 = prev2[10] ^ w6;
    let w11 = prev2[11] ^ w7;
    let w12 = prev2[12] ^ w8;
    let w13 = prev2[13] ^ w9;
    let w14 = prev2[14] ^ w10;
    let w15 = prev2[15] ^ w11;
    return [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15];
}

/// FIPS 197 AES-256 key schedule: 15 round keys from a 32-byte key.
@opaque
pub spec fn key_expand_256(key: [u8; 32]) [[u8; 16]; 15] {
    let k0: [u8; 16] = [
        key[0],
        key[1],
        key[2],
        key[3],
        key[4],
        key[5],
        key[6],
        key[7],
        key[8],
        key[9],
        key[10],
        key[11],
        key[12],
        key[13],
        key[14],
        key[15],
    ];
    let k1: [u8; 16] = [
        key[16],
        key[17],
        key[18],
        key[19],
        key[20],
        key[21],
        key[22],
        key[23],
        key[24],
        key[25],
        key[26],
        key[27],
        key[28],
        key[29],
        key[30],
        key[31],
    ];
    let k2 = key_step_256_even(k0, k1, 0x01);
    let k3 = key_step_256_odd(k1, k2);
    let k4 = key_step_256_even(k2, k3, 0x02);
    let k5 = key_step_256_odd(k3, k4);
    let k6 = key_step_256_even(k4, k5, 0x04);
    let k7 = key_step_256_odd(k5, k6);
    let k8 = key_step_256_even(k6, k7, 0x08);
    let k9 = key_step_256_odd(k7, k8);
    let k10 = key_step_256_even(k8, k9, 0x10);
    let k11 = key_step_256_odd(k9, k10);
    let k12 = key_step_256_even(k10, k11, 0x20);
    let k13 = key_step_256_odd(k11, k12);
    let k14 = key_step_256_even(k12, k13, 0x40);
    return [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14];
}

// ---- FIPS 197 Cipher & Inverse Cipher specifications ----

// Standard FIPS 197 Section 5.3 inverse round (`InvShiftRows`, `InvSubBytes`, `AddRoundKey`, `InvMixColumns`).
@opaque
pub spec fn aes_inv_round_std(s: [u8; 16], rk: [u8; 16]) [u8; 16] {
    return aes_inv_mix_columns(aes_add_round_key(aes_inv_sub_bytes(aes_inv_shift_rows(s)), rk));
}

// Standard FIPS 197 Section 5.3 final inverse round (`InvShiftRows`, `InvSubBytes`, `AddRoundKey`).
@opaque
pub spec fn aes_inv_last_std(s: [u8; 16], rk: [u8; 16]) [u8; 16] {
    return aes_add_round_key(aes_inv_sub_bytes(aes_inv_shift_rows(s)), rk);
}

// State after `r` rounds (`0..=9`) of AES-128 encryption.
pub spec fn enc_rounds_128(rk: [[u8; 16]; 11], block: [u8; 16], r: u32) [u8; 16]
    requires r <= 9
    decreases r
{
    return if r == 0 {
        aes_add_round_key(block, rk[0])
    } else {
        aes_enc_round(enc_rounds_128(rk, block, r - 1), rk[r as usize])
    };
}

/// FIPS 197 AES-128 block encryption with expanded round keys `rk`.
@opaque
pub spec fn encrypt_128_rk(rk: [[u8; 16]; 11], block: [u8; 16]) [u8; 16] {
    return aes_enc_last(enc_rounds_128(rk, block, 9), rk[10]);
}

/// FIPS 197 AES-128 block encryption.
@opaque
pub spec fn encrypt_128(key: [u8; 16], block: [u8; 16]) [u8; 16] {
    let rk = key_expand_128(key);
    return aes_enc_last(enc_rounds_128(rk, block, 9), rk[10]);
}

// State after `r` rounds (`0..=9`) of AES-128 standard decryption.
pub spec fn dec_rounds_128(rk: [[u8; 16]; 11], block: [u8; 16], r: u32) [u8; 16]
    requires r <= 9
    decreases r
{
    return if r == 0 {
        aes_add_round_key(block, rk[10])
    } else {
        aes_inv_round_std(dec_rounds_128(rk, block, r - 1), rk[(10 - r) as usize])
    };
}

/// FIPS 197 AES-128 block decryption (standard Inverse Cipher, Section 5.3) with expanded round keys `rk`.
@opaque
pub spec fn decrypt_128_rk(rk: [[u8; 16]; 11], block: [u8; 16]) [u8; 16] {
    return aes_inv_last_std(dec_rounds_128(rk, block, 9), rk[0]);
}

/// FIPS 197 AES-128 block decryption.
@opaque
pub spec fn decrypt_128(key: [u8; 16], block: [u8; 16]) [u8; 16] {
    return decrypt_128_rk(key_expand_128(key), block);
}

// State after `r` rounds (`0..=13`) of AES-256 encryption.
pub spec fn enc_rounds_256(rk: [[u8; 16]; 15], block: [u8; 16], r: u32) [u8; 16]
    requires r <= 13
    decreases r
{
    return if r == 0 {
        aes_add_round_key(block, rk[0])
    } else {
        aes_enc_round(enc_rounds_256(rk, block, r - 1), rk[r as usize])
    };
}

/// FIPS 197 AES-256 block encryption with expanded round keys `rk`.
@opaque
pub spec fn encrypt_256_rk(rk: [[u8; 16]; 15], block: [u8; 16]) [u8; 16] {
    return aes_enc_last(enc_rounds_256(rk, block, 13), rk[14]);
}

/// FIPS 197 AES-256 block encryption.
@opaque
pub spec fn encrypt_256(key: [u8; 32], block: [u8; 16]) [u8; 16] {
    let rk = key_expand_256(key);
    return aes_enc_last(enc_rounds_256(rk, block, 13), rk[14]);
}

// State after `r` rounds (`0..=13`) of AES-256 standard decryption.
pub spec fn dec_rounds_256(rk: [[u8; 16]; 15], block: [u8; 16], r: u32) [u8; 16]
    requires r <= 13
    decreases r
{
    return if r == 0 {
        aes_add_round_key(block, rk[14])
    } else {
        aes_inv_round_std(dec_rounds_256(rk, block, r - 1), rk[(14 - r) as usize])
    };
}

/// FIPS 197 AES-256 block decryption (standard Inverse Cipher, Section 5.3) with expanded round keys `rk`.
@opaque
pub spec fn decrypt_256_rk(rk: [[u8; 16]; 15], block: [u8; 16]) [u8; 16] {
    return aes_inv_last_std(dec_rounds_256(rk, block, 13), rk[0]);
}

/// FIPS 197 AES-256 block decryption.
@opaque
pub spec fn decrypt_256(key: [u8; 32], block: [u8; 16]) [u8; 16] {
    return decrypt_256_rk(key_expand_256(key), block);
}

// ---- NIST SP 800-38D AES-GCM specifications ----

/// Counter block `nonce || be32(ctr)` (SP 800-38D, 7.1).
@opaque
pub spec fn gcm_ctr_block(nonce: [u8; 12], ctr: u32) [u8; 16] {
    return [
        nonce[0],
        nonce[1],
        nonce[2],
        nonce[3],
        nonce[4],
        nonce[5],
        nonce[6],
        nonce[7],
        nonce[8],
        nonce[9],
        nonce[10],
        nonce[11],
        (ctr >> 24) as u8,
        (ctr >> 16) as u8,
        (ctr >> 8) as u8,
        ctr as u8,
    ];
}

/// Byte `pos` of the AES-128-GCM keystream (`GCTR(K, inc32(J0), ...)`).
@opaque
pub spec fn gctr_stream_128(key: [u8; 16], nonce: [u8; 12], pos: int) u8
    requires pos >= 0
{
    let ctr = 2u32.wrapping_add((pos / 16) as u32);
    return encrypt_128(key, gcm_ctr_block(nonce, ctr))[(pos % 16) as usize];
}

/// Byte `pos` of the AES-256-GCM keystream (`GCTR(K, inc32(J0), ...)`).
@opaque
pub spec fn gctr_stream_256(key: [u8; 32], nonce: [u8; 12], pos: int) u8
    requires pos >= 0
{
    let ctr = 2u32.wrapping_add((pos / 16) as u32);
    return encrypt_256(key, gcm_ctr_block(nonce, ctr))[(pos % 16) as usize];
}

// Byte `i` of `data` if in range, else 0 (right zero-padding for GHASH).
spec fn ghash_byte(data: Seq<Secret<u8>>, i: int) u8 {
    return if i >= 0 && i < data.len() as int {
        data[i].value()
    } else {
        0u8
    };
}

/// Zero-padded 16-byte block `b` of `data`.
pub spec fn ghash_block(data: Seq<Secret<u8>>, b: int) [u8; 16] {
    let p = b * 16;
    return [
        ghash_byte(data, p),
        ghash_byte(data, p + 1),
        ghash_byte(data, p + 2),
        ghash_byte(data, p + 3),
        ghash_byte(data, p + 4),
        ghash_byte(data, p + 5),
        ghash_byte(data, p + 6),
        ghash_byte(data, p + 7),
        ghash_byte(data, p + 8),
        ghash_byte(data, p + 9),
        ghash_byte(data, p + 10),
        ghash_byte(data, p + 11),
        ghash_byte(data, p + 12),
        ghash_byte(data, p + 13),
        ghash_byte(data, p + 14),
        ghash_byte(data, p + 15),
    ];
}

/// GHASH accumulation of blocks `0..nb` of `data` with hash subkey `h` starting from `init`.
pub spec fn ghash_acc(h: [u8; 16], data: Seq<Secret<u8>>, nb: int, init: [u8; 16]) [u8; 16]
    decreases nb
{
    return if nb <= 0 {
        init
    } else {
        ghash_mul_spec(aes_add_round_key(ghash_acc(h, data, nb - 1, init), ghash_block(data, nb - 1)), h)
    };
}

/// The final 16-byte GHASH length block `[len(aad)*8]_64 || [len(ct)*8]_64`.
pub spec fn ghash_len_block(aad_len: nat, ct_len: nat) [u8; 16] {
    let ab = (aad_len as u64).wrapping_mul(8);
    let cb = (ct_len as u64).wrapping_mul(8);
    return [
        (ab >> 56) as u8,
        (ab >> 48) as u8,
        (ab >> 40) as u8,
        (ab >> 32) as u8,
        (ab >> 24) as u8,
        (ab >> 16) as u8,
        (ab >> 8) as u8,
        ab as u8,
        (cb >> 56) as u8,
        (cb >> 48) as u8,
        (cb >> 40) as u8,
        (cb >> 32) as u8,
        (cb >> 24) as u8,
        (cb >> 16) as u8,
        (cb >> 8) as u8,
        cb as u8,
    ];
}

/// Full GHASH output for `aad` and `ct` under hash subkey `h` (SP 800-38D, Algorithm 2).
@opaque
pub spec fn ghash_full(h: [u8; 16], aad: Seq<Secret<u8>>, ct: Seq<Secret<u8>>) [u8; 16] {
    let zero: [u8; 16] = [0; 16];
    let y1 = ghash_acc(h, aad, (aad.len() as int + 15) / 16, zero);
    let y2 = ghash_acc(h, ct, (ct.len() as int + 15) / 16, y1);
    return ghash_mul_spec(aes_add_round_key(y2, ghash_len_block(aad.len(), ct.len())), h);
}

/// NIST SP 800-38D 128-bit authentication tag for AES-128-GCM.
pub spec fn gcm_tag_128(key: [u8; 16], nonce: [u8; 12], aad: Seq<Secret<u8>>, ct: Seq<Secret<u8>>) [u8; 16] {
    let zero: [u8; 16] = [0; 16];
    let h = encrypt_128(key, zero);
    let j0 = encrypt_128(key, gcm_ctr_block(nonce, 1));
    return aes_add_round_key(ghash_full(h, aad, ct), j0);
}

/// NIST SP 800-38D 128-bit authentication tag for AES-256-GCM.
pub spec fn gcm_tag_256(key: [u8; 32], nonce: [u8; 12], aad: Seq<Secret<u8>>, ct: Seq<Secret<u8>>) [u8; 16] {
    let zero: [u8; 16] = [0; 16];
    let h = encrypt_256(key, zero);
    let j0 = encrypt_256(key, gcm_ctr_block(nonce, 1));
    return aes_add_round_key(ghash_full(h, aad, ct), j0);
}

// ---- Proved algebraic lemmas & reveal lemmas for `@opaque` specs ----

lemma reveal_aes_xtime(a: u8)
    ensures aes_xtime(a) == (a << 1 ^ if (a & 0x80) != 0 {
        0x1bu8
    } else {
        0u8
    })
{}

lemma reveal_aes_inv_mix_columns(s: [u8; 16])
    ensures aes_inv_mix_columns(s) == [
        aes_inv_mix_col(s[0], s[1], s[2], s[3])[0],
        aes_inv_mix_col(s[0], s[1], s[2], s[3])[1],
        aes_inv_mix_col(s[0], s[1], s[2], s[3])[2],
        aes_inv_mix_col(s[0], s[1], s[2], s[3])[3],
        aes_inv_mix_col(s[4], s[5], s[6], s[7])[0],
        aes_inv_mix_col(s[4], s[5], s[6], s[7])[1],
        aes_inv_mix_col(s[4], s[5], s[6], s[7])[2],
        aes_inv_mix_col(s[4], s[5], s[6], s[7])[3],
        aes_inv_mix_col(s[8], s[9], s[10], s[11])[0],
        aes_inv_mix_col(s[8], s[9], s[10], s[11])[1],
        aes_inv_mix_col(s[8], s[9], s[10], s[11])[2],
        aes_inv_mix_col(s[8], s[9], s[10], s[11])[3],
        aes_inv_mix_col(s[12], s[13], s[14], s[15])[0],
        aes_inv_mix_col(s[12], s[13], s[14], s[15])[1],
        aes_inv_mix_col(s[12], s[13], s[14], s[15])[2],
        aes_inv_mix_col(s[12], s[13], s[14], s[15])[3],
    ]
{}

lemma reveal_aes_gf_mul_bit(v: u8, b: u8, k: u8)
    requires k < 8
    ensures aes_gf_mul_bit(v, b, k) == if (b >> k & 1) != 0 {
        v
    } else {
        0u8
    }
{}

lemma reveal_gcm_ctr_block(nonce: [u8; 12], ctr: u32)
    ensures gcm_ctr_block(nonce, ctr) == [
        nonce[0],
        nonce[1],
        nonce[2],
        nonce[3],
        nonce[4],
        nonce[5],
        nonce[6],
        nonce[7],
        nonce[8],
        nonce[9],
        nonce[10],
        nonce[11],
        (ctr >> 24) as u8,
        (ctr >> 16) as u8,
        (ctr >> 8) as u8,
        ctr as u8,
    ]
{}

lemma reveal_gctr_stream_128(key: [u8; 16], nonce: [u8; 12], pos: int)
    requires pos >= 0
    ensures gctr_stream_128(key, nonce, pos) == encrypt_128(
        key,
        gcm_ctr_block(nonce, 2u32.wrapping_add((pos / 16) as u32)),
    )[(pos % 16) as usize]
{}

lemma reveal_gctr_stream_256(key: [u8; 32], nonce: [u8; 12], pos: int)
    requires pos >= 0
    ensures gctr_stream_256(key, nonce, pos) == encrypt_256(
        key,
        gcm_ctr_block(nonce, 2u32.wrapping_add((pos / 16) as u32)),
    )[(pos % 16) as usize]
{}

lemma reveal_aes_gf_mul(
    a: u8,
    b: u8,
    a1: u8,
    a2: u8,
    a3: u8,
    a4: u8,
    a5: u8,
    a6: u8,
    a7: u8,
    p0: u8,
    p1: u8,
    p2: u8,
    p3: u8,
    p4: u8,
    p5: u8,
    p6: u8,
    p7: u8,
)
    requires a1 == aes_xtime(a) && a2 == aes_xtime(a1) && a3 == aes_xtime(a2) && a4 == aes_xtime(a3)
    requires a5 == aes_xtime(a4) && a6 == aes_xtime(a5) && a7 == aes_xtime(a6)
    requires p0 == aes_gf_mul_bit(a, b, 0) && p1 == aes_gf_mul_bit(a1, b, 1)
    requires p2 == aes_gf_mul_bit(a2, b, 2) && p3 == aes_gf_mul_bit(a3, b, 3)
    requires p4 == aes_gf_mul_bit(a4, b, 4) && p5 == aes_gf_mul_bit(a5, b, 5)
    requires p6 == aes_gf_mul_bit(a6, b, 6) && p7 == aes_gf_mul_bit(a7, b, 7)
    ensures (p0 ^ p1 ^ p2 ^ p3 ^ p4 ^ p5 ^ p6 ^ p7) == aes_gf_mul(a, b)
{}

// Non-opaque alias so `reveal_aes_gf_inv` reveals `aes_gf_inv` without also expanding `aes_gf_mul`.
spec fn gf_mul_op(a: u8, b: u8) u8 {
    return aes_gf_mul(a, b);
}

lemma reveal_aes_gf_inv(
    x: u8,
    x2: u8,
    x3: u8,
    x6: u8,
    x12: u8,
    x14: u8,
    x15: u8,
    x30: u8,
    x60: u8,
    x120: u8,
    x126: u8,
    x252: u8,
    r: u8,
)
    requires x2 == gf_mul_op(x, x) && x3 == gf_mul_op(x2, x) && x6 == gf_mul_op(x3, x3)
    requires x12 == gf_mul_op(x6, x6) && x14 == gf_mul_op(x12, x2) && x15 == gf_mul_op(x14, x)
    requires x30 == gf_mul_op(x15, x15) && x60 == gf_mul_op(x30, x30) && x120 == gf_mul_op(x60, x60)
    requires x126 == gf_mul_op(x120, x6) && x252 == gf_mul_op(x126, x126) && r == gf_mul_op(x252, x2)
    ensures r == aes_gf_inv(x)
{}

lemma reveal_aes_sbox(x: u8)
    ensures aes_sbox(x) == (aes_gf_inv(x) ^ aes_gf_inv(x).rotate_left(1) ^ aes_gf_inv(x).rotate_left(2) ^ aes_gf_inv(x).rotate_left(
        3,
    ) ^ aes_gf_inv(x).rotate_left(4) ^ 0x63u8)
{}

lemma reveal_aes_inv_sbox(x: u8)
    ensures aes_inv_sbox(x) == aes_gf_inv(x.rotate_left(1) ^ x.rotate_left(3) ^ x.rotate_left(6) ^ 0x05u8)
{}

lemma reveal_aes_enc_round(s: [u8; 16], rk: [u8; 16])
    ensures aes_enc_round(s, rk) == aes_add_round_key(aes_mix_columns(aes_shift_rows(aes_sub_bytes(s))), rk)
{}

lemma reveal_aes_enc_last(s: [u8; 16], rk: [u8; 16])
    ensures aes_enc_last(s, rk) == aes_add_round_key(aes_shift_rows(aes_sub_bytes(s)), rk)
{}

lemma reveal_aes_dec_last(s: [u8; 16], rk: [u8; 16])
    ensures aes_dec_last(s, rk) == aes_add_round_key(aes_inv_shift_rows(aes_inv_sub_bytes(s)), rk)
{}

lemma reveal_aes_inv_round_std(s: [u8; 16], rk: [u8; 16])
    ensures aes_inv_round_std(s, rk) == aes_inv_mix_columns(
        aes_add_round_key(aes_inv_sub_bytes(aes_inv_shift_rows(s)), rk),
    )
{}

lemma reveal_aes_inv_last_std(s: [u8; 16], rk: [u8; 16])
    ensures aes_inv_last_std(s, rk) == aes_add_round_key(aes_inv_sub_bytes(aes_inv_shift_rows(s)), rk)
{}

lemma dec_last_eq_std(s: [u8; 16], rk: [u8; 16])
    ensures aes_dec_last(s, rk) == aes_inv_last_std(s, rk)
{
    inv_sub_shift_commute(s);
}

lemma arm_dec_final(s: [u8; 16], rk: [u8; 16], rk_last: [u8; 16])
    ensures aes_add_round_key(arm_aesd(s, rk), rk_last) == aes_inv_last_std(aes_add_round_key(s, rk), rk_last)
{}

lemma reveal_key_step_128(p: [u8; 16], rc: u8, r: [u8; 16])
    requires r[0] == (p[0] ^ aes_sbox(p[13]) ^ rc)
    requires r[1] == (p[1] ^ aes_sbox(p[14]))
    requires r[2] == (p[2] ^ aes_sbox(p[15]))
    requires r[3] == (p[3] ^ aes_sbox(p[12]))
    requires r[4] == (p[4] ^ r[0]) && r[5] == (p[5] ^ r[1]) && r[6] == (p[6] ^ r[2]) && r[7] == (p[7] ^ r[3])
    requires r[8] == (p[8] ^ r[4]) && r[9] == (p[9] ^ r[5]) && r[10] == (p[10] ^ r[6]) && r[11] == (p[11] ^ r[7])
    requires r[12] == (p[12] ^ r[8]) && r[13] == (p[13] ^ r[9]) && r[14] == (p[14] ^ r[10]) && r[15] == (p[15] ^ r[11])
    ensures r == key_step_128(p, rc)
{}

lemma reveal_key_expand_128(key: [u8; 16], rk: [[u8; 16]; 11])
    requires rk[0] == key
    requires rk[1] == key_step_128(rk[0], 0x01)
    requires rk[2] == key_step_128(rk[1], 0x02)
    requires rk[3] == key_step_128(rk[2], 0x04)
    requires rk[4] == key_step_128(rk[3], 0x08)
    requires rk[5] == key_step_128(rk[4], 0x10)
    requires rk[6] == key_step_128(rk[5], 0x20)
    requires rk[7] == key_step_128(rk[6], 0x40)
    requires rk[8] == key_step_128(rk[7], 0x80)
    requires rk[9] == key_step_128(rk[8], 0x1b)
    requires rk[10] == key_step_128(rk[9], 0x36)
    ensures rk == key_expand_128(key)
{}

lemma reveal_key_step_256_even(prev2: [u8; 16], prev1: [u8; 16], rc: u8, r: [u8; 16])
    requires r[0] == (prev2[0] ^ aes_sbox(prev1[13]) ^ rc)
    requires r[1] == (prev2[1] ^ aes_sbox(prev1[14]))
    requires r[2] == (prev2[2] ^ aes_sbox(prev1[15]))
    requires r[3] == (prev2[3] ^ aes_sbox(prev1[12]))
    requires r[4] == (prev2[4] ^ r[0]) && r[5] == (prev2[5] ^ r[1]) && r[6] == (prev2[6] ^ r[2]) && r[7] == (prev2[7] ^ r[3])
    requires r[8] == (prev2[8] ^ r[4]) && r[9] == (prev2[9] ^ r[5]) && r[10] == (prev2[10] ^ r[6]) && r[11] == (prev2[11] ^ r[7])
    requires r[12] == (prev2[12] ^ r[8]) && r[13] == (prev2[13] ^ r[9]) && r[14] == (prev2[14] ^ r[10]) && r[15] == (prev2[15] ^ r[11])
    ensures r == key_step_256_even(prev2, prev1, rc)
{}

lemma reveal_key_step_256_odd(prev2: [u8; 16], prev1: [u8; 16], r: [u8; 16])
    requires r[0] == (prev2[0] ^ aes_sbox(prev1[12]))
    requires r[1] == (prev2[1] ^ aes_sbox(prev1[13]))
    requires r[2] == (prev2[2] ^ aes_sbox(prev1[14]))
    requires r[3] == (prev2[3] ^ aes_sbox(prev1[15]))
    requires r[4] == (prev2[4] ^ r[0]) && r[5] == (prev2[5] ^ r[1]) && r[6] == (prev2[6] ^ r[2]) && r[7] == (prev2[7] ^ r[3])
    requires r[8] == (prev2[8] ^ r[4]) && r[9] == (prev2[9] ^ r[5]) && r[10] == (prev2[10] ^ r[6]) && r[11] == (prev2[11] ^ r[7])
    requires r[12] == (prev2[12] ^ r[8]) && r[13] == (prev2[13] ^ r[9]) && r[14] == (prev2[14] ^ r[10]) && r[15] == (prev2[15] ^ r[11])
    ensures r == key_step_256_odd(prev2, prev1)
{}

lemma reveal_key_expand_256(key: [u8; 32], rk: [[u8; 16]; 15])
    requires rk[0] == [
        key[0],
        key[1],
        key[2],
        key[3],
        key[4],
        key[5],
        key[6],
        key[7],
        key[8],
        key[9],
        key[10],
        key[11],
        key[12],
        key[13],
        key[14],
        key[15],
    ]
    requires rk[1] == [
        key[16],
        key[17],
        key[18],
        key[19],
        key[20],
        key[21],
        key[22],
        key[23],
        key[24],
        key[25],
        key[26],
        key[27],
        key[28],
        key[29],
        key[30],
        key[31],
    ]
    requires rk[2] == key_step_256_even(rk[0], rk[1], 0x01)
    requires rk[3] == key_step_256_odd(rk[1], rk[2])
    requires rk[4] == key_step_256_even(rk[2], rk[3], 0x02)
    requires rk[5] == key_step_256_odd(rk[3], rk[4])
    requires rk[6] == key_step_256_even(rk[4], rk[5], 0x04)
    requires rk[7] == key_step_256_odd(rk[5], rk[6])
    requires rk[8] == key_step_256_even(rk[6], rk[7], 0x08)
    requires rk[9] == key_step_256_odd(rk[7], rk[8])
    requires rk[10] == key_step_256_even(rk[8], rk[9], 0x10)
    requires rk[11] == key_step_256_odd(rk[9], rk[10])
    requires rk[12] == key_step_256_even(rk[10], rk[11], 0x20)
    requires rk[13] == key_step_256_odd(rk[11], rk[12])
    requires rk[14] == key_step_256_even(rk[12], rk[13], 0x40)
    ensures rk == key_expand_256(key)
{}

lemma reveal_encrypt_128_rk(rk: [[u8; 16]; 11], block: [u8; 16])
    ensures encrypt_128_rk(rk, block) == aes_enc_last(enc_rounds_128(rk, block, 9), rk[10])
{}

lemma reveal_decrypt_128_rk(rk: [[u8; 16]; 11], block: [u8; 16])
    ensures decrypt_128_rk(rk, block) == aes_inv_last_std(dec_rounds_128(rk, block, 9), rk[0])
{}

lemma reveal_encrypt_256_rk(rk: [[u8; 16]; 15], block: [u8; 16])
    ensures encrypt_256_rk(rk, block) == aes_enc_last(enc_rounds_256(rk, block, 13), rk[14])
{}

lemma reveal_decrypt_256_rk(rk: [[u8; 16]; 15], block: [u8; 16])
    ensures decrypt_256_rk(rk, block) == aes_inv_last_std(dec_rounds_256(rk, block, 13), rk[0])
{}

lemma bytes16_index(s: [Secret<u8>; 16], j: usize)
    requires j < 16
    ensures bytes16(s)[j] == s[j].value()
{
    if j == 0 {} else if j == 1 {} else if j == 2 {} else if j == 3 {} else if j == 4 {} else if j == 5 {} else if j == 6 {} else if j == 7 {} else if j == 8 {} else if j == 9 {} else if j == 10 {} else if j == 11 {} else if j == 12 {} else if j == 13 {} else if j == 14 {} else {}
}

lemma rk11_index(rk: [[Secret<u8>; 16]; 11], i: usize)
    requires i < 11
    ensures rk11_values(rk)[i] == bytes16(rk[i])
{
    if i == 0 {} else if i == 1 {} else if i == 2 {} else if i == 3 {} else if i == 4 {} else if i == 5 {} else if i == 6 {} else if i == 7 {} else if i == 8 {} else if i == 9 {} else if i == 10 {}
}

lemma rk15_index(rk: [[Secret<u8>; 16]; 15], i: usize)
    requires i < 15
    ensures rk15_values(rk)[i] == bytes16(rk[i])
{
    if i == 0 {} else if i == 1 {} else if i == 2 {} else if i == 3 {} else if i == 4 {} else if i == 5 {} else if i == 6 {} else if i == 7 {} else if i == 8 {} else if i == 9 {} else if i == 10 {} else if i == 11 {} else if i == 12 {} else if i == 13 {} else if i == 14 {}
}

lemma reveal_encrypt_128(key: [u8; 16], block: [u8; 16])
    ensures encrypt_128(key, block) == encrypt_128_rk(key_expand_128(key), block)
{}

lemma reveal_decrypt_128(key: [u8; 16], block: [u8; 16])
    ensures decrypt_128(key, block) == decrypt_128_rk(key_expand_128(key), block)
{}

lemma reveal_encrypt_256(key: [u8; 32], block: [u8; 16])
    ensures encrypt_256(key, block) == encrypt_256_rk(key_expand_256(key), block)
{}

lemma reveal_decrypt_256(key: [u8; 32], block: [u8; 16])
    ensures decrypt_256(key, block) == decrypt_256_rk(key_expand_256(key), block)
{}

lemma reveal_ghash_mul_spec(x: [u8; 16], y: [u8; 16], z0: u64, z1: u64)
    requires ghash_mul_loop(be_u64_at(x, 0), be_u64_at(x, 8), be_u64_at(y, 0), be_u64_at(y, 8), 0, 0, 0) == [z0, z1]
    ensures ghash_mul_spec(x, y) == [
        (z0 >> 56) as u8,
        (z0 >> 48) as u8,
        (z0 >> 40) as u8,
        (z0 >> 32) as u8,
        (z0 >> 24) as u8,
        (z0 >> 16) as u8,
        (z0 >> 8) as u8,
        z0 as u8,
        (z1 >> 56) as u8,
        (z1 >> 48) as u8,
        (z1 >> 40) as u8,
        (z1 >> 32) as u8,
        (z1 >> 24) as u8,
        (z1 >> 16) as u8,
        (z1 >> 8) as u8,
        z1 as u8,
    ]
{}

lemma reveal_ghash_full(h: [u8; 16], aad: Seq<Secret<u8>>, ct: Seq<Secret<u8>>)
    ensures ghash_full(h, aad, ct) == ghash_mul_spec(
        aes_add_round_key(
            ghash_acc(h, ct, (ct.len() as int + 15) / 16, ghash_acc(h, aad, (aad.len() as int + 15) / 16, [0u8; 16])),
            ghash_len_block(aad.len(), ct.len()),
        ),
        h,
    )
{}

lemma reveal_gcm_tag_128(key: [u8; 16], nonce: [u8; 12], aad: Seq<Secret<u8>>, ct: Seq<Secret<u8>>)
    ensures gcm_tag_128(key, nonce, aad, ct) == aes_add_round_key(
        ghash_full(encrypt_128(key, [0u8; 16]), aad, ct),
        encrypt_128(key, gcm_ctr_block(nonce, 1)),
    )
{}

lemma reveal_gcm_tag_256(key: [u8; 32], nonce: [u8; 12], aad: Seq<Secret<u8>>, ct: Seq<Secret<u8>>)
    ensures gcm_tag_256(key, nonce, aad, ct) == aes_add_round_key(
        ghash_full(encrypt_256(key, [0u8; 16]), aad, ct),
        encrypt_256(key, gcm_ctr_block(nonce, 1)),
    )
{}

lemma ghash_mul_step(
    xhi: u64,
    xlo: u64,
    vhi: u64,
    vlo: u64,
    zhi: u64,
    zlo: u64,
    i: u32,
    nzhi: u64,
    nzlo: u64,
    nvhi: u64,
    nvlo: u64,
)
    requires i < 128
    requires nzhi == if if i < 64 {
        xhi >> (63 - i) as u64 & 1
    } else {
        xlo >> (127 - i) as u64 & 1
    } != 0 {
        zhi ^ vhi
    } else {
        zhi
    }
    requires nzlo == if if i < 64 {
        xhi >> (63 - i) as u64 & 1
    } else {
        xlo >> (127 - i) as u64 & 1
    } != 0 {
        zlo ^ vlo
    } else {
        zlo
    }
    requires nvlo == (vlo >> 1 | vhi << 63)
    requires nvhi == (vhi >> 1 ^ if (vlo & 1) != 0 {
        0xE100000000000000u64
    } else {
        0u64
    })
    ensures ghash_mul_loop(xhi, xlo, vhi, vlo, zhi, zlo, i) == ghash_mul_loop(xhi, xlo, nvhi, nvlo, nzhi, nzlo, i + 1)
{}

lemma sub_shift_commute(s: [u8; 16])
    ensures aes_sub_bytes(aes_shift_rows(s)) == aes_shift_rows(aes_sub_bytes(s))
{}

lemma inv_sub_shift_commute(s: [u8; 16])
    ensures aes_inv_sub_bytes(aes_inv_shift_rows(s)) == aes_inv_shift_rows(aes_inv_sub_bytes(s))
{}

lemma xtime_xor(a: u8, b: u8)
    ensures aes_xtime(a ^ b) == (aes_xtime(a) ^ aes_xtime(b))
{}

lemma xor4_comm(a0: u8, b0: u8, c0: u8, d0: u8, a1: u8, b1: u8, c1: u8, d1: u8)
    ensures (a0 ^ a1 ^ (b0 ^ b1) ^ (c0 ^ c1) ^ (d0 ^ d1)) == (a0 ^ b0 ^ c0 ^ d0 ^ (a1 ^ b1 ^ c1 ^ d1))
{}

lemma mix_lane_t(x0: u8, y0: u8, t0: u8, x1: u8, y1: u8, t1: u8)
    ensures (x0 ^ x1 ^ (t0 ^ t1) ^ aes_xtime(x0 ^ x1 ^ (y0 ^ y1))) == (x0 ^ t0 ^ aes_xtime(x0 ^ y0) ^ (x1 ^ t1 ^ aes_xtime(
        x1 ^ y1,
    )))
{
    xtime_xor(x0 ^ y0, x1 ^ y1);
}

lemma mix_col_xor(a0: u8, b0: u8, c0: u8, d0: u8, a1: u8, b1: u8, c1: u8, d1: u8)
    ensures aes_mix_col(a0 ^ a1, b0 ^ b1, c0 ^ c1, d0 ^ d1) == [
        aes_mix_col(a0, b0, c0, d0)[0] ^ aes_mix_col(a1, b1, c1, d1)[0],
        aes_mix_col(a0, b0, c0, d0)[1] ^ aes_mix_col(a1, b1, c1, d1)[1],
        aes_mix_col(a0, b0, c0, d0)[2] ^ aes_mix_col(a1, b1, c1, d1)[2],
        aes_mix_col(a0, b0, c0, d0)[3] ^ aes_mix_col(a1, b1, c1, d1)[3],
    ]
{
    let t0 = a0 ^ b0 ^ c0 ^ d0;
    let t1 = a1 ^ b1 ^ c1 ^ d1;
    xor4_comm(a0, b0, c0, d0, a1, b1, c1, d1);
    mix_lane_t(a0, b0, t0, a1, b1, t1);
    mix_lane_t(b0, c0, t0, b1, c1, t1);
    mix_lane_t(c0, d0, t0, c1, d1, t1);
    mix_lane_t(d0, a0, t0, d1, a1, t1);
}

lemma xor_interchange(w: u8, x: u8, y: u8, z: u8)
    ensures (w ^ x ^ (y ^ z)) == (w ^ y ^ (x ^ z))
{}

lemma inv_mix_col_xor(a0: u8, b0: u8, c0: u8, d0: u8, a1: u8, b1: u8, c1: u8, d1: u8)
    ensures aes_inv_mix_col(a0 ^ a1, b0 ^ b1, c0 ^ c1, d0 ^ d1) == [
        aes_inv_mix_col(a0, b0, c0, d0)[0] ^ aes_inv_mix_col(a1, b1, c1, d1)[0],
        aes_inv_mix_col(a0, b0, c0, d0)[1] ^ aes_inv_mix_col(a1, b1, c1, d1)[1],
        aes_inv_mix_col(a0, b0, c0, d0)[2] ^ aes_inv_mix_col(a1, b1, c1, d1)[2],
        aes_inv_mix_col(a0, b0, c0, d0)[3] ^ aes_inv_mix_col(a1, b1, c1, d1)[3],
    ]
{
    xor_interchange(a0, a1, c0, c1);
    xor_interchange(b0, b1, d0, d1);
    xtime_xor(a0 ^ c0, a1 ^ c1);
    xtime_xor(aes_xtime(a0 ^ c0), aes_xtime(a1 ^ c1));
    xtime_xor(b0 ^ d0, b1 ^ d1);
    xtime_xor(aes_xtime(b0 ^ d0), aes_xtime(b1 ^ d1));
    let u0 = aes_xtime(aes_xtime(a0 ^ c0));
    let u1 = aes_xtime(aes_xtime(a1 ^ c1));
    let v0 = aes_xtime(aes_xtime(b0 ^ d0));
    let v1 = aes_xtime(aes_xtime(b1 ^ d1));
    xor_interchange(a0, a1, u0, u1);
    xor_interchange(b0, b1, v0, v1);
    xor_interchange(c0, c1, u0, u1);
    xor_interchange(d0, d1, v0, v1);
    mix_col_xor(a0 ^ u0, b0 ^ v0, c0 ^ u0, d0 ^ v0, a1 ^ u1, b1 ^ v1, c1 ^ u1, d1 ^ v1);
}

lemma inv_mix_columns_xor(a: [u8; 16], b: [u8; 16])
    ensures aes_inv_mix_columns(aes_add_round_key(a, b)) == aes_add_round_key(
        aes_inv_mix_columns(a),
        aes_inv_mix_columns(b),
    )
{
    inv_mix_col_xor(a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3]);
    inv_mix_col_xor(a[4], a[5], a[6], a[7], b[4], b[5], b[6], b[7]);
    inv_mix_col_xor(a[8], a[9], a[10], a[11], b[8], b[9], b[10], b[11]);
    inv_mix_col_xor(a[12], a[13], a[14], a[15], b[12], b[13], b[14], b[15]);
}

// Standard Inverse Cipher round equals Equivalent Inverse Cipher round with `InvMixColumns(rk)`.
lemma dec_std_eq_equiv(s: [u8; 16], rk: [u8; 16])
    ensures aes_inv_round_std(s, rk) == aes_dec_round(s, aes_inv_mix_columns(rk))
{
    inv_sub_shift_commute(s);
    inv_mix_columns_xor(aes_inv_shift_rows(aes_inv_sub_bytes(s)), rk);
}

// Arm `AESMC(AESE(s, rk))` followed by `AddRoundKey(..., rk_next)` equals `aes_enc_round(s ^ rk, rk_next)`.
lemma arm_enc_step(s: [u8; 16], rk: [u8; 16], rk_next: [u8; 16])
    ensures aes_add_round_key(aes_mix_columns(arm_aese(s, rk)), rk_next) == aes_enc_round(
        aes_add_round_key(s, rk),
        rk_next,
    )
{
    sub_shift_commute(aes_add_round_key(s, rk));
}

// Arm final `AESE(s, rk)` followed by `AddRoundKey(..., rk_last)` equals `aes_enc_last(s ^ rk, rk_last)`.
lemma arm_enc_final(s: [u8; 16], rk: [u8; 16], rk_last: [u8; 16])
    ensures aes_add_round_key(arm_aese(s, rk), rk_last) == aes_enc_last(aes_add_round_key(s, rk), rk_last)
{
    sub_shift_commute(aes_add_round_key(s, rk));
}

// Arm `AESIMC(AESD(s, rk))` followed by `AddRoundKey(..., drk_next)` equals `aes_inv_round_std(s ^ rk, rk_next)`.
lemma arm_dec_step(s: [u8; 16], rk: [u8; 16], rk_next: [u8; 16])
    ensures aes_add_round_key(aes_inv_mix_columns(arm_aesd(s, rk)), aes_inv_mix_columns(rk_next)) == aes_inv_round_std(
        aes_add_round_key(s, rk),
        rk_next,
    )
{
    inv_mix_columns_xor(arm_aesd(s, rk), rk_next);
}

// ---- Constant-time software AES primitives ----

@always_inline
@constant_time
const fn xtime_ct(a: Secret<u8>) Secret<u8>
    ensures |r| r.value() == aes_xtime(a.value())
{
    reveal_aes_xtime(a.value());
    let m = Secret::new(0u8) - (a >> 7);
    return a << 1 ^ m & Secret::new(0x1bu8);
}

@always_inline
@constant_time
const fn mask_bit_u8(v: Secret<u8>, b: Secret<u8>, k: usize) Secret<u8>
    requires k < 8
    ensures |r| r.value() == aes_gf_mul_bit(v.value(), b.value(), k as u8)
{
    reveal_aes_gf_mul_bit(v.value(), b.value(), k as u8);
    let bit = b >> k & Secret::new(1u8);
    return v & Secret::new(0u8) - bit;
}

@constant_time
fn gf_mul_ct(a: Secret<u8>, b: Secret<u8>) Secret<u8>
    ensures |r| r.value() == aes_gf_mul(a.value(), b.value())
{
    let a1 = xtime_ct(a);
    let a2 = xtime_ct(a1);
    let a3 = xtime_ct(a2);
    let a4 = xtime_ct(a3);
    let a5 = xtime_ct(a4);
    let a6 = xtime_ct(a5);
    let a7 = xtime_ct(a6);
    let p0 = mask_bit_u8(a, b, 0);
    let p1 = mask_bit_u8(a1, b, 1);
    let p2 = mask_bit_u8(a2, b, 2);
    let p3 = mask_bit_u8(a3, b, 3);
    let p4 = mask_bit_u8(a4, b, 4);
    let p5 = mask_bit_u8(a5, b, 5);
    let p6 = mask_bit_u8(a6, b, 6);
    let p7 = mask_bit_u8(a7, b, 7);
    reveal_aes_gf_mul(
        a.value(),
        b.value(),
        a1.value(),
        a2.value(),
        a3.value(),
        a4.value(),
        a5.value(),
        a6.value(),
        a7.value(),
        p0.value(),
        p1.value(),
        p2.value(),
        p3.value(),
        p4.value(),
        p5.value(),
        p6.value(),
        p7.value(),
    );
    return p0 ^ p1 ^ p2 ^ p3 ^ p4 ^ p5 ^ p6 ^ p7;
}

@constant_time
fn gf_inv_ct(x: Secret<u8>) Secret<u8>
    ensures |r| r.value() == aes_gf_inv(x.value())
{
    let x2 = gf_mul_ct(x, x);
    let x3 = gf_mul_ct(x2, x);
    let x6 = gf_mul_ct(x3, x3);
    let x12 = gf_mul_ct(x6, x6);
    let x14 = gf_mul_ct(x12, x2);
    let x15 = gf_mul_ct(x14, x);
    let x30 = gf_mul_ct(x15, x15);
    let x60 = gf_mul_ct(x30, x30);
    let x120 = gf_mul_ct(x60, x60);
    let x126 = gf_mul_ct(x120, x6);
    let x252 = gf_mul_ct(x126, x126);
    let r = gf_mul_ct(x252, x2);
    reveal_aes_gf_inv(
        x.value(),
        x2.value(),
        x3.value(),
        x6.value(),
        x12.value(),
        x14.value(),
        x15.value(),
        x30.value(),
        x60.value(),
        x120.value(),
        x126.value(),
        x252.value(),
        r.value(),
    );
    return r;
}

@constant_time
fn sbox_ct(x: Secret<u8>) Secret<u8>
    ensures |r| r.value() == aes_sbox(x.value())
{
    let y = gf_inv_ct(x);
    reveal_aes_sbox(x.value());
    return y ^ y.rotate_left(1) ^ y.rotate_left(2) ^ y.rotate_left(3) ^ y.rotate_left(4) ^ Secret::new(0x63u8);
}

@constant_time
fn inv_sbox_ct(x: Secret<u8>) Secret<u8>
    ensures |r| r.value() == aes_inv_sbox(x.value())
{
    reveal_aes_inv_sbox(x.value());
    return gf_inv_ct(x.rotate_left(1) ^ x.rotate_left(3) ^ x.rotate_left(6) ^ Secret::new(0x05u8));
}

@constant_time
const fn xor16_ct(a: [Secret<u8>; 16], b: [Secret<u8>; 16]) [Secret<u8>; 16]
    ensures |r| bytes16(r) == aes_add_round_key(bytes16(a), bytes16(b))
{
    return [
        a[0] ^ b[0],
        a[1] ^ b[1],
        a[2] ^ b[2],
        a[3] ^ b[3],
        a[4] ^ b[4],
        a[5] ^ b[5],
        a[6] ^ b[6],
        a[7] ^ b[7],
        a[8] ^ b[8],
        a[9] ^ b[9],
        a[10] ^ b[10],
        a[11] ^ b[11],
        a[12] ^ b[12],
        a[13] ^ b[13],
        a[14] ^ b[14],
        a[15] ^ b[15],
    ];
}

@constant_time
fn sub_bytes_ct(s: [Secret<u8>; 16]) [Secret<u8>; 16]
    ensures |r| bytes16(r) == aes_sub_bytes(bytes16(s))
{
    return [
        sbox_ct(s[0]),
        sbox_ct(s[1]),
        sbox_ct(s[2]),
        sbox_ct(s[3]),
        sbox_ct(s[4]),
        sbox_ct(s[5]),
        sbox_ct(s[6]),
        sbox_ct(s[7]),
        sbox_ct(s[8]),
        sbox_ct(s[9]),
        sbox_ct(s[10]),
        sbox_ct(s[11]),
        sbox_ct(s[12]),
        sbox_ct(s[13]),
        sbox_ct(s[14]),
        sbox_ct(s[15]),
    ];
}

@constant_time
fn inv_sub_bytes_ct(s: [Secret<u8>; 16]) [Secret<u8>; 16]
    ensures |r| bytes16(r) == aes_inv_sub_bytes(bytes16(s))
{
    return [
        inv_sbox_ct(s[0]),
        inv_sbox_ct(s[1]),
        inv_sbox_ct(s[2]),
        inv_sbox_ct(s[3]),
        inv_sbox_ct(s[4]),
        inv_sbox_ct(s[5]),
        inv_sbox_ct(s[6]),
        inv_sbox_ct(s[7]),
        inv_sbox_ct(s[8]),
        inv_sbox_ct(s[9]),
        inv_sbox_ct(s[10]),
        inv_sbox_ct(s[11]),
        inv_sbox_ct(s[12]),
        inv_sbox_ct(s[13]),
        inv_sbox_ct(s[14]),
        inv_sbox_ct(s[15]),
    ];
}

@constant_time
const fn shift_rows_ct(s: [Secret<u8>; 16]) [Secret<u8>; 16]
    ensures |r| bytes16(r) == aes_shift_rows(bytes16(s))
{
    return [s[0], s[5], s[10], s[15], s[4], s[9], s[14], s[3], s[8], s[13], s[2], s[7], s[12], s[1], s[6], s[11]];
}

@constant_time
const fn inv_shift_rows_ct(s: [Secret<u8>; 16]) [Secret<u8>; 16]
    ensures |r| bytes16(r) == aes_inv_shift_rows(bytes16(s))
{
    return [s[0], s[13], s[10], s[7], s[4], s[1], s[14], s[11], s[8], s[5], s[2], s[15], s[12], s[9], s[6], s[3]];
}

@constant_time
const fn mix_col_ct(a: Secret<u8>, b: Secret<u8>, c: Secret<u8>, d: Secret<u8>) [Secret<u8>; 4]
    ensures |r| [r[0].value(), r[1].value(), r[2].value(), r[3].value()] == aes_mix_col(
        a.value(),
        b.value(),
        c.value(),
        d.value(),
    )
{
    let t = a ^ b ^ c ^ d;
    return [a ^ t ^ xtime_ct(a ^ b), b ^ t ^ xtime_ct(b ^ c), c ^ t ^ xtime_ct(c ^ d), d ^ t ^ xtime_ct(d ^ a)];
}

@constant_time
const fn mix_columns_ct(s: [Secret<u8>; 16]) [Secret<u8>; 16]
    ensures |r| bytes16(r) == aes_mix_columns(bytes16(s))
{
    let c0 = mix_col_ct(s[0], s[1], s[2], s[3]);
    let c1 = mix_col_ct(s[4], s[5], s[6], s[7]);
    let c2 = mix_col_ct(s[8], s[9], s[10], s[11]);
    let c3 = mix_col_ct(s[12], s[13], s[14], s[15]);
    return [
        c0[0],
        c0[1],
        c0[2],
        c0[3],
        c1[0],
        c1[1],
        c1[2],
        c1[3],
        c2[0],
        c2[1],
        c2[2],
        c2[3],
        c3[0],
        c3[1],
        c3[2],
        c3[3],
    ];
}

@constant_time
const fn inv_mix_col_ct(a: Secret<u8>, b: Secret<u8>, c: Secret<u8>, d: Secret<u8>) [Secret<u8>; 4]
    ensures |r| [r[0].value(), r[1].value(), r[2].value(), r[3].value()] == aes_inv_mix_col(
        a.value(),
        b.value(),
        c.value(),
        d.value(),
    )
{
    let u = xtime_ct(xtime_ct(a ^ c));
    let v = xtime_ct(xtime_ct(b ^ d));
    return mix_col_ct(a ^ u, b ^ v, c ^ u, d ^ v);
}

@constant_time
const fn inv_mix_columns_ct(s: [Secret<u8>; 16]) [Secret<u8>; 16]
    ensures |r| bytes16(r) == aes_inv_mix_columns(bytes16(s))
{
    reveal_aes_inv_mix_columns(bytes16(s));
    let c0 = inv_mix_col_ct(s[0], s[1], s[2], s[3]);
    let c1 = inv_mix_col_ct(s[4], s[5], s[6], s[7]);
    let c2 = inv_mix_col_ct(s[8], s[9], s[10], s[11]);
    let c3 = inv_mix_col_ct(s[12], s[13], s[14], s[15]);
    return [
        c0[0],
        c0[1],
        c0[2],
        c0[3],
        c1[0],
        c1[1],
        c1[2],
        c1[3],
        c2[0],
        c2[1],
        c2[2],
        c2[3],
        c3[0],
        c3[1],
        c3[2],
        c3[3],
    ];
}

@constant_time
fn enc_round_ct(s: [Secret<u8>; 16], rk: [Secret<u8>; 16]) [Secret<u8>; 16]
    ensures |r| bytes16(r) == aes_enc_round(bytes16(s), bytes16(rk))
{
    reveal_aes_enc_round(bytes16(s), bytes16(rk));
    return xor16_ct(mix_columns_ct(shift_rows_ct(sub_bytes_ct(s))), rk);
}

@constant_time
fn enc_last_ct(s: [Secret<u8>; 16], rk: [Secret<u8>; 16]) [Secret<u8>; 16]
    ensures |r| bytes16(r) == aes_enc_last(bytes16(s), bytes16(rk))
{
    reveal_aes_enc_last(bytes16(s), bytes16(rk));
    return xor16_ct(shift_rows_ct(sub_bytes_ct(s)), rk);
}

@constant_time
fn inv_round_std_ct(s: [Secret<u8>; 16], rk: [Secret<u8>; 16]) [Secret<u8>; 16]
    ensures |r| bytes16(r) == aes_inv_round_std(bytes16(s), bytes16(rk))
{
    reveal_aes_inv_round_std(bytes16(s), bytes16(rk));
    return inv_mix_columns_ct(xor16_ct(inv_sub_bytes_ct(inv_shift_rows_ct(s)), rk));
}

// ---- Constant-time key expansion ----

spec fn rk11_values(rk: [[Secret<u8>; 16]; 11]) [[u8; 16]; 11] {
    return [
        bytes16(rk[0]),
        bytes16(rk[1]),
        bytes16(rk[2]),
        bytes16(rk[3]),
        bytes16(rk[4]),
        bytes16(rk[5]),
        bytes16(rk[6]),
        bytes16(rk[7]),
        bytes16(rk[8]),
        bytes16(rk[9]),
        bytes16(rk[10]),
    ];
}

spec fn rk15_values(rk: [[Secret<u8>; 16]; 15]) [[u8; 16]; 15] {
    return [
        bytes16(rk[0]),
        bytes16(rk[1]),
        bytes16(rk[2]),
        bytes16(rk[3]),
        bytes16(rk[4]),
        bytes16(rk[5]),
        bytes16(rk[6]),
        bytes16(rk[7]),
        bytes16(rk[8]),
        bytes16(rk[9]),
        bytes16(rk[10]),
        bytes16(rk[11]),
        bytes16(rk[12]),
        bytes16(rk[13]),
        bytes16(rk[14]),
    ];
}

@constant_time
fn key_step_128_ct(p: [Secret<u8>; 16], rc: u8) [Secret<u8>; 16]
    ensures |r| bytes16(r) == key_step_128(bytes16(p), rc)
{
    let w0 = p[0] ^ sbox_ct(p[13]) ^ Secret::new(rc);
    let w1 = p[1] ^ sbox_ct(p[14]);
    let w2 = p[2] ^ sbox_ct(p[15]);
    let w3 = p[3] ^ sbox_ct(p[12]);
    let w4 = p[4] ^ w0;
    let w5 = p[5] ^ w1;
    let w6 = p[6] ^ w2;
    let w7 = p[7] ^ w3;
    let w8 = p[8] ^ w4;
    let w9 = p[9] ^ w5;
    let w10 = p[10] ^ w6;
    let w11 = p[11] ^ w7;
    let w12 = p[12] ^ w8;
    let w13 = p[13] ^ w9;
    let w14 = p[14] ^ w10;
    let w15 = p[15] ^ w11;
    let out = [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15];
    reveal_key_step_128(bytes16(p), rc, bytes16(out));
    return out;
}

@constant_time
fn expand_128_ct(key: [Secret<u8>; 16]) [[Secret<u8>; 16]; 11]
    ensures |rk| rk11_values(rk) == key_expand_128(bytes16(key))
{
    let k0 = key;
    let k1 = key_step_128_ct(k0, 0x01);
    let k2 = key_step_128_ct(k1, 0x02);
    let k3 = key_step_128_ct(k2, 0x04);
    let k4 = key_step_128_ct(k3, 0x08);
    let k5 = key_step_128_ct(k4, 0x10);
    let k6 = key_step_128_ct(k5, 0x20);
    let k7 = key_step_128_ct(k6, 0x40);
    let k8 = key_step_128_ct(k7, 0x80);
    let k9 = key_step_128_ct(k8, 0x1b);
    let k10 = key_step_128_ct(k9, 0x36);
    let rk = [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10];
    reveal_key_expand_128(bytes16(key), rk11_values(rk));
    return rk;
}

@constant_time
fn key_step_256_even_ct(prev2: [Secret<u8>; 16], prev1: [Secret<u8>; 16], rc: u8) [Secret<u8>; 16]
    ensures |r| bytes16(r) == key_step_256_even(bytes16(prev2), bytes16(prev1), rc)
{
    let w0 = prev2[0] ^ sbox_ct(prev1[13]) ^ Secret::new(rc);
    let w1 = prev2[1] ^ sbox_ct(prev1[14]);
    let w2 = prev2[2] ^ sbox_ct(prev1[15]);
    let w3 = prev2[3] ^ sbox_ct(prev1[12]);
    let w4 = prev2[4] ^ w0;
    let w5 = prev2[5] ^ w1;
    let w6 = prev2[6] ^ w2;
    let w7 = prev2[7] ^ w3;
    let w8 = prev2[8] ^ w4;
    let w9 = prev2[9] ^ w5;
    let w10 = prev2[10] ^ w6;
    let w11 = prev2[11] ^ w7;
    let w12 = prev2[12] ^ w8;
    let w13 = prev2[13] ^ w9;
    let w14 = prev2[14] ^ w10;
    let w15 = prev2[15] ^ w11;
    let out = [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15];
    reveal_key_step_256_even(bytes16(prev2), bytes16(prev1), rc, bytes16(out));
    return out;
}

@constant_time
fn key_step_256_odd_ct(prev2: [Secret<u8>; 16], prev1: [Secret<u8>; 16]) [Secret<u8>; 16]
    ensures |r| bytes16(r) == key_step_256_odd(bytes16(prev2), bytes16(prev1))
{
    let w0 = prev2[0] ^ sbox_ct(prev1[12]);
    let w1 = prev2[1] ^ sbox_ct(prev1[13]);
    let w2 = prev2[2] ^ sbox_ct(prev1[14]);
    let w3 = prev2[3] ^ sbox_ct(prev1[15]);
    let w4 = prev2[4] ^ w0;
    let w5 = prev2[5] ^ w1;
    let w6 = prev2[6] ^ w2;
    let w7 = prev2[7] ^ w3;
    let w8 = prev2[8] ^ w4;
    let w9 = prev2[9] ^ w5;
    let w10 = prev2[10] ^ w6;
    let w11 = prev2[11] ^ w7;
    let w12 = prev2[12] ^ w8;
    let w13 = prev2[13] ^ w9;
    let w14 = prev2[14] ^ w10;
    let w15 = prev2[15] ^ w11;
    let out = [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15];
    reveal_key_step_256_odd(bytes16(prev2), bytes16(prev1), bytes16(out));
    return out;
}

@constant_time
fn expand_256_ct(key: [Secret<u8>; 32]) [[Secret<u8>; 16]; 15]
    ensures |rk| rk15_values(rk) == key_expand_256(bytes32(key))
{
    let k0: [Secret<u8>; 16] = [
        key[0],
        key[1],
        key[2],
        key[3],
        key[4],
        key[5],
        key[6],
        key[7],
        key[8],
        key[9],
        key[10],
        key[11],
        key[12],
        key[13],
        key[14],
        key[15],
    ];
    let k1: [Secret<u8>; 16] = [
        key[16],
        key[17],
        key[18],
        key[19],
        key[20],
        key[21],
        key[22],
        key[23],
        key[24],
        key[25],
        key[26],
        key[27],
        key[28],
        key[29],
        key[30],
        key[31],
    ];
    let k2 = key_step_256_even_ct(k0, k1, 0x01);
    let k3 = key_step_256_odd_ct(k1, k2);
    let k4 = key_step_256_even_ct(k2, k3, 0x02);
    let k5 = key_step_256_odd_ct(k3, k4);
    let k6 = key_step_256_even_ct(k4, k5, 0x04);
    let k7 = key_step_256_odd_ct(k5, k6);
    let k8 = key_step_256_even_ct(k6, k7, 0x08);
    let k9 = key_step_256_odd_ct(k7, k8);
    let k10 = key_step_256_even_ct(k8, k9, 0x10);
    let k11 = key_step_256_odd_ct(k9, k10);
    let k12 = key_step_256_even_ct(k10, k11, 0x20);
    let k13 = key_step_256_odd_ct(k11, k12);
    let k14 = key_step_256_even_ct(k12, k13, 0x40);
    let rk = [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14];
    reveal_key_expand_256(bytes32(key), rk15_values(rk));
    return rk;
}

// ---- Software AES-128 / AES-256 block ciphers ----

@constant_time
fn inv_last_std_ct(s: [Secret<u8>; 16], rk: [Secret<u8>; 16]) [Secret<u8>; 16]
    ensures |r| bytes16(r) == aes_inv_last_std(bytes16(s), bytes16(rk))
{
    reveal_aes_inv_last_std(bytes16(s), bytes16(rk));
    return xor16_ct(inv_sub_bytes_ct(inv_shift_rows_ct(s)), rk);
}

@constant_time
fn encrypt_128_sw(rk: [[Secret<u8>; 16]; 11], block: [Secret<u8>; 16]) [Secret<u8>; 16]
    ensures |r| bytes16(r) == encrypt_128_rk(rk11_values(rk), bytes16(block))
{
    rk11_index(rk, 0);
    let mut s = xor16_ct(block, rk[0]);
    let mut r: u32 = 0;
    while r < 9
        invariant r <= 9
        invariant bytes16(s) == enc_rounds_128(rk11_values(rk), bytes16(block), r)
    {
        rk11_index(rk, (r + 1) as usize);
        s = enc_round_ct(s, rk[(r + 1) as usize]);
        r += 1;
    }
    rk11_index(rk, 10);
    reveal_encrypt_128_rk(rk11_values(rk), bytes16(block));
    assert r == 9 by {};
    return enc_last_ct(s, rk[10]);
}

@constant_time
fn decrypt_128_sw(rk: [[Secret<u8>; 16]; 11], block: [Secret<u8>; 16]) [Secret<u8>; 16]
    ensures |r| bytes16(r) == decrypt_128_rk(rk11_values(rk), bytes16(block))
{
    rk11_index(rk, 10);
    let mut s = xor16_ct(block, rk[10]);
    let mut r: u32 = 0;
    while r < 9
        invariant r <= 9
        invariant bytes16(s) == dec_rounds_128(rk11_values(rk), bytes16(block), r)
    {
        let idx = (10 - (r + 1)) as usize;
        rk11_index(rk, idx);
        s = inv_round_std_ct(s, rk[idx]);
        r += 1;
    }
    rk11_index(rk, 0);
    reveal_decrypt_128_rk(rk11_values(rk), bytes16(block));
    assert r == 9 by {};
    return inv_last_std_ct(s, rk[0]);
}

@constant_time
fn encrypt_256_sw(rk: [[Secret<u8>; 16]; 15], block: [Secret<u8>; 16]) [Secret<u8>; 16]
    ensures |r| bytes16(r) == encrypt_256_rk(rk15_values(rk), bytes16(block))
{
    rk15_index(rk, 0);
    let mut s = xor16_ct(block, rk[0]);
    let mut r: u32 = 0;
    while r < 13
        invariant r <= 13
        invariant bytes16(s) == enc_rounds_256(rk15_values(rk), bytes16(block), r)
    {
        rk15_index(rk, (r + 1) as usize);
        s = enc_round_ct(s, rk[(r + 1) as usize]);
        r += 1;
    }
    rk15_index(rk, 14);
    reveal_encrypt_256_rk(rk15_values(rk), bytes16(block));
    assert r == 13 by {};
    return enc_last_ct(s, rk[14]);
}

@constant_time
fn decrypt_256_sw(rk: [[Secret<u8>; 16]; 15], block: [Secret<u8>; 16]) [Secret<u8>; 16]
    ensures |r| bytes16(r) == decrypt_256_rk(rk15_values(rk), bytes16(block))
{
    rk15_index(rk, 14);
    let mut s = xor16_ct(block, rk[14]);
    let mut r: u32 = 0;
    while r < 13
        invariant r <= 13
        invariant bytes16(s) == dec_rounds_256(rk15_values(rk), bytes16(block), r)
    {
        let idx = (14 - (r + 1)) as usize;
        rk15_index(rk, idx);
        s = inv_round_std_ct(s, rk[idx]);
        r += 1;
    }
    rk15_index(rk, 0);
    reveal_decrypt_256_rk(rk15_values(rk), bytes16(block));
    assert r == 13 by {};
    return inv_last_std_ct(s, rk[0]);
}

// ---- Hardware AES-NI (x86-64) block ciphers ----

@constant_time
@arch(x86_64)
@target_feature([cpu::Feature::Aesni])
fn encrypt_128_x64(rk: [[Secret<u8>; 16]; 11], block: [Secret<u8>; 16]) [Secret<u8>; 16]
    ensures |r| bytes16(r) == encrypt_128_rk(rk11_values(rk), bytes16(block))
{
    rk11_index(rk, 0);
    let mut s = xor16_ct(block, rk[0]);
    let mut r: u32 = 0;
    while r < 9
        invariant r <= 9
        invariant bytes16(s) == enc_rounds_128(rk11_values(rk), bytes16(block), r)
    {
        rk11_index(rk, (r + 1) as usize);
        s = aesenc(s, rk[(r + 1) as usize]);
        r += 1;
    }
    rk11_index(rk, 10);
    reveal_encrypt_128_rk(rk11_values(rk), bytes16(block));
    assert r == 9 by {};
    return aesenclast(s, rk[10]);
}

@constant_time
@arch(x86_64)
@target_feature([cpu::Feature::Aesni])
fn decrypt_128_x64(rk: [[Secret<u8>; 16]; 11], block: [Secret<u8>; 16]) [Secret<u8>; 16]
    ensures |r| bytes16(r) == decrypt_128_rk(rk11_values(rk), bytes16(block))
{
    rk11_index(rk, 10);
    let mut s = xor16_ct(block, rk[10]);
    let mut r: u32 = 0;
    while r < 9
        invariant r <= 9
        invariant bytes16(s) == dec_rounds_128(rk11_values(rk), bytes16(block), r)
    {
        let idx = (10 - (r + 1)) as usize;
        rk11_index(rk, idx);
        dec_std_eq_equiv(bytes16(s), bytes16(rk[idx]));
        s = aesdec(s, aesimc_x64(rk[idx]));
        r += 1;
    }
    rk11_index(rk, 0);
    dec_last_eq_std(bytes16(s), bytes16(rk[0]));
    reveal_decrypt_128_rk(rk11_values(rk), bytes16(block));
    assert r == 9 by {};
    return aesdeclast(s, rk[0]);
}

@constant_time
@arch(x86_64)
@target_feature([cpu::Feature::Aesni])
fn encrypt_256_x64(rk: [[Secret<u8>; 16]; 15], block: [Secret<u8>; 16]) [Secret<u8>; 16]
    ensures |r| bytes16(r) == encrypt_256_rk(rk15_values(rk), bytes16(block))
{
    rk15_index(rk, 0);
    let mut s = xor16_ct(block, rk[0]);
    let mut r: u32 = 0;
    while r < 13
        invariant r <= 13
        invariant bytes16(s) == enc_rounds_256(rk15_values(rk), bytes16(block), r)
    {
        rk15_index(rk, (r + 1) as usize);
        s = aesenc(s, rk[(r + 1) as usize]);
        r += 1;
    }
    rk15_index(rk, 14);
    reveal_encrypt_256_rk(rk15_values(rk), bytes16(block));
    assert r == 13 by {};
    return aesenclast(s, rk[14]);
}

@constant_time
@arch(x86_64)
@target_feature([cpu::Feature::Aesni])
fn decrypt_256_x64(rk: [[Secret<u8>; 16]; 15], block: [Secret<u8>; 16]) [Secret<u8>; 16]
    ensures |r| bytes16(r) == decrypt_256_rk(rk15_values(rk), bytes16(block))
{
    rk15_index(rk, 14);
    let mut s = xor16_ct(block, rk[14]);
    let mut r: u32 = 0;
    while r < 13
        invariant r <= 13
        invariant bytes16(s) == dec_rounds_256(rk15_values(rk), bytes16(block), r)
    {
        let idx = (14 - (r + 1)) as usize;
        rk15_index(rk, idx);
        dec_std_eq_equiv(bytes16(s), bytes16(rk[idx]));
        s = aesdec(s, aesimc_x64(rk[idx]));
        r += 1;
    }
    rk15_index(rk, 0);
    dec_last_eq_std(bytes16(s), bytes16(rk[0]));
    reveal_decrypt_256_rk(rk15_values(rk), bytes16(block));
    assert r == 13 by {};
    return aesdeclast(s, rk[0]);
}

// ---- Hardware FEAT_AES (aarch64) block ciphers ----

@constant_time
@arch(aarch64)
@target_feature([cpu::Feature::Aes])
fn encrypt_128_a64(rk: [[Secret<u8>; 16]; 11], block: [Secret<u8>; 16]) [Secret<u8>; 16]
    ensures |r| bytes16(r) == encrypt_128_rk(rk11_values(rk), bytes16(block))
{
    rk11_index(rk, 0);
    let mut s = block;
    let mut r: u32 = 0;
    while r < 9
        invariant r <= 9
        invariant aes_add_round_key(bytes16(s), rk11_values(rk)[r as usize]) == enc_rounds_128(
            rk11_values(rk),
            bytes16(block),
            r,
        )
    {
        rk11_index(rk, r as usize);
        rk11_index(rk, (r + 1) as usize);
        arm_enc_step(bytes16(s), bytes16(rk[r as usize]), bytes16(rk[(r + 1) as usize]));
        s = aesmc(aese(s, rk[r as usize]));
        r += 1;
    }
    rk11_index(rk, 9);
    rk11_index(rk, 10);
    arm_enc_final(bytes16(s), bytes16(rk[9]), bytes16(rk[10]));
    reveal_encrypt_128_rk(rk11_values(rk), bytes16(block));
    assert r == 9 by {};
    return xor16_ct(aese(s, rk[9]), rk[10]);
}

@constant_time
@arch(aarch64)
@target_feature([cpu::Feature::Aes])
fn decrypt_128_a64(rk: [[Secret<u8>; 16]; 11], block: [Secret<u8>; 16]) [Secret<u8>; 16]
    ensures |r| bytes16(r) == decrypt_128_rk(rk11_values(rk), bytes16(block))
{
    rk11_index(rk, 10);
    let mut s = block;
    let mut k = rk[10];
    let mut r: u32 = 0;
    while r < 9
        invariant r <= 9
        invariant aes_add_round_key(bytes16(s), bytes16(k)) == dec_rounds_128(rk11_values(rk), bytes16(block), r)
    {
        let idx = (10 - (r + 1)) as usize;
        rk11_index(rk, idx);
        arm_dec_step(bytes16(s), bytes16(k), bytes16(rk[idx]));
        s = aesimc_a64(aesd(s, k));
        k = aesimc_a64(rk[idx]);
        r += 1;
    }
    rk11_index(rk, 0);
    arm_dec_final(bytes16(s), bytes16(k), bytes16(rk[0]));
    reveal_decrypt_128_rk(rk11_values(rk), bytes16(block));
    assert r == 9 by {};
    return xor16_ct(aesd(s, k), rk[0]);
}

@constant_time
@arch(aarch64)
@target_feature([cpu::Feature::Aes])
fn encrypt_256_a64(rk: [[Secret<u8>; 16]; 15], block: [Secret<u8>; 16]) [Secret<u8>; 16]
    ensures |r| bytes16(r) == encrypt_256_rk(rk15_values(rk), bytes16(block))
{
    rk15_index(rk, 0);
    let mut s = block;
    let mut r: u32 = 0;
    while r < 13
        invariant r <= 13
        invariant aes_add_round_key(bytes16(s), rk15_values(rk)[r as usize]) == enc_rounds_256(
            rk15_values(rk),
            bytes16(block),
            r,
        )
    {
        rk15_index(rk, r as usize);
        rk15_index(rk, (r + 1) as usize);
        arm_enc_step(bytes16(s), bytes16(rk[r as usize]), bytes16(rk[(r + 1) as usize]));
        s = aesmc(aese(s, rk[r as usize]));
        r += 1;
    }
    rk15_index(rk, 13);
    rk15_index(rk, 14);
    arm_enc_final(bytes16(s), bytes16(rk[13]), bytes16(rk[14]));
    reveal_encrypt_256_rk(rk15_values(rk), bytes16(block));
    assert r == 13 by {};
    return xor16_ct(aese(s, rk[13]), rk[14]);
}

@constant_time
@arch(aarch64)
@target_feature([cpu::Feature::Aes])
fn decrypt_256_a64(rk: [[Secret<u8>; 16]; 15], block: [Secret<u8>; 16]) [Secret<u8>; 16]
    ensures |r| bytes16(r) == decrypt_256_rk(rk15_values(rk), bytes16(block))
{
    rk15_index(rk, 14);
    let mut s = block;
    let mut k = rk[14];
    let mut r: u32 = 0;
    while r < 13
        invariant r <= 13
        invariant aes_add_round_key(bytes16(s), bytes16(k)) == dec_rounds_256(rk15_values(rk), bytes16(block), r)
    {
        let idx = (14 - (r + 1)) as usize;
        rk15_index(rk, idx);
        arm_dec_step(bytes16(s), bytes16(k), bytes16(rk[idx]));
        s = aesimc_a64(aesd(s, k));
        k = aesimc_a64(rk[idx]);
        r += 1;
    }
    rk15_index(rk, 0);
    arm_dec_final(bytes16(s), bytes16(k), bytes16(rk[0]));
    reveal_decrypt_256_rk(rk15_values(rk), bytes16(block));
    assert r == 13 by {};
    return xor16_ct(aesd(s, k), rk[0]);
}

// ---- Constant-time software & hardware GHASH multiply ----

@constant_time
fn load_be64_hi(b: [Secret<u8>; 16]) Secret<u64>
    ensures |r| r.value() == be_u64_at(bytes16(b), 0)
{
    let b0 = b[0].cast::<u64>();
    let b1 = b[1].cast::<u64>();
    let b2 = b[2].cast::<u64>();
    let b3 = b[3].cast::<u64>();
    let b4 = b[4].cast::<u64>();
    let b5 = b[5].cast::<u64>();
    let b6 = b[6].cast::<u64>();
    let b7 = b[7].cast::<u64>();
    return b0 << 56 | b1 << 48 | b2 << 40 | b3 << 32 | b4 << 24 | b5 << 16 | b6 << 8 | b7;
}

@constant_time
fn load_be64_lo(b: [Secret<u8>; 16]) Secret<u64>
    ensures |r| r.value() == be_u64_at(bytes16(b), 8)
{
    let b0 = b[8].cast::<u64>();
    let b1 = b[9].cast::<u64>();
    let b2 = b[10].cast::<u64>();
    let b3 = b[11].cast::<u64>();
    let b4 = b[12].cast::<u64>();
    let b5 = b[13].cast::<u64>();
    let b6 = b[14].cast::<u64>();
    let b7 = b[15].cast::<u64>();
    return b0 << 56 | b1 << 48 | b2 << 40 | b3 << 32 | b4 << 24 | b5 << 16 | b6 << 8 | b7;
}

@always_inline
@constant_time
const fn xor_if_bit64(z: Secret<u64>, v: Secret<u64>, bit: Secret<u64>) Secret<u64>
    requires bit.value() <= 1
    ensures |r| r.value() == if bit.value() != 0 {
        z.value() ^ v.value()
    } else {
        z.value()
    }
{
    return z ^ v & Secret::new(0u64) - bit;
}

@constant_time
fn ghash_mul_sw(x: [Secret<u8>; 16], y: [Secret<u8>; 16]) [Secret<u8>; 16]
    ensures |r| bytes16(r) == ghash_mul_spec(bytes16(x), bytes16(y))
{
    let xhi = load_be64_hi(x);
    let xlo = load_be64_lo(x);
    let mut vhi = load_be64_hi(y);
    let mut vlo = load_be64_lo(y);
    let mut zhi = Secret::new(0u64);
    let mut zlo = Secret::new(0u64);
    let one = Secret::new(1u64);
    let poly = Secret::new(0xE100000000000000u64);
    let mut i: u32 = 0;
    while i < 128
        invariant i <= 128
        invariant ghash_mul_loop(xhi.value(), xlo.value(), vhi.value(), vlo.value(), zhi.value(), zlo.value(), i) == ghash_mul_loop(
            be_u64_at(bytes16(x), 0),
            be_u64_at(bytes16(x), 8),
            be_u64_at(bytes16(y), 0),
            be_u64_at(bytes16(y), 8),
            0,
            0,
            0,
        )
    {
        let bit = if i < 64 {
            xhi >> (63 - i) as usize & one
        } else {
            xlo >> (127 - i) as usize & one
        };
        let nzhi = xor_if_bit64(zhi, vhi, bit);
        let nzlo = xor_if_bit64(zlo, vlo, bit);
        let lsb = vlo & one;
        let nvlo = vlo >> 1 | vhi << 63;
        let nvhi = xor_if_bit64(vhi >> 1, poly, lsb);
        ghash_mul_step(
            xhi.value(),
            xlo.value(),
            vhi.value(),
            vlo.value(),
            zhi.value(),
            zlo.value(),
            i,
            nzhi.value(),
            nzlo.value(),
            nvhi.value(),
            nvlo.value(),
        );
        zhi = nzhi;
        zlo = nzlo;
        vhi = nvhi;
        vlo = nvlo;
        i += 1;
    }
    assert i == 128 by {};
    reveal_ghash_mul_spec(bytes16(x), bytes16(y), zhi.value(), zlo.value());
    return [
        (zhi >> 56).cast::<u8>(),
        (zhi >> 48).cast::<u8>(),
        (zhi >> 40).cast::<u8>(),
        (zhi >> 32).cast::<u8>(),
        (zhi >> 24).cast::<u8>(),
        (zhi >> 16).cast::<u8>(),
        (zhi >> 8).cast::<u8>(),
        zhi.cast::<u8>(),
        (zlo >> 56).cast::<u8>(),
        (zlo >> 48).cast::<u8>(),
        (zlo >> 40).cast::<u8>(),
        (zlo >> 32).cast::<u8>(),
        (zlo >> 24).cast::<u8>(),
        (zlo >> 16).cast::<u8>(),
        (zlo >> 8).cast::<u8>(),
        zlo.cast::<u8>(),
    ];
}

// ---- Architecture dispatch ----

@always_inline
@arch(aarch64)
fn hw_aes_ok() bool {
    return detect::has(cpu::Feature::Aes);
}

@always_inline
@arch(x86_64)
fn hw_aes_ok() bool {
    return detect::has(cpu::Feature::Aesni);
}

@arch(wasm32)
const fn hw_aes_ok() bool {
    return false;
}

@always_inline
@arch(aarch64)
fn hw_gcm_ok() (bool, bool) {
    let aes_bit = 1u64 << cpu::Feature::Aes as u64;
    let pmull_bit = 1u64 << cpu::Feature::Pmull as u64;
    if (TARGET_FEATURES[0] & (aes_bit | pmull_bit)) == (aes_bit | pmull_bit) {
        return (true, true);
    }
    let f = detect::features();
    return (f.has(cpu::Feature::Aes), f.has(cpu::Feature::Pmull));
}

@always_inline
@arch(x86_64)
fn hw_gcm_ok() (bool, bool) {
    let aes_bit = 1u64 << cpu::Feature::Aesni as u64;
    let clmul_bit = 1u64 << cpu::Feature::Pclmulqdq as u64;
    if (TARGET_FEATURES[0] & (aes_bit | clmul_bit)) == (aes_bit | clmul_bit) {
        return (true, true);
    }
    let f = detect::features();
    return (f.has(cpu::Feature::Aesni), f.has(cpu::Feature::Pclmulqdq));
}

@arch(wasm32)
const fn hw_gcm_ok() (bool, bool) {
    return (false, false);
}

@constant_time
@arch(aarch64)
fn encrypt_128_on(rk: [[Secret<u8>; 16]; 11], block: [Secret<u8>; 16], hw: bool) [Secret<u8>; 16]
    ensures |r| bytes16(r) == encrypt_128_rk(rk11_values(rk), bytes16(block))
{
    if hw {
        return unsafe encrypt_128_a64(rk, block);
    }
    return encrypt_128_sw(rk, block);
}

@constant_time
@arch(x86_64)
fn encrypt_128_on(rk: [[Secret<u8>; 16]; 11], block: [Secret<u8>; 16], hw: bool) [Secret<u8>; 16]
    ensures |r| bytes16(r) == encrypt_128_rk(rk11_values(rk), bytes16(block))
{
    if hw {
        return unsafe encrypt_128_x64(rk, block);
    }
    return encrypt_128_sw(rk, block);
}

@constant_time
@arch(wasm32)
fn encrypt_128_on(rk: [[Secret<u8>; 16]; 11], block: [Secret<u8>; 16], _hw: bool) [Secret<u8>; 16]
    ensures |r| bytes16(r) == encrypt_128_rk(rk11_values(rk), bytes16(block))
{
    return encrypt_128_sw(rk, block);
}

@constant_time
@arch(aarch64)
fn decrypt_128_on(rk: [[Secret<u8>; 16]; 11], block: [Secret<u8>; 16], hw: bool) [Secret<u8>; 16]
    ensures |r| bytes16(r) == decrypt_128_rk(rk11_values(rk), bytes16(block))
{
    if hw {
        return unsafe decrypt_128_a64(rk, block);
    }
    return decrypt_128_sw(rk, block);
}

@constant_time
@arch(x86_64)
fn decrypt_128_on(rk: [[Secret<u8>; 16]; 11], block: [Secret<u8>; 16], hw: bool) [Secret<u8>; 16]
    ensures |r| bytes16(r) == decrypt_128_rk(rk11_values(rk), bytes16(block))
{
    if hw {
        return unsafe decrypt_128_x64(rk, block);
    }
    return decrypt_128_sw(rk, block);
}

@constant_time
@arch(wasm32)
fn decrypt_128_on(rk: [[Secret<u8>; 16]; 11], block: [Secret<u8>; 16], _hw: bool) [Secret<u8>; 16]
    ensures |r| bytes16(r) == decrypt_128_rk(rk11_values(rk), bytes16(block))
{
    return decrypt_128_sw(rk, block);
}

@constant_time
@arch(aarch64)
fn encrypt_256_on(rk: [[Secret<u8>; 16]; 15], block: [Secret<u8>; 16], hw: bool) [Secret<u8>; 16]
    ensures |r| bytes16(r) == encrypt_256_rk(rk15_values(rk), bytes16(block))
{
    if hw {
        return unsafe encrypt_256_a64(rk, block);
    }
    return encrypt_256_sw(rk, block);
}

@constant_time
@arch(x86_64)
fn encrypt_256_on(rk: [[Secret<u8>; 16]; 15], block: [Secret<u8>; 16], hw: bool) [Secret<u8>; 16]
    ensures |r| bytes16(r) == encrypt_256_rk(rk15_values(rk), bytes16(block))
{
    if hw {
        return unsafe encrypt_256_x64(rk, block);
    }
    return encrypt_256_sw(rk, block);
}

@constant_time
@arch(wasm32)
fn encrypt_256_on(rk: [[Secret<u8>; 16]; 15], block: [Secret<u8>; 16], _hw: bool) [Secret<u8>; 16]
    ensures |r| bytes16(r) == encrypt_256_rk(rk15_values(rk), bytes16(block))
{
    return encrypt_256_sw(rk, block);
}

@constant_time
@arch(aarch64)
fn decrypt_256_on(rk: [[Secret<u8>; 16]; 15], block: [Secret<u8>; 16], hw: bool) [Secret<u8>; 16]
    ensures |r| bytes16(r) == decrypt_256_rk(rk15_values(rk), bytes16(block))
{
    if hw {
        return unsafe decrypt_256_a64(rk, block);
    }
    return decrypt_256_sw(rk, block);
}

@constant_time
@arch(x86_64)
fn decrypt_256_on(rk: [[Secret<u8>; 16]; 15], block: [Secret<u8>; 16], hw: bool) [Secret<u8>; 16]
    ensures |r| bytes16(r) == decrypt_256_rk(rk15_values(rk), bytes16(block))
{
    if hw {
        return unsafe decrypt_256_x64(rk, block);
    }
    return decrypt_256_sw(rk, block);
}

@constant_time
@arch(wasm32)
fn decrypt_256_on(rk: [[Secret<u8>; 16]; 15], block: [Secret<u8>; 16], _hw: bool) [Secret<u8>; 16]
    ensures |r| bytes16(r) == decrypt_256_rk(rk15_values(rk), bytes16(block))
{
    return decrypt_256_sw(rk, block);
}

@constant_time
@arch(aarch64)
fn ghash_mul_on(x: [Secret<u8>; 16], y: [Secret<u8>; 16], hw: bool) [Secret<u8>; 16]
    ensures |r| bytes16(r) == ghash_mul_spec(bytes16(x), bytes16(y))
{
    if hw {
        return unsafe ghash_mul_a64(x, y);
    }
    return ghash_mul_sw(x, y);
}

@constant_time
@arch(x86_64)
fn ghash_mul_on(x: [Secret<u8>; 16], y: [Secret<u8>; 16], hw: bool) [Secret<u8>; 16]
    ensures |r| bytes16(r) == ghash_mul_spec(bytes16(x), bytes16(y))
{
    if hw {
        return unsafe ghash_mul_x64(x, y);
    }
    return ghash_mul_sw(x, y);
}

@constant_time
@arch(wasm32)
fn ghash_mul_on(x: [Secret<u8>; 16], y: [Secret<u8>; 16], _hw: bool) [Secret<u8>; 16]
    ensures |r| bytes16(r) == ghash_mul_spec(bytes16(x), bytes16(y))
{
    return ghash_mul_sw(x, y);
}

// ---- GCM helpers ----

@constant_time
const fn ctr_block_ct(nonce: [u8; 12], ctr: u32) [Secret<u8>; 16]
    ensures |r| bytes16(r) == gcm_ctr_block(nonce, ctr)
{
    reveal_gcm_ctr_block(nonce, ctr);
    return [
        Secret::new(nonce[0]),
        Secret::new(nonce[1]),
        Secret::new(nonce[2]),
        Secret::new(nonce[3]),
        Secret::new(nonce[4]),
        Secret::new(nonce[5]),
        Secret::new(nonce[6]),
        Secret::new(nonce[7]),
        Secret::new(nonce[8]),
        Secret::new(nonce[9]),
        Secret::new(nonce[10]),
        Secret::new(nonce[11]),
        Secret::new((ctr >> 24) as u8),
        Secret::new((ctr >> 16) as u8),
        Secret::new((ctr >> 8) as u8),
        Secret::new(ctr as u8),
    ];
}

@constant_time
const fn ghash_byte_ct(data: []Secret<u8>, p: usize) Secret<u8>
    ensures |r| r.value() == ghash_byte(data.view(), p as int)
{
    if p < data.len() {
        return data[p];
    }
    return Secret::new(0u8);
}

@constant_time
const fn ghash_block_ct(data: []Secret<u8>, b: usize) [Secret<u8>; 16]
    requires b as int * 16 < data.len() as int
    ensures |r| bytes16(r) == ghash_block(data.view(), b as int)
{
    let p = b * 16;
    return [
        ghash_byte_ct(data, p),
        ghash_byte_ct(data, p + 1),
        ghash_byte_ct(data, p + 2),
        ghash_byte_ct(data, p + 3),
        ghash_byte_ct(data, p + 4),
        ghash_byte_ct(data, p + 5),
        ghash_byte_ct(data, p + 6),
        ghash_byte_ct(data, p + 7),
        ghash_byte_ct(data, p + 8),
        ghash_byte_ct(data, p + 9),
        ghash_byte_ct(data, p + 10),
        ghash_byte_ct(data, p + 11),
        ghash_byte_ct(data, p + 12),
        ghash_byte_ct(data, p + 13),
        ghash_byte_ct(data, p + 14),
        ghash_byte_ct(data, p + 15),
    ];
}

@constant_time
fn ghash_absorb_ct(h: [Secret<u8>; 16], data: []Secret<u8>, init: [Secret<u8>; 16], hw_clmul: bool) [Secret<u8>; 16]
    ensures |r| bytes16(r) == ghash_acc(bytes16(h), data.view(), (data.len() as int + 15) / 16, bytes16(init))
{
    let nb = data.len() / 16 + if data.len() % 16 != 0 {
        1usize
    } else {
        0usize
    };
    let mut y = init;
    let mut b: usize = 0;
    while b < nb
        invariant b <= nb
        invariant bytes16(y) == ghash_acc(bytes16(h), data.view(), b as int, bytes16(init))
    {
        let blk = ghash_block_ct(data, b);
        y = ghash_mul_on(xor16_ct(y, blk), h, hw_clmul);
        b += 1;
    }
    assert b as int == (data.len() as int + 15) / 16 by {};
    return y;
}

@constant_time
const fn ghash_len_block_ct(aad_len: usize, ct_len: usize) [Secret<u8>; 16]
    ensures |r| bytes16(r) == ghash_len_block(aad_len as nat, ct_len as nat)
{
    let ab = (aad_len as u64).wrapping_mul(8);
    let cb = (ct_len as u64).wrapping_mul(8);
    return [
        Secret::new((ab >> 56) as u8),
        Secret::new((ab >> 48) as u8),
        Secret::new((ab >> 40) as u8),
        Secret::new((ab >> 32) as u8),
        Secret::new((ab >> 24) as u8),
        Secret::new((ab >> 16) as u8),
        Secret::new((ab >> 8) as u8),
        Secret::new(ab as u8),
        Secret::new((cb >> 56) as u8),
        Secret::new((cb >> 48) as u8),
        Secret::new((cb >> 40) as u8),
        Secret::new((cb >> 32) as u8),
        Secret::new((cb >> 24) as u8),
        Secret::new((cb >> 16) as u8),
        Secret::new((cb >> 8) as u8),
        Secret::new(cb as u8),
    ];
}

@constant_time
fn ghash_full_ct(h: [Secret<u8>; 16], aad: []Secret<u8>, ct: []Secret<u8>, hw_clmul: bool) [Secret<u8>; 16]
    ensures |r| bytes16(r) == ghash_full(bytes16(h), aad.view(), ct.view())
{
    let z = Secret::new(0u8);
    let zero = [z, z, z, z, z, z, z, z, z, z, z, z, z, z, z, z];
    let y1 = ghash_absorb_ct(h, aad, zero, hw_clmul);
    let y2 = ghash_absorb_ct(h, ct, y1, hw_clmul);
    let lb = ghash_len_block_ct(aad.len(), ct.len());
    reveal_ghash_full(bytes16(h), aad.view(), ct.view());
    return ghash_mul_on(xor16_ct(y2, lb), h, hw_clmul);
}

@constant_time
fn gctr_128_ct(
    key: [Secret<u8>; 16],
    rk: [[Secret<u8>; 16]; 11],
    nonce: [u8; 12],
    src: []Secret<u8>,
    dst: []mut Secret<u8>,
    hw_aes: bool,
)
    requires rk11_values(rk) == key_expand_128(bytes16(key))
    requires dst.len() == src.len()
    ensures dst.len() == src.len()
    ensures forall k in 0..src.len() {
        dst.view()[k as int].value() == (src[k].value() ^ gctr_stream_128(bytes16(key), nonce, k as int))
    }
{
    let n = src.len();
    let nb = n / 16 + if n % 16 != 0 {
        1usize
    } else {
        0usize
    };
    let mut b: usize = 0;
    while b < nb
        invariant dst.len() == n
        invariant b <= nb
        invariant forall k in 0..n {
            k as int < b as int * 16 ==> dst.view()[k as int].value() == (src[k].value() ^ gctr_stream_128(
                bytes16(key),
                nonce,
                k as int,
            ))
        }
    {
        let ctr = 2u32.wrapping_add(b as u32);
        let cb = ctr_block_ct(nonce, ctr);
        reveal_encrypt_128(bytes16(key), bytes16(cb));
        let ks = encrypt_128_on(rk, cb, hw_aes);
        let base = b * 16;
        let rem = if n - base < 16 {
            n - base
        } else {
            16
        };
        let mut j: usize = 0;
        while j < rem
            invariant j <= rem
            invariant dst.len() == n
            invariant forall k in 0..n {
                k as int < base as int + j as int ==> dst.view()[k as int].value() == (src[k].value() ^ gctr_stream_128(
                    bytes16(key),
                    nonce,
                    k as int,
                ))
            }
        {
            bytes16_index(ks, j);
            assert (base as int + j as int) / 16 == b as int && (base as int + j as int) % 16 == j as int by {};
            reveal_gctr_stream_128(bytes16(key), nonce, (base + j) as int);
            dst[base + j] = src[base + j] ^ ks[j];
            j += 1;
        }
        b += 1;
    }
}

@constant_time
fn gctr_256_ct(
    key: [Secret<u8>; 32],
    rk: [[Secret<u8>; 16]; 15],
    nonce: [u8; 12],
    src: []Secret<u8>,
    dst: []mut Secret<u8>,
    hw_aes: bool,
)
    requires rk15_values(rk) == key_expand_256(bytes32(key))
    requires dst.len() == src.len()
    ensures dst.len() == src.len()
    ensures forall k in 0..src.len() {
        dst.view()[k as int].value() == (src[k].value() ^ gctr_stream_256(bytes32(key), nonce, k as int))
    }
{
    let n = src.len();
    let nb = n / 16 + if n % 16 != 0 {
        1usize
    } else {
        0usize
    };
    let mut b: usize = 0;
    while b < nb
        invariant dst.len() == n
        invariant b <= nb
        invariant forall k in 0..n {
            k as int < b as int * 16 ==> dst.view()[k as int].value() == (src[k].value() ^ gctr_stream_256(
                bytes32(key),
                nonce,
                k as int,
            ))
        }
    {
        let ctr = 2u32.wrapping_add(b as u32);
        let cb = ctr_block_ct(nonce, ctr);
        reveal_encrypt_256(bytes32(key), bytes16(cb));
        let ks = encrypt_256_on(rk, cb, hw_aes);
        let base = b * 16;
        let rem = if n - base < 16 {
            n - base
        } else {
            16
        };
        let mut j: usize = 0;
        while j < rem
            invariant j <= rem
            invariant dst.len() == n
            invariant forall k in 0..n {
                k as int < base as int + j as int ==> dst.view()[k as int].value() == (src[k].value() ^ gctr_stream_256(
                    bytes32(key),
                    nonce,
                    k as int,
                ))
            }
        {
            bytes16_index(ks, j);
            assert (base as int + j as int) / 16 == b as int && (base as int + j as int) % 16 == j as int by {};
            reveal_gctr_stream_256(bytes32(key), nonce, (base + j) as int);
            dst[base + j] = src[base + j] ^ ks[j];
            j += 1;
        }
        b += 1;
    }
}

@constant_time
const fn differ_u8(d: Secret<u8>, x: Secret<u8>, y: Secret<u8>) Secret<u8>
    ensures |o| o.value() >= d.value()
    ensures |o| o.value() == 0 ==> x.value() == y.value()
    ensures |o| x.value() == y.value() ==> o.value() == d.value()
{
    return d | x ^ y;
}

@constant_time
fn tags_equal_ct(a: [Secret<u8>; 16], b: [Secret<u8>; 16]) Secret<bool>
    ensures |e| e.value() == (bytes16(a) == bytes16(b))
{
    let d0 = Secret::new(0u8);
    let d1 = differ_u8(d0, a[0], b[0]);
    let d2 = differ_u8(d1, a[1], b[1]);
    let d3 = differ_u8(d2, a[2], b[2]);
    let d4 = differ_u8(d3, a[3], b[3]);
    let d5 = differ_u8(d4, a[4], b[4]);
    let d6 = differ_u8(d5, a[5], b[5]);
    let d7 = differ_u8(d6, a[6], b[6]);
    let d8 = differ_u8(d7, a[7], b[7]);
    let d9 = differ_u8(d8, a[8], b[8]);
    let d10 = differ_u8(d9, a[9], b[9]);
    let d11 = differ_u8(d10, a[10], b[10]);
    let d12 = differ_u8(d11, a[11], b[11]);
    let d13 = differ_u8(d12, a[12], b[12]);
    let d14 = differ_u8(d13, a[13], b[13]);
    let d15 = differ_u8(d14, a[14], b[14]);
    let d16 = differ_u8(d15, a[15], b[15]);
    return d16.eq(Secret::new(0u8));
}

@constant_time
fn gcm_seal_128_with(
    key: [Secret<u8>; 16],
    nonce: [u8; 12],
    aad: []Secret<u8>,
    plaintext: []Secret<u8>,
    ciphertext: []mut Secret<u8>,
    hw_aes: bool,
    hw_clmul: bool,
) [Secret<u8>; 16]
    requires ciphertext.len() == plaintext.len()
    ensures ciphertext.len() == plaintext.len()
    ensures forall k in 0..plaintext.len() {
        ciphertext.view()[k as int].value() == (plaintext[k].value() ^ gctr_stream_128(bytes16(key), nonce, k as int))
    }
    ensures |t| bytes16(t) == gcm_tag_128(bytes16(key), nonce, aad.view(), ciphertext.view())
{
    let rk = expand_128_ct(key);
    let z = Secret::new(0u8);
    let zero = [z, z, z, z, z, z, z, z, z, z, z, z, z, z, z, z];
    reveal_encrypt_128(bytes16(key), bytes16(zero));
    let h = encrypt_128_on(rk, zero, hw_aes);
    let cb1 = ctr_block_ct(nonce, 1);
    reveal_encrypt_128(bytes16(key), bytes16(cb1));
    let j0 = encrypt_128_on(rk, cb1, hw_aes);
    gctr_128_ct(key, rk, nonce, plaintext, ciphertext, hw_aes);
    let s = ghash_full_ct(h, aad, ciphertext.as_slice(), hw_clmul);
    reveal_gcm_tag_128(bytes16(key), nonce, aad.view(), ciphertext.view());
    return xor16_ct(s, j0);
}

@constant_time
fn gcm_open_128_with(
    key: [Secret<u8>; 16],
    nonce: [u8; 12],
    aad: []Secret<u8>,
    ciphertext: []Secret<u8>,
    expected: [Secret<u8>; 16],
    plaintext: []mut Secret<u8>,
    hw_aes: bool,
    hw_clmul: bool,
) bool
    requires plaintext.len() == ciphertext.len()
    ensures plaintext.len() == ciphertext.len()
    ensures |ok| ok == (bytes16(expected) == gcm_tag_128(bytes16(key), nonce, aad.view(), ciphertext.view()))
    ensures |ok| ok ==> forall k in 0..ciphertext.len() {
        plaintext.view()[k as int].value() == (ciphertext[k].value() ^ gctr_stream_128(bytes16(key), nonce, k as int))
    }
    ensures |ok| !ok ==> plaintext.view() == old(plaintext.view())
{
    let rk = expand_128_ct(key);
    let z = Secret::new(0u8);
    let zero = [z, z, z, z, z, z, z, z, z, z, z, z, z, z, z, z];
    reveal_encrypt_128(bytes16(key), bytes16(zero));
    let h = encrypt_128_on(rk, zero, hw_aes);
    let cb1 = ctr_block_ct(nonce, 1);
    reveal_encrypt_128(bytes16(key), bytes16(cb1));
    let j0 = encrypt_128_on(rk, cb1, hw_aes);
    let s = ghash_full_ct(h, aad, ciphertext, hw_clmul);
    reveal_gcm_tag_128(bytes16(key), nonce, aad.view(), ciphertext.view());
    let t = xor16_ct(s, j0);
    let ok = tags_equal_ct(expected, t).declassify();
    if ok {
        gctr_128_ct(key, rk, nonce, ciphertext, plaintext, hw_aes);
    }
    return ok;
}

@constant_time
fn gcm_seal_256_with(
    key: [Secret<u8>; 32],
    nonce: [u8; 12],
    aad: []Secret<u8>,
    plaintext: []Secret<u8>,
    ciphertext: []mut Secret<u8>,
    hw_aes: bool,
    hw_clmul: bool,
) [Secret<u8>; 16]
    requires ciphertext.len() == plaintext.len()
    ensures ciphertext.len() == plaintext.len()
    ensures forall k in 0..plaintext.len() {
        ciphertext.view()[k as int].value() == (plaintext[k].value() ^ gctr_stream_256(bytes32(key), nonce, k as int))
    }
    ensures |t| bytes16(t) == gcm_tag_256(bytes32(key), nonce, aad.view(), ciphertext.view())
{
    let rk = expand_256_ct(key);
    let z = Secret::new(0u8);
    let zero = [z, z, z, z, z, z, z, z, z, z, z, z, z, z, z, z];
    reveal_encrypt_256(bytes32(key), bytes16(zero));
    let h = encrypt_256_on(rk, zero, hw_aes);
    let cb1 = ctr_block_ct(nonce, 1);
    reveal_encrypt_256(bytes32(key), bytes16(cb1));
    let j0 = encrypt_256_on(rk, cb1, hw_aes);
    gctr_256_ct(key, rk, nonce, plaintext, ciphertext, hw_aes);
    let s = ghash_full_ct(h, aad, ciphertext.as_slice(), hw_clmul);
    reveal_gcm_tag_256(bytes32(key), nonce, aad.view(), ciphertext.view());
    return xor16_ct(s, j0);
}

@constant_time
fn gcm_open_256_with(
    key: [Secret<u8>; 32],
    nonce: [u8; 12],
    aad: []Secret<u8>,
    ciphertext: []Secret<u8>,
    expected: [Secret<u8>; 16],
    plaintext: []mut Secret<u8>,
    hw_aes: bool,
    hw_clmul: bool,
) bool
    requires plaintext.len() == ciphertext.len()
    ensures plaintext.len() == ciphertext.len()
    ensures |ok| ok == (bytes16(expected) == gcm_tag_256(bytes32(key), nonce, aad.view(), ciphertext.view()))
    ensures |ok| ok ==> forall k in 0..ciphertext.len() {
        plaintext.view()[k as int].value() == (ciphertext[k].value() ^ gctr_stream_256(bytes32(key), nonce, k as int))
    }
    ensures |ok| !ok ==> plaintext.view() == old(plaintext.view())
{
    let rk = expand_256_ct(key);
    let z = Secret::new(0u8);
    let zero = [z, z, z, z, z, z, z, z, z, z, z, z, z, z, z, z];
    reveal_encrypt_256(bytes32(key), bytes16(zero));
    let h = encrypt_256_on(rk, zero, hw_aes);
    let cb1 = ctr_block_ct(nonce, 1);
    reveal_encrypt_256(bytes32(key), bytes16(cb1));
    let j0 = encrypt_256_on(rk, cb1, hw_aes);
    let s = ghash_full_ct(h, aad, ciphertext, hw_clmul);
    reveal_gcm_tag_256(bytes32(key), nonce, aad.view(), ciphertext.view());
    let t = xor16_ct(s, j0);
    let ok = tags_equal_ct(expected, t).declassify();
    if ok {
        gctr_256_ct(key, rk, nonce, ciphertext, plaintext, hw_aes);
    }
    return ok;
}

// ---- Public API ----

/// Encrypts one 16-byte block with AES-128 (FIPS 197), using AES-NI or FEAT_AES when available.
@constant_time
pub fn aes128_encrypt_block(key: [Secret<u8>; 16], block: [Secret<u8>; 16]) [Secret<u8>; 16]
    ensures |r| bytes16(r) == encrypt_128(bytes16(key), bytes16(block))
{
    reveal_encrypt_128(bytes16(key), bytes16(block));
    return encrypt_128_on(expand_128_ct(key), block, hw_aes_ok());
}

/// Encrypts one 16-byte block with AES-128 in constant-time software (no hardware AES instructions).
@constant_time
pub fn aes128_encrypt_block_portable(key: [Secret<u8>; 16], block: [Secret<u8>; 16]) [Secret<u8>; 16]
    ensures |r| bytes16(r) == encrypt_128(bytes16(key), bytes16(block))
{
    reveal_encrypt_128(bytes16(key), bytes16(block));
    return encrypt_128_sw(expand_128_ct(key), block);
}

/// Decrypts one 16-byte block with AES-128 (FIPS 197), using AES-NI or FEAT_AES when available.
@constant_time
pub fn aes128_decrypt_block(key: [Secret<u8>; 16], block: [Secret<u8>; 16]) [Secret<u8>; 16]
    ensures |r| bytes16(r) == decrypt_128(bytes16(key), bytes16(block))
{
    reveal_decrypt_128(bytes16(key), bytes16(block));
    return decrypt_128_on(expand_128_ct(key), block, hw_aes_ok());
}

/// Decrypts one 16-byte block with AES-128 in constant-time software (no hardware AES instructions).
@constant_time
pub fn aes128_decrypt_block_portable(key: [Secret<u8>; 16], block: [Secret<u8>; 16]) [Secret<u8>; 16]
    ensures |r| bytes16(r) == decrypt_128(bytes16(key), bytes16(block))
{
    reveal_decrypt_128(bytes16(key), bytes16(block));
    return decrypt_128_sw(expand_128_ct(key), block);
}

/// Encrypts one 16-byte block with AES-256 (FIPS 197), using AES-NI or FEAT_AES when available.
@constant_time
pub fn aes256_encrypt_block(key: [Secret<u8>; 32], block: [Secret<u8>; 16]) [Secret<u8>; 16]
    ensures |r| bytes16(r) == encrypt_256(bytes32(key), bytes16(block))
{
    reveal_encrypt_256(bytes32(key), bytes16(block));
    return encrypt_256_on(expand_256_ct(key), block, hw_aes_ok());
}

/// Encrypts one 16-byte block with AES-256 in constant-time software (no hardware AES instructions).
@constant_time
pub fn aes256_encrypt_block_portable(key: [Secret<u8>; 32], block: [Secret<u8>; 16]) [Secret<u8>; 16]
    ensures |r| bytes16(r) == encrypt_256(bytes32(key), bytes16(block))
{
    reveal_encrypt_256(bytes32(key), bytes16(block));
    return encrypt_256_sw(expand_256_ct(key), block);
}

/// Decrypts one 16-byte block with AES-256 (FIPS 197), using AES-NI or FEAT_AES when available.
@constant_time
pub fn aes256_decrypt_block(key: [Secret<u8>; 32], block: [Secret<u8>; 16]) [Secret<u8>; 16]
    ensures |r| bytes16(r) == decrypt_256(bytes32(key), bytes16(block))
{
    reveal_decrypt_256(bytes32(key), bytes16(block));
    return decrypt_256_on(expand_256_ct(key), block, hw_aes_ok());
}

/// Decrypts one 16-byte block with AES-256 in constant-time software (no hardware AES instructions).
@constant_time
pub fn aes256_decrypt_block_portable(key: [Secret<u8>; 32], block: [Secret<u8>; 16]) [Secret<u8>; 16]
    ensures |r| bytes16(r) == decrypt_256(bytes32(key), bytes16(block))
{
    reveal_decrypt_256(bytes32(key), bytes16(block));
    return decrypt_256_sw(expand_256_ct(key), block);
}

/// Encrypts `plaintext` into `ciphertext` under AES-128-GCM (NIST SP 800-38D) and returns the 16-byte
/// authentication tag, using AES-NI/PCLMULQDQ or FEAT_AES/FEAT_PMULL when available.
@constant_time
pub fn aes128_gcm_seal(
    key: [Secret<u8>; 16],
    nonce: [u8; 12],
    aad: []Secret<u8>,
    plaintext: []Secret<u8>,
    ciphertext: []mut Secret<u8>,
) [Secret<u8>; 16]
    requires ciphertext.len() == plaintext.len()
    ensures ciphertext.len() == plaintext.len()
    ensures forall k in 0..plaintext.len() {
        ciphertext.view()[k as int].value() == (plaintext[k].value() ^ gctr_stream_128(bytes16(key), nonce, k as int))
    }
    ensures |t| bytes16(t) == gcm_tag_128(bytes16(key), nonce, aad.view(), ciphertext.view())
{
    let (hw_aes, hw_clmul) = hw_gcm_ok();
    return gcm_seal_128_with(key, nonce, aad, plaintext, ciphertext, hw_aes, hw_clmul);
}

/// Encrypts `plaintext` into `ciphertext` under AES-128-GCM in constant-time software.
@constant_time
pub fn aes128_gcm_seal_portable(
    key: [Secret<u8>; 16],
    nonce: [u8; 12],
    aad: []Secret<u8>,
    plaintext: []Secret<u8>,
    ciphertext: []mut Secret<u8>,
) [Secret<u8>; 16]
    requires ciphertext.len() == plaintext.len()
    ensures ciphertext.len() == plaintext.len()
    ensures forall k in 0..plaintext.len() {
        ciphertext.view()[k as int].value() == (plaintext[k].value() ^ gctr_stream_128(bytes16(key), nonce, k as int))
    }
    ensures |t| bytes16(t) == gcm_tag_128(bytes16(key), nonce, aad.view(), ciphertext.view())
{
    return gcm_seal_128_with(key, nonce, aad, plaintext, ciphertext, false, false);
}

/// Checks `expected` against the AES-128-GCM tag and, if equal, decrypts `ciphertext` into `plaintext`;
/// if unequal, leaves `plaintext` unchanged and returns `false`.
@constant_time
pub fn aes128_gcm_open(
    key: [Secret<u8>; 16],
    nonce: [u8; 12],
    aad: []Secret<u8>,
    ciphertext: []Secret<u8>,
    expected: [Secret<u8>; 16],
    plaintext: []mut Secret<u8>,
) bool
    requires plaintext.len() == ciphertext.len()
    ensures plaintext.len() == ciphertext.len()
    ensures |ok| ok == (bytes16(expected) == gcm_tag_128(bytes16(key), nonce, aad.view(), ciphertext.view()))
    ensures |ok| ok ==> forall k in 0..ciphertext.len() {
        plaintext.view()[k as int].value() == (ciphertext[k].value() ^ gctr_stream_128(bytes16(key), nonce, k as int))
    }
    ensures |ok| !ok ==> plaintext.view() == old(plaintext.view())
{
    let (hw_aes, hw_clmul) = hw_gcm_ok();
    return gcm_open_128_with(key, nonce, aad, ciphertext, expected, plaintext, hw_aes, hw_clmul);
}

/// Checks `expected` and decrypts under AES-128-GCM in constant-time software.
@constant_time
pub fn aes128_gcm_open_portable(
    key: [Secret<u8>; 16],
    nonce: [u8; 12],
    aad: []Secret<u8>,
    ciphertext: []Secret<u8>,
    expected: [Secret<u8>; 16],
    plaintext: []mut Secret<u8>,
) bool
    requires plaintext.len() == ciphertext.len()
    ensures plaintext.len() == ciphertext.len()
    ensures |ok| ok == (bytes16(expected) == gcm_tag_128(bytes16(key), nonce, aad.view(), ciphertext.view()))
    ensures |ok| ok ==> forall k in 0..ciphertext.len() {
        plaintext.view()[k as int].value() == (ciphertext[k].value() ^ gctr_stream_128(bytes16(key), nonce, k as int))
    }
    ensures |ok| !ok ==> plaintext.view() == old(plaintext.view())
{
    return gcm_open_128_with(key, nonce, aad, ciphertext, expected, plaintext, false, false);
}

/// Encrypts `plaintext` into `ciphertext` under AES-256-GCM (NIST SP 800-38D) and returns the 16-byte
/// authentication tag, using AES-NI/PCLMULQDQ or FEAT_AES/FEAT_PMULL when available.
@constant_time
pub fn aes256_gcm_seal(
    key: [Secret<u8>; 32],
    nonce: [u8; 12],
    aad: []Secret<u8>,
    plaintext: []Secret<u8>,
    ciphertext: []mut Secret<u8>,
) [Secret<u8>; 16]
    requires ciphertext.len() == plaintext.len()
    ensures ciphertext.len() == plaintext.len()
    ensures forall k in 0..plaintext.len() {
        ciphertext.view()[k as int].value() == (plaintext[k].value() ^ gctr_stream_256(bytes32(key), nonce, k as int))
    }
    ensures |t| bytes16(t) == gcm_tag_256(bytes32(key), nonce, aad.view(), ciphertext.view())
{
    let (hw_aes, hw_clmul) = hw_gcm_ok();
    return gcm_seal_256_with(key, nonce, aad, plaintext, ciphertext, hw_aes, hw_clmul);
}

/// Encrypts `plaintext` into `ciphertext` under AES-256-GCM in constant-time software.
@constant_time
pub fn aes256_gcm_seal_portable(
    key: [Secret<u8>; 32],
    nonce: [u8; 12],
    aad: []Secret<u8>,
    plaintext: []Secret<u8>,
    ciphertext: []mut Secret<u8>,
) [Secret<u8>; 16]
    requires ciphertext.len() == plaintext.len()
    ensures ciphertext.len() == plaintext.len()
    ensures forall k in 0..plaintext.len() {
        ciphertext.view()[k as int].value() == (plaintext[k].value() ^ gctr_stream_256(bytes32(key), nonce, k as int))
    }
    ensures |t| bytes16(t) == gcm_tag_256(bytes32(key), nonce, aad.view(), ciphertext.view())
{
    return gcm_seal_256_with(key, nonce, aad, plaintext, ciphertext, false, false);
}

/// Checks `expected` against the AES-256-GCM tag and, if equal, decrypts `ciphertext` into `plaintext`;
/// if unequal, leaves `plaintext` unchanged and returns `false`.
@constant_time
pub fn aes256_gcm_open(
    key: [Secret<u8>; 32],
    nonce: [u8; 12],
    aad: []Secret<u8>,
    ciphertext: []Secret<u8>,
    expected: [Secret<u8>; 16],
    plaintext: []mut Secret<u8>,
) bool
    requires plaintext.len() == ciphertext.len()
    ensures plaintext.len() == ciphertext.len()
    ensures |ok| ok == (bytes16(expected) == gcm_tag_256(bytes32(key), nonce, aad.view(), ciphertext.view()))
    ensures |ok| ok ==> forall k in 0..ciphertext.len() {
        plaintext.view()[k as int].value() == (ciphertext[k].value() ^ gctr_stream_256(bytes32(key), nonce, k as int))
    }
    ensures |ok| !ok ==> plaintext.view() == old(plaintext.view())
{
    let (hw_aes, hw_clmul) = hw_gcm_ok();
    return gcm_open_256_with(key, nonce, aad, ciphertext, expected, plaintext, hw_aes, hw_clmul);
}

/// Checks `expected` and decrypts under AES-256-GCM in constant-time software.
@constant_time
pub fn aes256_gcm_open_portable(
    key: [Secret<u8>; 32],
    nonce: [u8; 12],
    aad: []Secret<u8>,
    ciphertext: []Secret<u8>,
    expected: [Secret<u8>; 16],
    plaintext: []mut Secret<u8>,
) bool
    requires plaintext.len() == ciphertext.len()
    ensures plaintext.len() == ciphertext.len()
    ensures |ok| ok == (bytes16(expected) == gcm_tag_256(bytes32(key), nonce, aad.view(), ciphertext.view()))
    ensures |ok| ok ==> forall k in 0..ciphertext.len() {
        plaintext.view()[k as int].value() == (ciphertext[k].value() ^ gctr_stream_256(bytes32(key), nonce, k as int))
    }
    ensures |ok| !ok ==> plaintext.view() == old(plaintext.view())
{
    return gcm_open_256_with(key, nonce, aad, ciphertext, expected, plaintext, false, false);
}
