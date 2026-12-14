// std::cpu: x86-64 microarchitecture level definitions (`v2`/`v3`/`v4` and `v2+`/`v3+`/`v4+`),
// their partial-order subset lattice, and `CpuFeatures` bitset membership.
import std::cpu as cpu;

const fn set_of(fs: []cpu::Feature) cpu::CpuFeatures {
    let mut bits: [u64; 2] = [0, 0];
    for i in 0..fs.len() {
        let d = fs[i] as u64;
        bits[(d / 64) as usize] |= 1u64 << d % 64;
    }
    return cpu::CpuFeatures { bits: bits };
}

const fn diff(a: cpu::CpuFeatures, b: cpu::CpuFeatures) cpu::CpuFeatures {
    return cpu::CpuFeatures { bits: [a.bits[0] & ~b.bits[0], a.bits[1] & ~b.bits[1]] };
}

@test
fn level_features_match_their_tables() {
    assert_eq(cpu::Level::V2.features().len(), 7usize);
    assert_eq(cpu::Level::V3.features().len(), 15usize);
    assert_eq(cpu::Level::V4.features().len(), 20usize);
    assert_eq(cpu::Level::V2Plus.features().len(), 9usize);
    assert_eq(cpu::Level::V3Plus.features().len(), 17usize);
    assert_eq(cpu::Level::V4Plus.features().len(), 31usize);

    assert_eq(set_of(cpu::Level::V2Plus.features()).bits[0], set_of(cpu::X86_64_V2_PLUS).bits[0]);
    assert_eq(set_of(cpu::Level::V3Plus.features()).bits[0], set_of(cpu::X86_64_V3_PLUS).bits[0]);
    assert_eq(set_of(cpu::Level::V4Plus.features()).bits[0], set_of(cpu::X86_64_V4_PLUS).bits[0]);
}

@test
fn plus_levels_add_the_exact_hardware_extensions() {
    let v2 = set_of(cpu::Level::V2.features());
    let v2p = set_of(cpu::Level::V2Plus.features());
    let v3 = set_of(cpu::Level::V3.features());
    let v3p = set_of(cpu::Level::V3Plus.features());
    let v4 = set_of(cpu::Level::V4.features());
    let v4p = set_of(cpu::Level::V4Plus.features());

    let aes_clmul = set_of([cpu::Feature::Aesni, cpu::Feature::Pclmulqdq]);
    let d2 = diff(v2p, v2);
    let d3 = diff(v3p, v3);
    assert_eq(d2.bits[0], aes_clmul.bits[0]);
    assert_eq(d2.bits[1], aes_clmul.bits[1]);
    assert_eq(d3.bits[0], aes_clmul.bits[0]);
    assert_eq(d3.bits[1], aes_clmul.bits[1]);

    let v4p_extra = set_of(
        [
            cpu::Feature::Avx512vbmi,
            cpu::Feature::Avx512vbmi2,
            cpu::Feature::Avx512bitalg,
            cpu::Feature::Avx512vpopcntdq,
            cpu::Feature::Avx512vnni,
            cpu::Feature::Avx512ifma,
            cpu::Feature::Gfni,
            cpu::Feature::Vaes,
            cpu::Feature::Vpclmulqdq,
            cpu::Feature::Aesni,
            cpu::Feature::Pclmulqdq,
        ],
    );
    let d4 = diff(v4p, v4);
    assert_eq(d4.bits[0], v4p_extra.bits[0]);
    assert_eq(d4.bits[1], v4p_extra.bits[1]);
}

@test
fn level_subset_lattice_distinguishes_nested_and_incomparable_pairs() {
    let v2 = set_of(cpu::Level::V2.features());
    let v2p = set_of(cpu::Level::V2Plus.features());
    let v3 = set_of(cpu::Level::V3.features());
    let v3p = set_of(cpu::Level::V3Plus.features());
    let v4 = set_of(cpu::Level::V4.features());
    let v4p = set_of(cpu::Level::V4Plus.features());

    // Strict chains: v2 < v2+ < v3+ < v4+ and v2 < v3 < v4 < v4+, plus v3 < v3+.
    assert(v2p.contains(v2) && !v2.contains(v2p), "v2 < v2+");
    assert(v3p.contains(v2p) && !v2p.contains(v3p), "v2+ < v3+");
    assert(v4p.contains(v3p) && !v3p.contains(v4p), "v3+ < v4+");
    assert(v3.contains(v2) && !v2.contains(v3), "v2 < v3");
    assert(v4.contains(v3) && !v3.contains(v4), "v3 < v4");
    assert(v4p.contains(v4) && !v4.contains(v4p), "v4 < v4+");
    assert(v3p.contains(v3) && !v3.contains(v3p), "v3 < v3+");

    // Incomparable pairs: v2+ vs v3, and v3+ vs v4.
    assert(!v3.contains(v2p) && !v2p.contains(v3), "v2+ and v3 are incomparable");
    assert(!v4.contains(v3p) && !v3p.contains(v4), "v3+ and v4 are incomparable");
}

@test
fn level_tables_contain_no_duplicate_features() {
    let levels: [cpu::Level; 6] = [
        cpu::Level::V2,
        cpu::Level::V3,
        cpu::Level::V4,
        cpu::Level::V2Plus,
        cpu::Level::V3Plus,
        cpu::Level::V4Plus,
    ];
    for i in 0..6usize {
        let fs = levels[i].features();
        let mut seen = cpu::CpuFeatures { bits: [0, 0] };
        for j in 0..fs.len() {
            let f = fs[j];
            assert(!seen.has(f), "duplicate feature in level table");
            let d = f as u64;
            seen.bits[(d / 64) as usize] |= 1u64 << d % 64;
        }
    }
}

@test
fn cpu_features_has_and_contains_handle_high_discriminants_and_empty_sets() {
    let empty = cpu::CpuFeatures { bits: [0, 0] };
    let ifma = set_of([cpu::Feature::Avx512ifma]);
    let pair = set_of([cpu::Feature::Simd128, cpu::Feature::Avx512ifma]);

    assert(!empty.has(cpu::Feature::Simd128), "empty has no Simd128");
    assert(!empty.has(cpu::Feature::Avx512ifma), "empty has no Avx512ifma");
    assert(ifma.has(cpu::Feature::Avx512ifma) && !ifma.has(cpu::Feature::Simd128), "ifma bit");
    assert(pair.has(cpu::Feature::Simd128) && pair.has(cpu::Feature::Avx512ifma), "pair bits");
    assert(pair.contains(ifma) && pair.contains(empty) && !ifma.contains(pair), "contains order");
}
