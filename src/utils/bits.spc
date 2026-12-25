// Word-packed bit rows over a caller-held Vector<u64> (bit i lives in word i / 64).
// Operations are bounds-checked; borrowck dataflow keeps unchecked copies for hot inner loops.
pub(package) const fn bit_set(v: &mut Vector<u64>, i: u32) {
    let w = (i / 64) as usize;
    v.set(w, v[w] | 1u64 << (i & 63) as u64);
}

pub(package) const fn bit_clear(v: &mut Vector<u64>, i: u32) {
    let w = (i / 64) as usize;
    v.set(w, v[w] & ~(1u64 << (i & 63) as u64));
}

pub(package) const fn bit_get(v: &Vector<u64>, i: u32) bool {
    return (*v.at((i / 64) as usize) >> (i & 63) as u64 & 1u64) != 0;
}
