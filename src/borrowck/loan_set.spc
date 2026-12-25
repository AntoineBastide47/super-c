// In-scope loan bit matrix for borrowck dataflow: one flat `u64` pool indexed by `(row, loan)`,
// one row per block boundary. Bodies with <= 64 loans use one word per row; statement-exact states
// replay from block entries without per-point allocation.

/// Bit matrix of in-scope loans, one row per block boundary.
pub(package) struct LoanMat {
    pub(package) words: u32, // max(1, ceil(nloans / 64))
    pub(package) pool: Vector<u64>, // flat rows * words storage
}

extend LoanMat {
    pub(package) fn new(nloans: u32, rows: u32) LoanMat
        panics if true
        ensures |r| r.words >= 1
    {
        let mut m = LoanMat { words: 1, pool: Vector::<u64>::new() };
        m.reset_to(nloans, rows);
        return m;
    }

    /// Resize in place to `rows` zeroed rows for `nloans` loans, retaining pool heap capacity.
    pub(package) fn reset_to(self: &mut Self, nloans: u32, rows: u32)
        panics if true
        ensures self.words >= 1
    {
        let mut w = (nloans as usize + 63) / 64;
        if w == 0 {
            w = 1;
        }
        self.words = w as u32;
        self.pool.truncate(0);
        self.pool.resize_default(rows as usize * w);
    }

    pub(package) fn read_row(self: &Self, row: u32, out: &mut Vector<u64>)
        panics if true
        ensures out.view().len() == self.words as int
    {
        out.clear();
        for w in 0..self.words
            invariant out.view().len() == w as int
        {
            out.push(self.pool[row as usize * self.words as usize + w as usize]);
        }
    }

    pub(package) const fn get(self: &Self, row: u32, li: u32) bool
        panics if row as int * self.words as int + li as int / 64 >= self.pool.len() as int
    {
        return (self.pool[row as usize * self.words as usize + (li / 64) as usize] >> (li & 63) as u64 & 1u64) != 0;
    }

    /// OR scratch row `s` into `row`; return true iff any bit changed.
    pub(package) const fn or_scratch(self: &mut Self, row: u32, s: &Vector<u64>) bool
        panics if true
        ensures self.words == old(self.words) && self.pool.view().len() == old(self.pool.view()).len()
    {
        let mut changed = false;
        let base = row as usize * self.words as usize;
        for w in 0..self.words
            invariant self.words == old(self.words) && self.pool.view().len() == old(self.pool.view()).len()
        {
            let d = base + w as usize;
            let cur = self.pool[d];
            let v = cur | s[w as usize];
            if v != cur {
                self.pool.set(d, v);
                changed = true;
            }
        }
        return changed;
    }
}

spec fn word_has(w: u64, b: u64) bool
    requires b < 64
{
    return (w >> b & 1u64) != 0;
}

spec fn word_insert(w: u64, b: u64) u64
    requires b < 64
{
    return w | 1u64 << b;
}

spec fn word_remove(w: u64, b: u64) u64
    requires b < 64
{
    return w & ~(1u64 << b);
}

spec fn word_union(a: u64, b: u64) u64 {
    return a | b;
}

spec fn word_intersect(a: u64, b: u64) u64 {
    return a & b;
}

spec fn word_diff(a: u64, b: u64) u64 {
    return a & ~b;
}

spec fn word_subset(a: u64, b: u64) bool {
    return (a & ~b) == 0;
}

spec fn row_words_for(nloans: nat) nat {
    return if nloans == 0 {
        1
    } else {
        (nloans + 63) / 64
    };
}

lemma loan_word_empty(w: u64, b: u64)
    requires b < 64
    ensures !word_has(0u64, b)
    ensures word_subset(0u64, w)
    ensures word_subset(w, 0u64) == (w == 0u64)
{}

lemma loan_word_insert_laws(w: u64, b: u64, c: u64)
    requires b < 64 && c < 64
    ensures word_has(word_insert(w, b), b)
    ensures b != c ==> word_has(word_insert(w, b), c) == word_has(w, c)
    ensures word_insert(word_insert(w, b), b) == word_insert(w, b)
    ensures word_subset(w, word_insert(w, b))
{}

lemma loan_word_remove_laws(w: u64, b: u64, c: u64)
    requires b < 64 && c < 64
    ensures !word_has(word_remove(w, b), b)
    ensures b != c ==> word_has(word_remove(w, b), c) == word_has(w, c)
    ensures word_remove(word_remove(w, b), b) == word_remove(w, b)
    ensures word_subset(word_remove(w, b), w)
{}

lemma loan_word_insert_remove_comm(w: u64, b: u64, c: u64)
    requires b < 64 && c < 64 && b != c
    ensures word_remove(word_insert(w, b), c) == word_insert(word_remove(w, c), b)
{}

lemma loan_word_ops_membership(a: u64, b: u64, bit: u64)
    requires bit < 64
    ensures word_has(word_union(a, b), bit) == (word_has(a, bit) || word_has(b, bit))
    ensures word_has(word_intersect(a, b), bit) == (word_has(a, bit) && word_has(b, bit))
    ensures word_has(word_diff(a, b), bit) == (word_has(a, bit) && !word_has(b, bit))
{}

lemma loan_union_algebra(a: u64, b: u64, c: u64)
    ensures word_union(a, b) == word_union(b, a)
    ensures word_union(word_union(a, b), c) == word_union(a, word_union(b, c))
    ensures word_union(a, a) == a
    ensures word_union(a, 0u64) == a
{}

lemma loan_intersect_algebra(a: u64, b: u64, c: u64)
    ensures word_intersect(a, b) == word_intersect(b, a)
    ensures word_intersect(word_intersect(a, b), c) == word_intersect(a, word_intersect(b, c))
    ensures word_intersect(a, a) == a
    ensures word_intersect(a, 0u64) == 0u64
{}

lemma loan_distributive_absorption(a: u64, b: u64, c: u64)
    ensures word_intersect(a, word_union(b, c)) == word_union(word_intersect(a, b), word_intersect(a, c))
    ensures word_union(a, word_intersect(b, c)) == word_intersect(word_union(a, b), word_union(a, c))
    ensures word_union(a, word_intersect(a, b)) == a
    ensures word_intersect(a, word_union(a, b)) == a
{}

lemma loan_diff_laws(a: u64, b: u64)
    ensures word_diff(a, a) == 0u64
    ensures word_diff(a, 0u64) == a
    ensures word_diff(0u64, a) == 0u64
    ensures word_union(word_intersect(a, b), word_diff(a, b)) == a
    ensures word_intersect(word_diff(a, b), b) == 0u64
{}

lemma loan_subset_order(a: u64, b: u64, c: u64, bit: u64)
    requires bit < 64
    ensures word_subset(a, a)
    ensures word_subset(a, b) && word_subset(b, a) ==> a == b
    ensures word_subset(a, b) && word_subset(b, c) ==> word_subset(a, c)
    ensures word_subset(a, b) ==> word_has(a, bit) ==> word_has(b, bit)
    ensures word_subset(a, b) == (word_union(a, b) == b)
{}

lemma loan_ops_monotone(a1: u64, a2: u64, b1: u64, b2: u64)
    requires word_subset(a1, a2) && word_subset(b1, b2)
    ensures word_subset(word_union(a1, b1), word_union(a2, b2))
    ensures word_subset(word_intersect(a1, b1), word_intersect(a2, b2))
    ensures word_subset(word_diff(a1, b2), word_diff(a2, b1))
{}

lemma loan_or_scratch_step(old_w: u64, add_w: u64)
    ensures word_subset(old_w, word_union(old_w, add_w))
    ensures word_subset(add_w, word_union(old_w, add_w))
    ensures word_union(old_w, add_w) != old_w == !word_subset(add_w, old_w)
{}

lemma loan_mat_word_bounds(nloans: nat, li: nat)
    ensures row_words_for(nloans) >= 1
    ensures li < nloans ==> li / 64 < row_words_for(nloans)
    ensures li % 64 < 64
{}

lemma loan_mat_pool_index(rows: nat, words: nat, row: nat, w: nat)
    requires row < rows && w < words
    ensures row * words + w < rows * words
{
    std::spec::arith::mul_le(row + 1, rows, words);
}

lemma loan_mat_rows_disjoint(words: nat, r1: nat, r2: nat, w1: nat, w2: nat)
    requires r1 != r2 && w1 < words && w2 < words
    ensures r1 * words + w1 != r2 * words + w2
{
    if r1 < r2 {
        std::spec::arith::mul_le(r1 + 1, r2, words);
    } else {
        std::spec::arith::mul_le(r2 + 1, r1, words);
    }
}
