// Finite maps for proofs: `Dict<K, V>`, the keys a map holds and the value at each. Only ghost code calls
// these functions; no build runs them. The functions without a body are axioms, which the prover gives
// their meaning (`prove::prove`): each states it in its documentation, and nothing else holds of it. Two
// keys are one key when they are equivalent (`K::equiv`): for a type whose `equiv` is identity, when they are
// equal values.

/// A finite map from keys of `K`, one per class of equivalent keys, to values of `V`. Two dicts are equal when
/// they have the same keys and the same value at each key.
@derive(Copy)
pub struct Dict<K: Eq, V> {
    _k: *const K,
    _v: *const V,
}

extend<K: Eq, V> Dict<K, V> {
    /// The dict with no key.
    @trusted
    pub spec fn empty() Dict<K, V>;

    /// Whether `k`, or a key equivalent to it, is a key.
    @trusted
    pub spec fn has(self: Dict<K, V>, k: K) bool;

    /// The value at the key equivalent to `k`.
    @trusted
    pub spec fn get(self: Dict<K, V>, k: K) V
        requires self.has(k);

    /// The dict with `k` mapped to `v`: `k` is a key with value `v`; every key not equivalent to it keeps its
    /// value.
    @trusted
    pub spec fn insert(self: Dict<K, V>, k: K, v: V) Dict<K, V>;

    /// The dict without key `k`: every key not equivalent to it keeps its value.
    @trusted
    pub spec fn remove(self: Dict<K, V>, k: K) Dict<K, V>;

    /// The number of keys: at least 0 (`int`, matching the prover's `SQ_DLEN` model), and at least 1 with a
    /// key; 0 of the empty dict; one more after inserting a new key, one less after removing a key it has,
    /// else the same.
    @trusted
    pub spec fn len(self: Dict<K, V>) int;
}

/// Equivalent keys read alike: either both are keys with the same value, or neither is.
pub lemma read_equiv<K: Eq, V>(d: Dict<K, V>, a: K, b: K)
    requires K::equiv(&a, &b)
    ensures d.has(b) == d.has(a)
    ensures d.has(a) ==> d.get(b) == d.get(a)
{
    if d.has(a) {
        dict_back(d, a, d.get(a));
        assert d.remove(a).insert(a, d.get(a)).has(b) by {};
        assert d.remove(a).insert(a, d.get(a)).get(b) == d.get(a) by {};
    } else if d.has(b) {
        K::equiv_sym(&a, &b);
        dict_back(d, b, d.get(b));
        assert d.remove(b).insert(b, d.get(b)).has(a) by {};
    }
}

/// Removing equivalent keys: the same dict.
pub lemma remove_equiv<K: Eq, V>(d: Dict<K, V>, a: K, b: K)
    requires K::equiv(&a, &b)
    ensures d.remove(a) == d.remove(b)
{}

/// Inserting equivalent keys with one value: the same dict.
pub lemma insert_equiv<K: Eq, V>(d: Dict<K, V>, a: K, b: K, v: V)
    requires K::equiv(&a, &b)
    ensures d.insert(a, v) == d.insert(b, v)
{}

/// Taking out a key and putting it back with its value: the same dict.
pub lemma dict_back<K: Eq, V>(d: Dict<K, V>, key: K, val: V)
    requires d.has(key) && d.get(key) == val
    ensures d.remove(key).insert(key, val) == d
{}

/// Inserting a key keeps every non-equivalent key's membership and value.
pub lemma insert_other<K: Eq, V>(d: Dict<K, V>, a: K, v: V, b: K)
    requires !K::equiv(&a, &b)
    ensures d.insert(a, v).has(b) == d.has(b)
    ensures d.has(b) ==> d.insert(a, v).get(b) == d.get(b)
{}

/// Removing a key keeps every non-equivalent key's membership and value.
pub lemma remove_other<K: Eq, V>(d: Dict<K, V>, a: K, b: K)
    requires !K::equiv(&a, &b)
    ensures d.remove(a).has(b) == d.has(b)
    ensures d.has(b) ==> d.remove(a).get(b) == d.get(b)
{}

/// Inserting two non-equivalent keys in either order: the same dict.
pub lemma insert_comm<K: Eq, V>(d: Dict<K, V>, a: K, va: V, b: K, vb: V)
    requires !K::equiv(&a, &b)
    ensures d.insert(a, va).insert(b, vb) == d.insert(b, vb).insert(a, va)
{
    if K::equiv(&b, &a) {
        K::equiv_sym(&b, &a);
    }
}

/// Removing two keys in either order: the same dict.
pub lemma remove_comm<K: Eq, V>(d: Dict<K, V>, a: K, b: K)
    ensures d.remove(a).remove(b) == d.remove(b).remove(a)
{}

/// Inserting a key and removing a non-equivalent one in either order: the same dict.
pub lemma insert_remove_comm<K: Eq, V>(d: Dict<K, V>, a: K, v: V, b: K)
    requires !K::equiv(&a, &b)
    ensures d.insert(a, v).remove(b) == d.remove(b).insert(a, v)
{
    if K::equiv(&b, &a) {
        K::equiv_sym(&b, &a);
    }
}
