// Ghost finite maps (`Dict<K, V>`) for formal specification and verification of map types.
// Only ghost code references these items; no executable code is emitted. Bodyless `@trusted`
// spec functions are prover axioms whose exact semantics are given by their doc comments.
// Keys are identified up to `Eq::equiv`.

/// Ghost finite map from equivalence classes of `K` (`Eq::equiv`) to values of `V`.
///
/// Note: two `Dict` values are equal iff they contain the same key classes with identical values.
@derive(Copy)
pub struct Dict<K: Eq, V> {
    _k: *const K,
    _v: *const V,
}

extend<K: Eq, V> Dict<K, V> {
    /// Return the empty dictionary containing no keys (`len() == 0`).
    @trusted
    pub spec fn empty() Dict<K, V>;

    /// Return `true` iff `k` (or a key equivalent under `K::equiv`) is present in `self`.
    @trusted
    pub spec fn has(self: Dict<K, V>, k: K) bool;

    /// Return the value associated with the equivalence class of `k` (`requires self.has(k)`).
    @trusted
    pub spec fn get(self: Dict<K, V>, k: K) V
        requires self.has(k);

    /// Return `self` with `k` mapped to `v`, leaving all non-equivalent keys unchanged.
    @trusted
    pub spec fn insert(self: Dict<K, V>, k: K, v: V) Dict<K, V>;

    /// Return `self` with the equivalence class of `k` removed, leaving all other keys unchanged.
    @trusted
    pub spec fn remove(self: Dict<K, V>, k: K) Dict<K, V>;

    /// Return the number of distinct key classes in `self` (`>= 0`; `0` for `empty()`, `+1` on fresh insert, `-1` on existing remove).
    @trusted
    pub spec fn len(self: Dict<K, V>) int;
}

/// Prove that equivalent keys (`K::equiv(&a, &b)`) agree on both [`Dict::has`] and [`Dict::get`].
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

/// Prove that removing equivalent keys produces equal dictionaries.
pub lemma remove_equiv<K: Eq, V>(d: Dict<K, V>, a: K, b: K)
    requires K::equiv(&a, &b)
    ensures d.remove(a) == d.remove(b)
{}

/// Prove that inserting the same value at equivalent keys produces equal dictionaries.
pub lemma insert_equiv<K: Eq, V>(d: Dict<K, V>, a: K, b: K, v: V)
    requires K::equiv(&a, &b)
    ensures d.insert(a, v) == d.insert(b, v)
{}

/// Prove that removing an existing `(key, val)` pair and reinserting it restores `d`.
pub lemma dict_back<K: Eq, V>(d: Dict<K, V>, key: K, val: V)
    requires d.has(key) && d.get(key) == val
    ensures d.remove(key).insert(key, val) == d
{}

/// Prove that inserting `a` preserves membership and value for any non-equivalent key `b`.
pub lemma insert_other<K: Eq, V>(d: Dict<K, V>, a: K, v: V, b: K)
    requires !K::equiv(&a, &b)
    ensures d.insert(a, v).has(b) == d.has(b)
    ensures d.has(b) ==> d.insert(a, v).get(b) == d.get(b)
{}

/// Prove that removing `a` preserves membership and value for any non-equivalent key `b`.
pub lemma remove_other<K: Eq, V>(d: Dict<K, V>, a: K, b: K)
    requires !K::equiv(&a, &b)
    ensures d.remove(a).has(b) == d.has(b)
    ensures d.has(b) ==> d.remove(a).get(b) == d.get(b)
{}

/// Prove that inserting two non-equivalent keys commutes.
pub lemma insert_comm<K: Eq, V>(d: Dict<K, V>, a: K, va: V, b: K, vb: V)
    requires !K::equiv(&a, &b)
    ensures d.insert(a, va).insert(b, vb) == d.insert(b, vb).insert(a, va)
{
    if K::equiv(&b, &a) {
        K::equiv_sym(&b, &a);
    }
}

/// Prove that removing any two keys commutes.
pub lemma remove_comm<K: Eq, V>(d: Dict<K, V>, a: K, b: K)
    ensures d.remove(a).remove(b) == d.remove(b).remove(a)
{}

/// Prove that inserting `a` and removing a non-equivalent key `b` commute.
pub lemma insert_remove_comm<K: Eq, V>(d: Dict<K, V>, a: K, v: V, b: K)
    requires !K::equiv(&a, &b)
    ensures d.insert(a, v).remove(b) == d.remove(b).insert(a, v)
{
    if K::equiv(&b, &a) {
        K::equiv_sym(&b, &a);
    }
}
