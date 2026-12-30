// Owning hash set `Set<T, A = Global, S = DefaultHash>` backed by `Map<T, Present, A, S>`.
// Requires `T: Hash + Eq`; allocates no value array because `Present` is zero-sized.
// Set algebra methods (`difference`, `intersection`, `set_union`, `symmetric_difference`) return
// lazy borrowing iterators with O(len(a) + len(b)) total lookups; iteration order is arbitrary.
import std::spec::dict as *;

/// Owning hash set of unique `T` elements backed by allocator `A` and hash builder `S`.
///
/// ```superc
/// let mut s = Set::<i32>::new();
/// s.insert(1);
/// s.insert(2);
/// s.insert(2);
/// assert_eq(s.len(), 2);
/// assert(s.contains(&1));
/// assert(s.remove(&1));
/// assert(!s.contains(&1));
/// ```
pub struct Set<T: Hash + Eq, A: Allocator = Global, S: BuildHasher = DefaultHash> {
    m: Map<T, Present, A, S>,
}

// Safety: `Map` is `Zeroable`, so an all-zero `Set` represents a valid empty set.
unsafe extend<T: Hash + Eq, A: Allocator, S: BuildHasher> Set<T, A, S> as Zeroable {}

/// Zero-sized marker stored as the value in [`Set`]'s underlying [`Map`].
@derive(Clone, Eq)
pub struct Present {}

extend<T: Hash + Eq, A: Allocator, S: BuildHasher> Set<T, A, S> {
    /// Create an empty set using explicit allocator `alloc` and hash builder `hasher`.
    @always_inline
    pub const fn with_hasher_in(alloc: A, hasher: S) Set<T, A, S> {
        return Set::<T, A, S> { m: Map::<T, Present, A, S>::with_hasher_in(alloc, hasher) };
    }

    /// Return the number of elements in the set.
    @always_inline
    pub const fn len(self: &Set<T, A, S>) usize
        ensures |r| r == self.m.len()
    {
        return self.m.len();
    }

    /// Return true if the set contains no elements.
    @always_inline
    pub const fn is_empty(self: &Set<T, A, S>) bool {
        return self.m.is_empty();
    }

    /// Return the number of elements the set can hold before reallocating.
    @always_inline
    pub const fn capacity(self: &Set<T, A, S>) usize {
        return self.m.capacity();
    }

    /// Reserve capacity for at least `additional` more elements without reallocating.
    ///
    /// Panics: allocation fails or capacity overflows.
    @always_inline
    pub fn reserve(self: &mut Set<T, A, S>, additional: usize) {
        self.m.reserve(additional);
    }

    /// Prover model of the set's entries as a mathematical dictionary.
    pub spec fn view(self: &Set<T, A, S>) Dict<T, Present> {
        return self.m.view();
    }

    /// Insert `value` into the set; if an equal element already exists, keep the stored element and free `value`.
    ///
    /// Panics: growth allocation fails.
    /// Complexity: amortized O(1).
    @always_inline
    pub const fn insert(self: &mut Set<T, A, S>, value: T)
        panics if self.m.grow_fails()
        ensures self.view() == old(self.view()).insert(value, Present {})
    {
        self.m.insert(value, Present {});
    }

    /// Return true if the set contains an element equal to `value`.
    ///
    /// Complexity: O(1) expected.
    @always_inline
    pub const fn contains(self: &Set<T, A, S>, value: &T) bool
        ensures |r| r == self.view().has(*value)
    {
        return self.m.contains_key(value);
    }

    /// Borrow the stored element equal to `value`, or return `None`.
    @always_inline
    pub const fn get(self: &Set<T, A, S>, value: &T) Option<&T> {
        return switch self.m.get_key_value(value) {
            Some(kv) => Some(kv._0),
            None => Option::<&T>::None,
        };
    }

    /// Remove and free the element equal to `value`, returning true if it was present.
    @always_inline
    pub const fn remove(self: &mut Set<T, A, S>, value: &T) bool
        ensures self.view() == old(self.view()).remove(*value)
        ensures |r| r == old(self.view()).has(*value)
    {
        let removed = self.m.remove(value);
        return removed.is_some();
    }

    /// Remove and return the stored element equal to `value`, or `None` if absent.
    @always_inline
    pub fn take(self: &mut Set<T, A, S>, value: &T) Option<T> {
        return switch self.m.remove_entry(value) {
            Some((k, _)) => Some(k),
            None => Option::<T>::None,
        };
    }

    /// Return true if an element matches borrowed key `value` via `Equivalent<T>`.
    @always_inline
    pub const fn contains_by<Q: Hash + Equivalent<T>>(self: &Set<T, A, S>, value: &Q) bool {
        return self.m.contains_key_by(value);
    }

    /// Borrow the stored element matching borrowed key `value` via `Equivalent<T>`, or `None`.
    @always_inline
    pub const fn get_by<Q: Hash + Equivalent<T>>(self: &Set<T, A, S>, value: &Q) Option<&T> {
        return switch self.m.get_key_value_by(value) {
            Some(kv) => Some(kv._0),
            None => Option::<&T>::None,
        };
    }

    /// Remove and free the element matching borrowed key `value` via `Equivalent<T>`, returning true if present.
    @always_inline
    pub const fn remove_by<Q: Hash + Equivalent<T>>(self: &mut Set<T, A, S>, value: &Q) bool {
        let removed = self.m.remove_by(value);
        return removed.is_some();
    }

    /// Remove and return the stored element matching borrowed key `value` via `Equivalent<T>`, or `None`.
    @always_inline
    pub fn take_by<Q: Hash + Equivalent<T>>(self: &mut Set<T, A, S>, value: &Q) Option<T> {
        return switch self.m.remove_entry_by(value) {
            Some((k, _)) => Some(k),
            None => Option::<T>::None,
        };
    }

    /// Remove and free all elements while retaining allocated table capacity.
    @always_inline
    pub fn clear(self: &mut Set<T, A, S>) {
        self.m.clear();
    }

    /// Retain only elements for which `keep` returns true, freeing rejected elements.
    pub fn retain<F: fn(&T) bool>(self: &mut Set<T, A, S>, keep: F)
        ensures self.len() <= old(self.len())
    {
        self.m.retain_with(KeyKeep::<F> { f: keep });
    }

    /// Return a borrowing iterator over elements in arbitrary slot order.
    @always_inline
    pub const fn iter(self: &Set<T, A, S>) MapKeys<T>
        ensures |r| r.idx == 0
    {
        return self.m.keys();
    }

    /// Return true if every element of `self` is contained in `other`.
    pub fn is_subset(self: &Set<T, A, S>, other: &Set<T, A, S>) bool {
        if self.len() > other.len() {
            return false;
        }
        for x in self.iter() {
            if !other.contains(x) {
                return false;
            }
        }
        return true;
    }

    /// Return true if every element of `other` is contained in `self`.
    pub fn is_superset(self: &Set<T, A, S>, other: &Set<T, A, S>) bool {
        return other.is_subset(self);
    }

    /// Return true if `self` and `other` share no common elements.
    pub fn is_disjoint(self: &Set<T, A, S>, other: &Set<T, A, S>) bool {
        for x in self.iter() {
            if other.contains(x) {
                return false;
            }
        }
        return true;
    }

    /// Return a lazy iterator over elements in `self` that are not in `other`.
    pub const fn difference<'b>(self: &'b Set<T, A, S>, other: &'b Set<T, A, S>) SetDifference<'b, T, A, S> {
        return SetDifference::<T, A, S> { it: self.iter(), other: other };
    }

    /// Return a lazy iterator over elements present in both `self` and `other`.
    pub const fn intersection<'b>(self: &'b Set<T, A, S>, other: &'b Set<T, A, S>) SetIntersection<'b, T, A, S> {
        return SetIntersection::<T, A, S> { it: self.iter(), other: other };
    }

    /// Return a lazy iterator over all elements in `self` followed by elements in `other` not in `self`.
    pub const fn set_union<'b>(self: &'b Set<T, A, S>, other: &'b Set<T, A, S>) SetUnion<'b, T, A, S> {
        return SetUnion::<T, A, S> { first: self.iter(), rest: other.difference(self) };
    }

    /// Return a lazy iterator over elements present in exactly one of `self` or `other`.
    pub const fn symmetric_difference<'b>(self: &'b Set<T, A, S>, other: &'b Set<T, A, S>) SetSymmetricDifference<
        'b,
        T,
        A,
        S
    > {
        return SetSymmetricDifference::<T, A, S> { first: self.difference(other), rest: other.difference(self) };
    }
}

extend<T: Hash + Eq, A: Allocator, S: BuildHasher + Default> Set<T, A, S> {
    /// Create an empty set using explicit allocator `alloc` and the default hash builder.
    @always_inline
    pub const fn new_in(alloc: A) Set<T, A, S> {
        return Set::<T, A, S>::with_hasher_in(alloc, S::default());
    }
}

extend<T: Hash + Eq, A: Allocator + Default, S: BuildHasher> Set<T, A, S> {
    /// Create an empty set using the default allocator and explicit hash builder `hasher`.
    @always_inline
    pub const fn with_hasher(hasher: S) Set<T, A, S> {
        return Set::<T, A, S>::with_hasher_in(A::default(), hasher);
    }
}

extend<T: Hash + Eq, A: Allocator + Default, S: BuildHasher + Default> Set<T, A, S> {
    /// Create an empty set using the default allocator and hash builder.
    @always_inline
    pub const fn new() Set<T, A, S> {
        return Set::<T, A, S>::with_hasher_in(A::default(), S::default());
    }
}

extend<T: Hash + Eq, A: Allocator, S: BuildHasher> Set<T, A, S> as Free {
    pub fn free(self: &mut Set<T, A, S>) {
        self.m.free();
    }
}

extend<T: Hash + Eq, A: Allocator + Default, S: BuildHasher + Default> Set<T, A, S> as Default {
    @always_inline
    pub const fn default() Set<T, A, S> {
        return Set::<T, A, S>::new();
    }
}

extend<T: Hash + Eq + Clone, A: Allocator, S: BuildHasher> Set<T, A, S> as Clone {
    pub fn clone(self: &Set<T, A, S>) Set<T, A, S> {
        return Set::<T, A, S> { m: self.m.clone() };
    }
}

extend<T: Hash + Eq, A: Allocator, S: BuildHasher> Set<T, A, S> as Eq {
    spec fn equiv(self: &Set<T, A, S>, other: &Set<T, A, S>) bool {
        return Map::<T, Present, A, S>::equiv(&self.m, &other.m);
    }

    pub fn eq(self: &Set<T, A, S>, other: &Set<T, A, S>) bool {
        return self.m == other.m;
    }

    lemma equiv_refl(a: &Set<T, A, S>) {
        Map::<T, Present, A, S>::equiv_refl(&a.m);
    }

    lemma equiv_sym(a: &Set<T, A, S>, b: &Set<T, A, S>) {
        Map::<T, Present, A, S>::equiv_sym(&a.m, &b.m);
    }

    lemma equiv_trans(a: &Set<T, A, S>, b: &Set<T, A, S>, c: &Set<T, A, S>) {
        Map::<T, Present, A, S>::equiv_trans(&a.m, &b.m, &c.m);
    }
}

extend<T: Hash + Eq + Format, A: Allocator, S: BuildHasher> Set<T, A, S> as Format {
    pub fn fmt(self: &Set<T, A, S>) String {
        let mut s = String::from_str("{");
        let mut first = true;
        for x in self.iter() {
            if !first {
                s.push_str(", ");
            }
            first = false;
            let xs = x.fmt();
            s.push_string(&xs);
        }
        s.push_str("}");
        return s;
    }
}

extend<T: Hash + Eq + Clone, A: Allocator + Default, S: BuildHasher + Default> Set<T, A, S> as From<[]T> {
    pub fn from(value: []T) Set<T, A, S> {
        let mut out = Set::<T, A, S>::new();
        out.reserve(value.len());
        for i in 0..value.len() {
            out.insert(value.at(i).clone());
        }
        return out;
    }
}

/// Borrowing iterator returned by [`Set::difference`], yielding elements in the first set only.
pub struct SetDifference<'b, T: Hash + Eq, A: Allocator, S: BuildHasher> {
    it: MapKeys<'b, T>,
    other: &'b Set<T, A, S>,
}

/// Borrowing iterator returned by [`Set::intersection`], yielding elements common to both sets.
pub struct SetIntersection<'b, T: Hash + Eq, A: Allocator, S: BuildHasher> {
    it: MapKeys<'b, T>,
    other: &'b Set<T, A, S>,
}

/// Borrowing iterator returned by [`Set::set_union`], yielding each element of either set once.
pub struct SetUnion<'b, T: Hash + Eq, A: Allocator, S: BuildHasher> {
    first: MapKeys<'b, T>,
    rest: SetDifference<'b, T, A, S>,
}

/// Borrowing iterator returned by [`Set::symmetric_difference`], yielding elements in exactly one set.
pub struct SetSymmetricDifference<'b, T: Hash + Eq, A: Allocator, S: BuildHasher> {
    first: SetDifference<'b, T, A, S>,
    rest: SetDifference<'b, T, A, S>,
}

extend<'b, T: Hash + Eq, A: Allocator, S: BuildHasher> SetDifference<'b, T, A, S> as Iterator<&'b T> {
    pub fn next(self: &mut SetDifference<'b, T, A, S>) Option<&'b T>
        ensures |r| self.it.idx >= old(self.it.idx)
    {
        loop
            invariant self.it.idx >= old(self.it.idx)
        {
            switch self.it.next() {
                Some(x) => {
                    if !self.other.contains(x) {
                        return Some(x);
                    }
                },
                None => {
                    return Option::<&'b T>::None;
                },
            }
        }
    }

    pub fn size_hint(self: &SetDifference<'b, T, A, S>) (usize, Option<usize>)
        ensures |r| r.0 == 0
    {
        let (_, hi) = self.it.size_hint();
        return (0, hi);
    }
}

extend<'b, T: Hash + Eq, A: Allocator, S: BuildHasher> SetIntersection<'b, T, A, S> as Iterator<&'b T> {
    pub fn next(self: &mut SetIntersection<'b, T, A, S>) Option<&'b T>
        ensures |r| self.it.idx >= old(self.it.idx)
    {
        loop
            invariant self.it.idx >= old(self.it.idx)
        {
            switch self.it.next() {
                Some(x) => {
                    if self.other.contains(x) {
                        return Some(x);
                    }
                },
                None => {
                    return Option::<&'b T>::None;
                },
            }
        }
    }

    pub fn size_hint(self: &SetIntersection<'b, T, A, S>) (usize, Option<usize>)
        ensures |r| r.0 == 0
    {
        let (_, hi) = self.it.size_hint();
        return (0, hi);
    }
}

extend<'b, T: Hash + Eq, A: Allocator, S: BuildHasher> SetUnion<'b, T, A, S> as Iterator<&'b T> {
    pub fn next(self: &mut SetUnion<'b, T, A, S>) Option<&'b T>
        ensures |r| self.first.idx >= old(self.first.idx) && self.rest.it.idx >= old(self.rest.it.idx)
    {
        switch self.first.next() {
            Some(x) => {
                return Some(x);
            },
            None => {},
        }
        return self.rest.next();
    }
}

extend<'b, T: Hash + Eq, A: Allocator, S: BuildHasher> SetSymmetricDifference<'b, T, A, S> as Iterator<&'b T> {
    pub fn next(self: &mut SetSymmetricDifference<'b, T, A, S>) Option<&'b T>
        ensures |r| self.first.it.idx >= old(self.first.it.idx) && self.rest.it.idx >= old(self.rest.it.idx)
    {
        switch self.first.next() {
            Some(x) => {
                return Some(x);
            },
            None => {},
        }
        return self.rest.next();
    }
}
