// BTreeSet public API, set-algebra iterators, and trait implementations.
import std::collections::btree::core as *;
import std::collections::btree::map as *;
import std::spec::quant as *;
import std::spec::seq as *;
import std::spec::dict as *;

/// Zero-sized marker value stored internally for every member of a [`BTreeSet`].
@derive(Clone, Eq, Hash)
pub struct Member {}

/// Ordered set of unique elements `T` backed by a [`BTreeMap`] with zero-sized [`Member`] values.
///
/// ```superc
/// # import std::collections::btree as *;
/// # fn main() i32 {
/// let mut s = BTreeSet::<i32>::new();
/// assert(s.insert(3));
/// assert(s.insert(1));
/// assert(!s.insert(3));
/// assert(*s.first().unwrap() == 1);
/// assert(s.contains(&3));
/// # return 0;
/// # }
/// ```
pub struct BTreeSet<T: Ord, A: Allocator = Global> {
    pub(module) m: BTreeMap<T, Member, A>,
}

/// Double-ended borrowing iterator over the elements of a [`BTreeSet`] in ascending order.
pub struct BTreeSetIter<'a, T> {
    pub(module) it: BTreeIter<'a, T, Member>,
}

/// Double-ended borrowing iterator over a bounded range of a [`BTreeSet`] in ascending order.
pub struct BTreeSetRange<'a, T> {
    pub(module) it: BTreeRange<'a, T, Member>,
}

/// Borrowing iterator yielding elements in either of two [`BTreeSet`]s once, in ascending order.
pub struct BTreeUnion<'a, T> {
    pub(module) a: BTreeSetIter<'a, T>,
    pub(module) b: BTreeSetIter<'a, T>,
    pub(module) pa: Option<&'a T>,
    pub(module) pb: Option<&'a T>,
}

/// Borrowing iterator yielding elements common to two [`BTreeSet`]s, in ascending order.
pub struct BTreeIntersection<'a, T> {
    pub(module) a: BTreeSetIter<'a, T>,
    pub(module) b: BTreeSetIter<'a, T>,
    pub(module) pa: Option<&'a T>,
    pub(module) pb: Option<&'a T>,
}

/// Borrowing iterator yielding elements in the first [`BTreeSet`] but not the second, in ascending order.
pub struct BTreeDifference<'a, T> {
    pub(module) a: BTreeSetIter<'a, T>,
    pub(module) b: BTreeSetIter<'a, T>,
    pub(module) pa: Option<&'a T>,
    pub(module) pb: Option<&'a T>,
}

/// Borrowing iterator yielding elements in exactly one of two [`BTreeSet`]s, in ascending order.
pub struct BTreeSymmetricDifference<'a, T> {
    pub(module) a: BTreeSetIter<'a, T>,
    pub(module) b: BTreeSetIter<'a, T>,
    pub(module) pa: Option<&'a T>,
    pub(module) pb: Option<&'a T>,
}

extend<T: Ord, A: Allocator> BTreeSet<T, A> {
    /// Logical membership dictionary for verification specs.
    pub spec fn view(self: &BTreeSet<T, A>) Dict<T, Member> {
        return self.m.view();
    }

    /// Logical sequence of `(element, Member)` entries in ascending order for verification specs.
    pub spec fn entries(self: &BTreeSet<T, A>) Seq<(T, Member)> {
        return self.m.entries();
    }

    /// Creates an empty set backed by `alloc` without allocating.
    pub const fn new_in(alloc: A) BTreeSet<T, A>
        ensures |r| r.entries().len() == 0 && r.view().len() == 0
        panics if false
    {
        return BTreeSet::<T, A> { m: BTreeMap::<T, Member, A>::new_in(alloc) };
    }

    /// Returns the number of elements in the set.
    pub const fn len(self: &BTreeSet<T, A>) usize
        ensures |r| r as int == self.view().len()
        panics if false
    {
        return self.m.len();
    }

    /// Returns `true` when the set contains no elements.
    pub const fn is_empty(self: &BTreeSet<T, A>) bool
        ensures |r| r == (self.view().len() == 0)
        panics if false
    {
        return self.m.is_empty();
    }

    /// Frees every element and deallocates all tree nodes.
    pub const fn clear(self: &mut BTreeSet<T, A>)
        ensures self.entries().len() == 0 && self.view().len() == 0
        panics if false
    {
        self.m.clear();
    }

    /// Inserts `value`, returning `true` if absent; duplicates are freed and the stored element is kept.
    ///
    /// Panics: if `len == usize::MAX` when inserting a new element.
    /// Complexity: O(log n).
    pub fn insert(self: &mut BTreeSet<T, A>, value: T) bool
        ensures self.view() == old(self.view()).insert(value, Member {})
        ensures |r| r == !old(self.view()).has(value)
        ensures self.view().len() <= old(self.view()).len() + 1
        panics if self.view().len() == usize::MAX as int
    {
        dict_len::<T, Member>(self.m.entries());
        return self.m.insert(value, Member {}).is_none();
    }

    /// Removes and frees the element matching `value`, returning `true` if it was present.
    ///
    /// Complexity: O(log n).
    pub fn remove(self: &mut BTreeSet<T, A>, value: &T) bool
        ensures self.view() == old(self.view()).remove(*value)
        ensures |r| r == old(self.view()).has(*value)
        panics if false
    {
        return self.m.remove(value).is_some();
    }

    /// Returns `true` if the set contains an element equivalent to `value`.
    ///
    /// Complexity: O(log n).
    pub fn contains(self: &BTreeSet<T, A>, value: &T) bool
        ensures |r| r == self.view().has(*value)
        panics if false
    {
        return self.m.contains_key(value);
    }

    /// Returns a reference to the smallest element, or `None` if empty.
    ///
    /// Complexity: O(log n).
    pub const fn first(self: &BTreeSet<T, A>) Option<&T>
        ensures |r| r.is_some() == self.entries().len() > 0
        panics if false
    {
        if let Some((k, _)) = self.m.first_key_value() {
            return Some(k);
        }
        return None;
    }

    /// Returns a reference to the largest element, or `None` if empty.
    ///
    /// Complexity: O(log n).
    pub const fn last(self: &BTreeSet<T, A>) Option<&T>
        ensures |r| r.is_some() == self.entries().len() > 0
        panics if false
    {
        if let Some((k, _)) = self.m.last_key_value() {
            return Some(k);
        }
        return None;
    }

    /// Removes and returns the smallest element, or `None` if empty.
    ///
    /// Complexity: O(log n).
    pub fn pop_first(self: &mut BTreeSet<T, A>) Option<T>
        ensures |r| old(self.entries()).len() > 0 ==> r == Some(old(self.entries())[0].0) && self.entries() == old(self.entries()).skip(
            1,
        )
        ensures |r| old(self.entries()).len() == 0 ==> r.is_none() && self.entries() == old(self.entries())
        panics if false
    {
        if let Some((k, _)) = self.m.pop_first() {
            T::equiv_refl(&k);
            return Some(k);
        }
        return None;
    }

    /// Removes and returns the largest element, or `None` if empty.
    ///
    /// Complexity: O(log n).
    pub fn pop_last(self: &mut BTreeSet<T, A>) Option<T>
        ensures |r| old(self.entries()).len() > 0 ==> r == Some(old(self.entries())[old(self.entries()).len() - 1].0) && self.entries() == old(self.entries()).take(
            old(self.entries()).len() - 1,
        )
        ensures |r| old(self.entries()).len() == 0 ==> r.is_none() && self.entries() == old(self.entries())
        panics if false
    {
        if let Some((k, _)) = self.m.pop_last() {
            T::equiv_refl(&k);
            return Some(k);
        }
        return None;
    }

    /// Returns a double-ended borrowing iterator over elements in ascending order.
    pub const fn iter(self: &BTreeSet<T, A>) BTreeSetIter<T>
        ensures |r| r.it.len == self.m.raw_len()
    {
        return BTreeSetIter::<T> { it: self.m.iter() };
    }

    /// Returns a double-ended borrowing iterator over elements between `lo` and `hi` in ascending order.
    ///
    /// Panics: if `lo` exceeds `hi`, or if both bounds are `Excluded` for equivalent elements.
    pub fn range<'s>(self: &'s BTreeSet<T, A>, lo: Bound<&T>, hi: Bound<&T>) BTreeSetRange<'s, T> {
        return BTreeSetRange::<T> { it: BTreeRange::<T, Member> { gaps: self.m.range_gaps(lo, hi) } };
    }

    /// Returns an iterator yielding elements in `self` or `other` once, in ascending order.
    ///
    /// Complexity: O(n + m) for a full traversal.
    pub const fn union_with<'s>(self: &'s BTreeSet<T, A>, other: &'s BTreeSet<T, A>) BTreeUnion<'s, T> {
        let mut a = self.iter();
        let mut b = other.iter();
        let pa = a.next_ref();
        let pb = b.next_ref();
        return BTreeUnion::<T> { a: a, b: b, pa: pa, pb: pb };
    }

    /// Returns an iterator yielding elements present in both `self` and `other`, in ascending order.
    ///
    /// Complexity: O(n + m) for a full traversal.
    pub const fn intersection<'s>(self: &'s BTreeSet<T, A>, other: &'s BTreeSet<T, A>) BTreeIntersection<'s, T> {
        let mut a = self.iter();
        let mut b = other.iter();
        let pa = a.next_ref();
        let pb = b.next_ref();
        return BTreeIntersection::<T> { a: a, b: b, pa: pa, pb: pb };
    }

    /// Returns an iterator yielding elements in `self` but not in `other`, in ascending order.
    ///
    /// Complexity: O(n + m) for a full traversal.
    pub const fn difference<'s>(self: &'s BTreeSet<T, A>, other: &'s BTreeSet<T, A>) BTreeDifference<'s, T> {
        let mut a = self.iter();
        let mut b = other.iter();
        let pa = a.next_ref();
        let pb = b.next_ref();
        return BTreeDifference::<T> { a: a, b: b, pa: pa, pb: pb };
    }

    /// Returns an iterator yielding elements in exactly one of `self` and `other`, in ascending order.
    ///
    /// Complexity: O(n + m) for a full traversal.
    pub const fn symmetric_difference<'s>(self: &'s BTreeSet<T, A>, other: &'s BTreeSet<T, A>) BTreeSymmetricDifference<
        's,
        T
    > {
        let mut a = self.iter();
        let mut b = other.iter();
        let pa = a.next_ref();
        let pb = b.next_ref();
        return BTreeSymmetricDifference::<T> { a: a, b: b, pa: pa, pb: pb };
    }

    /// Returns `true` if every element of `self` is contained in `other`.
    ///
    /// Complexity: O(n + m).
    pub fn is_subset(self: &BTreeSet<T, A>, other: &BTreeSet<T, A>) bool {
        if self.len() > other.len() {
            return false;
        }
        let mut b = other.iter();
        let mut pb = b.next_ref();
        let mut a = self.iter();
        while let Some(x) = a.next() {
            loop {
                if let Some(y) = pb {
                    let c = x.cmp(y);
                    if c < 0 {
                        return false;
                    }
                    pb = b.next_ref();
                    if c == 0 {
                        break;
                    }
                } else {
                    return false;
                }
            }
        }
        return true;
    }

    /// Returns `true` if every element of `other` is contained in `self`.
    ///
    /// Complexity: O(n + m).
    pub fn is_superset(self: &BTreeSet<T, A>, other: &BTreeSet<T, A>) bool {
        return other.is_subset(self);
    }

    /// Returns `true` if `self` and `other` share no elements.
    ///
    /// Complexity: O(n + m).
    pub fn is_disjoint(self: &BTreeSet<T, A>, other: &BTreeSet<T, A>) bool {
        let mut it = self.intersection(other);
        return it.next().is_none();
    }
}

extend<T: Ord, A: Allocator> BTreeSet<T, A> {
    /// Verifies the underlying B-tree structural invariants and returns the tree height.
    ///
    /// Panics: if any B-tree invariant is violated.
    /// Complexity: O(n).
    pub fn check_invariants(self: &BTreeSet<T, A>) usize {
        return self.m.check_invariants();
    }
}

extend<T: Ord, A: Allocator + Default> BTreeSet<T, A> {
    /// Creates an empty set on the default allocator without allocating.
    pub const fn new() BTreeSet<T, A>
        ensures |r| r.entries().len() == 0 && r.view().len() == 0
        panics if false
    {
        return BTreeSet::<T, A>::new_in(A::default());
    }
}

extend<'a, T> BTreeSetIter<'a, T> {
    pub(module) const fn next_ref(self: &mut BTreeSetIter<'a, T>) Option<&'a T>
        ensures |r| old(self.it.len) == 0 ==> r.is_none() && self.it.len == 0
        ensures |r| old(self.it.len) > 0 ==> r.is_some() && self.it.len == old(self.it.len) - 1
    {
        if self.it.len == 0 {
            return None;
        }
        self.it.len -= 1;
        let (n, i) = self.it.gaps.iter_next_kv();
        return Some(n.key_ref(i));
    }
}

extend<'a, T> BTreeSetIter<'a, T> as Iterator<&T> {
    /// Returns the next element in ascending order, or `None` when exhausted.
    pub fn next(self: &mut BTreeSetIter<'a, T>) Option<&T>
        ensures |r| old(self.it.len) == 0 ==> r.is_none() && self.it.len == 0
        ensures |r| old(self.it.len) > 0 ==> r.is_some() && self.it.len == old(self.it.len) - 1
    {
        return self.next_ref();
    }

    /// Returns the exact remaining element count as `(len, Some(len))`.
    pub fn size_hint(self: &BTreeSetIter<'a, T>) (usize, Option<usize>)
        ensures |r| r.0 == self.it.len && r.1 == Option::<usize>::Some(self.it.len)
    {
        return (self.it.len, Option::<usize>::Some(self.it.len));
    }
}

extend<'a, T> BTreeSetIter<'a, T> as DoubleEndedIterator<&T> {
    /// Returns the next element from the back in descending order, or `None` when exhausted.
    pub fn next_back(self: &mut BTreeSetIter<'a, T>) Option<&T>
        ensures |r| old(self.it.len) == 0 ==> r.is_none() && self.it.len == 0
        ensures |r| old(self.it.len) > 0 ==> r.is_some() && self.it.len == old(self.it.len) - 1
    {
        if self.it.len == 0 {
            return None;
        }
        self.it.len -= 1;
        let (n, i) = self.it.gaps.iter_next_back_kv();
        return Some(n.key_ref(i));
    }
}

extend<'a, T> BTreeSetRange<'a, T> as Iterator<&T> {
    /// Returns the next element in the range in ascending order, or `None` when exhausted.
    pub fn next(self: &mut BTreeSetRange<'a, T>) Option<&T>
        ensures |r| old(self.it.gaps.is_empty()) ==> r.is_none()
        ensures |r| !old(self.it.gaps.is_empty()) ==> r.is_some()
    {
        if self.it.gaps.is_empty() {
            return None;
        }
        let (n, i) = self.it.gaps.iter_next_kv();
        return Some(n.key_ref(i));
    }
}

extend<'a, T> BTreeSetRange<'a, T> as DoubleEndedIterator<&T> {
    /// Returns the next element from the back of the range in descending order, or `None` when exhausted.
    pub fn next_back(self: &mut BTreeSetRange<'a, T>) Option<&T>
        ensures |r| old(self.it.gaps.is_empty()) ==> r.is_none()
        ensures |r| !old(self.it.gaps.is_empty()) ==> r.is_some()
    {
        if self.it.gaps.is_empty() {
            return None;
        }
        let (n, i) = self.it.gaps.iter_next_back_kv();
        return Some(n.key_ref(i));
    }
}

extend<'a, T: Ord> BTreeUnion<'a, T> as Iterator<&T> {
    /// Returns the next union element in ascending order, or `None` when both inputs are exhausted.
    pub fn next(self: &mut BTreeUnion<'a, T>) Option<&T>
        ensures |r| r.is_none() ==> self.pa.is_none() && self.pb.is_none()
        ensures |r| self.a.it.len <= old(self.a.it.len) && self.b.it.len <= old(self.b.it.len)
    {
        if let Some(r) = self.pa {
            if let Some(rb) = self.pb {
                let c = r.cmp(rb);
                if c > 0 {
                    self.pb = self.b.next_ref();
                    return Some(rb);
                }
                if c == 0 {
                    self.pb = self.b.next_ref();
                }
            }
            self.pa = self.a.next_ref();
            return Some(r);
        }
        if let Some(rb) = self.pb {
            self.pb = self.b.next_ref();
            return Some(rb);
        }
        return None;
    }
}

extend<'a, T: Ord> BTreeIntersection<'a, T> as Iterator<&T> {
    /// Returns the next shared element in ascending order, or `None` when exhausted.
    pub fn next(self: &mut BTreeIntersection<'a, T>) Option<&T>
        ensures |r| r.is_none() ==> self.pa.is_none() || self.pb.is_none()
        ensures |r| self.a.it.len <= old(self.a.it.len) && self.b.it.len <= old(self.b.it.len)
    {
        loop
            invariant self.a.it.len <= old(self.a.it.len) && self.b.it.len <= old(self.b.it.len)
        {
            if let Some(ra) = self.pa {
                if let Some(rb) = self.pb {
                    let c = ra.cmp(rb);
                    if c < 0 {
                        self.pa = self.a.next_ref();
                    } else if c > 0 {
                        self.pb = self.b.next_ref();
                    } else {
                        self.pa = self.a.next_ref();
                        self.pb = self.b.next_ref();
                        return Some(ra);
                    }
                } else {
                    return None;
                }
            } else {
                return None;
            }
        }
    }
}

extend<'a, T: Ord> BTreeDifference<'a, T> as Iterator<&T> {
    /// Returns the next element in the first set not in the second, or `None` when exhausted.
    pub fn next(self: &mut BTreeDifference<'a, T>) Option<&T>
        ensures |r| r.is_none() ==> self.pa.is_none()
        ensures |r| self.a.it.len <= old(self.a.it.len) && self.b.it.len <= old(self.b.it.len)
    {
        loop
            invariant self.a.it.len <= old(self.a.it.len) && self.b.it.len <= old(self.b.it.len)
        {
            if let Some(ra) = self.pa {
                if let Some(rb) = self.pb {
                    let c = ra.cmp(rb);
                    if c < 0 {
                        self.pa = self.a.next_ref();
                        return Some(ra);
                    }
                    if c == 0 {
                        self.pa = self.a.next_ref();
                    }
                    self.pb = self.b.next_ref();
                } else {
                    self.pa = self.a.next_ref();
                    return Some(ra);
                }
            } else {
                return None;
            }
        }
    }
}

extend<'a, T: Ord> BTreeSymmetricDifference<'a, T> as Iterator<&T> {
    /// Returns the next element present in exactly one set in ascending order, or `None` when exhausted.
    pub fn next(self: &mut BTreeSymmetricDifference<'a, T>) Option<&T>
        ensures |r| r.is_none() ==> self.pa.is_none() && self.pb.is_none()
        ensures |r| self.a.it.len <= old(self.a.it.len) && self.b.it.len <= old(self.b.it.len)
    {
        loop
            invariant self.a.it.len <= old(self.a.it.len) && self.b.it.len <= old(self.b.it.len)
        {
            if let Some(ra) = self.pa {
                if let Some(rb) = self.pb {
                    let c = ra.cmp(rb);
                    if c < 0 {
                        self.pa = self.a.next_ref();
                        return Some(ra);
                    }
                    if c > 0 {
                        self.pb = self.b.next_ref();
                        return Some(rb);
                    }
                    self.pa = self.a.next_ref();
                    self.pb = self.b.next_ref();
                } else {
                    self.pa = self.a.next_ref();
                    return Some(ra);
                }
            } else {
                if let Some(rb) = self.pb {
                    self.pb = self.b.next_ref();
                    return Some(rb);
                }
                return None;
            }
        }
    }
}

extend<T: Ord, A: Allocator> BTreeSet<T, A> as Free {
    /// Frees every element and deallocates all tree nodes.
    pub fn free(self: &mut BTreeSet<T, A>) {
        self.m.clear();
    }
}

extend<T: Ord, A: Allocator + Default> BTreeSet<T, A> as Default {
    /// Creates an empty set on the default allocator.
    pub const fn default() BTreeSet<T, A> {
        return BTreeSet::<T, A>::new();
    }
}

extend<T: Ord + Clone, A: Allocator> BTreeSet<T, A> as Clone {
    /// Deep-clones all elements into a new set with full nodes using the same allocator handle.
    pub fn clone(self: &BTreeSet<T, A>) BTreeSet<T, A> {
        return BTreeSet::<T, A> { m: self.m.clone() };
    }
}

extend<T: Ord, A: Allocator> BTreeSet<T, A> as Eq {
    pub(module) spec fn equiv(self: &BTreeSet<T, A>, other: &BTreeSet<T, A>) bool {
        return BTreeMap::<T, Member, A>::equiv(&self.m, &other.m);
    }

    /// Returns `true` when both sets contain the same elements.
    pub fn eq(self: &BTreeSet<T, A>, other: &BTreeSet<T, A>) bool {
        return self.m.eq(&other.m);
    }

    pub(module) lemma equiv_refl(a: &BTreeSet<T, A>) {
        BTreeMap::<T, Member, A>::equiv_refl(&a.m);
    }

    pub(module) lemma equiv_sym(a: &BTreeSet<T, A>, b: &BTreeSet<T, A>) {
        BTreeMap::<T, Member, A>::equiv_sym(&a.m, &b.m);
    }

    pub(module) lemma equiv_trans(a: &BTreeSet<T, A>, b: &BTreeSet<T, A>, c: &BTreeSet<T, A>) {
        BTreeMap::<T, Member, A>::equiv_trans(&a.m, &b.m, &c.m);
    }
}

extend<T: Ord + Hash, A: Allocator> BTreeSet<T, A> as Hash {
    pub(module) spec fn hash_chunks(self: &BTreeSet<T, A>) Seq<Seq<u8>> {
        return BTreeMap::<T, Member, A>::hash_chunks(&self.m);
    }

    pub(module) lemma hash_equiv(a: &BTreeSet<T, A>, b: &BTreeSet<T, A>) {
        BTreeMap::<T, Member, A>::hash_equiv(&a.m, &b.m);
    }

    /// Hashes the element count followed by each element in ascending order.
    pub fn hash_into<H: Hasher>(self: &BTreeSet<T, A>, h: &mut H) {
        self.m.hash_into(h);
    }
}

extend<T: Ord + Format, A: Allocator> BTreeSet<T, A> as Format {
    /// Formats elements in ascending order as `{e0, e1, ...}`.
    pub fn fmt(self: &BTreeSet<T, A>) String {
        let mut s = String::from_str("{");
        let mut first = true;
        let mut it = self.iter();
        while let Some(x) = it.next() {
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

extend<T: Ord + Clone, A: Allocator + Default> BTreeSet<T, A> as From<[]T> {
    /// Creates a set by cloning and inserting all elements of `value`.
    pub fn from(value: []T) BTreeSet<T, A> {
        let mut out = BTreeSet::<T, A>::new();
        for i in 0..value.len() {
            out.insert(value.at(i).clone());
        }
        return out;
    }
}
