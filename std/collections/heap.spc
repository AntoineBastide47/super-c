// Binary max-heap priority queue (`BinaryHeap<T, A = Global>`) and ordering inverter (`Reverse<T>`).
// Backed by a contiguous `Vector<T, A>` maintained in max-heap order via `std/slice.spc` heap
// operations. `peek` is O(1); `push`, `pop`, and `PeekMut` updates are O(log n); `from_vector` is
// O(n) Floyd heapification; `iter` yields elements in arbitrary buffer order.
import std::spec::seq as *;

/// Priority queue implemented as a binary max-heap over a contiguous [`Vector`].
///
/// Complexity: `peek` is O(1); `push` and `pop` are O(log n); `from_vector` is O(n).
///
/// ```superc
/// # import std::collections::heap as *;
/// # fn main() i32 {
/// let mut h = BinaryHeap::<i32>::new();
/// h.push(3);
/// h.push(10);
/// h.push(5);
/// assert(h.pop() == Some(10));
/// assert(h.pop() == Some(5));
/// # return 0;
/// # }
/// ```
pub struct BinaryHeap<T, A: Allocator = Global> {
    data: Vector<T, A>,
}

/// Wrapper that reverses [`Ord`] ordering, turning [`BinaryHeap`] into a min-heap.
@derive(Clone, Format, Default)
pub struct Reverse<T> {
    pub v: T, /// wrapped value compared in reverse order
}

extend<T: Hash> Reverse<T> as Hash {
    spec fn hash_chunks(self: &Reverse<T>) Seq<Seq<u8>> {
        return self.v.hash_chunks();
    }

    lemma hash_equiv(a: &Reverse<T>, b: &Reverse<T>) {
        T::hash_equiv(&a.v, &b.v);
    }

    pub fn hash_into<H: Hasher>(self: &Reverse<T>, h: &mut H) {
        self.v.hash_into(h);
    }
}

extend<T: Eq> Reverse<T> as Eq {
    spec fn equiv(self: &Reverse<T>, other: &Reverse<T>) bool {
        return T::equiv(&self.v, &other.v);
    }

    pub fn eq(self: &Reverse<T>, other: &Reverse<T>) bool {
        return self.v == other.v;
    }

    lemma equiv_refl(a: &Reverse<T>) {
        T::equiv_refl(&a.v);
    }

    lemma equiv_sym(a: &Reverse<T>, b: &Reverse<T>) {
        T::equiv_sym(&a.v, &b.v);
    }

    lemma equiv_trans(a: &Reverse<T>, b: &Reverse<T>, c: &Reverse<T>) {
        T::equiv_trans(&a.v, &b.v, &c.v);
    }
}

extend<T: Ord> Reverse<T> as Ord {
    spec fn less(self: &Reverse<T>, other: &Reverse<T>) bool {
        return T::less(&other.v, &self.v);
    }

    pub fn cmp(self: &Reverse<T>, other: &Reverse<T>) i32 {
        assert T::equiv(&other.v, &self.v) == T::equiv(&self.v, &other.v) by {
            if T::equiv(&other.v, &self.v) {
                T::equiv_sym(&other.v, &self.v);
            }
            if T::equiv(&self.v, &other.v) {
                T::equiv_sym(&self.v, &other.v);
            }
        };
        return other.v.cmp(&self.v);
    }

    lemma less_irrefl(a: &Reverse<T>) {
        T::less_irrefl(&a.v);
    }

    lemma less_trans(a: &Reverse<T>, b: &Reverse<T>, c: &Reverse<T>) {
        T::less_trans(&c.v, &b.v, &a.v);
    }

    lemma less_total(a: &Reverse<T>, b: &Reverse<T>) {
        T::less_total(&a.v, &b.v);
    }

    lemma less_equiv(a: &Reverse<T>, b: &Reverse<T>, c: &Reverse<T>) {
        T::less_equiv(&a.v, &b.v, &c.v);
    }
}

/// Mutable guard to the top element of a [`BinaryHeap`]; restores heap order on drop.
pub struct PeekMut<'a, T, A: Allocator> {
    heap: &'a mut BinaryHeap<T, A>,
}

lemma pop_perm_step<T>(s0: Seq<T>, s1: Seq<T>)
    requires s1.len() > 0 && seq_perm(s1, s0)
    ensures seq_perm(s1.take(s1.len() - 1).push(s1[s1.len() - 1]), s0)
{
    let n = s1.len();
    let t = s1.take(n - 1).push(s1[n - 1]);
    assert t == s1 by {
        assert t.len() == n by {};
        assert forall k in 0..n { t[k] == s1[k] } by {};
    };
}

lemma seq_heap_clone<T: Ord>(a: Seq<T>, b: Seq<T>)
    requires a.len() == b.len() && seq_heap(a)
    requires forall k in 0..a.len() as int { T::equiv(&a[k], &b[k]) }
    ensures seq_heap(b)
{
    let n = a.len() as int;
    if n <= 1 {
        return;
    }
    let mut i: int = 1;
    while i < n
        invariant 1 <= i && i <= n
        invariant forall q in 1..i { !T::less(&b[(q - 1) / 2], &b[q]) }
        decreases n - i
    {
        let p = (i - 1) / 2;
        if T::less(&b[p], &b[i]) {
            T::equiv_sym(&a[p], &b[p]);
            T::less_equiv(&b[p], &a[p], &b[i]);
            T::equiv_sym(&a[i], &b[i]);
            T::less_equiv(&b[i], &a[i], &a[p]);
        }
        i += 1;
    }
}

extend<T: Ord, A: Allocator> BinaryHeap<T, A> {
    /// Ghost sequence view of the underlying heap buffer.
    pub spec fn view(self: &BinaryHeap<T, A>) Seq<T> {
        return self.data.view();
    }

    /// Create an empty heap backed by allocator `alloc`.
    pub const fn new_in(alloc: A) BinaryHeap<T, A>
        ensures |r| r.view().len() == 0 && seq_heap(r.view())
    {
        return BinaryHeap::<T, A> { data: Vector::<T, A>::new_in(alloc) };
    }

    /// Create an empty heap with space for at least `cap` elements in allocator `alloc`.
    ///
    /// Panics: `cap` exceeds the maximum [`Vector`] length or allocation fails.
    pub fn with_capacity_in(alloc: A, cap: usize) BinaryHeap<T, A>
        panics if cap as int > Vector::<T, A>::max_len()
        ensures |r| r.view().len() == 0 && seq_heap(r.view())
    {
        return BinaryHeap::<T, A> { data: Vector::<T, A>::with_capacity_in(alloc, cap) };
    }

    /// Build a max-heap in place from `v` using Floyd's linear-time heapification.
    ///
    /// Complexity: O(n).
    pub fn from_vector(v: Vector<T, A>) BinaryHeap<T, A>
        ensures |r| r.view().len() == old(v.view()).len() && seq_perm(r.view(), old(v.view())) && seq_heap(r.view())
        panics if true
    {
        let mut data = v;
        data.as_mut_slice().heapify();
        return BinaryHeap::<T, A> { data: data };
    }

    /// Return the number of elements in the heap.
    pub const fn len(self: &BinaryHeap<T, A>) usize
        ensures |r| r as int == self.view().len()
    {
        return self.data.len();
    }

    /// Return `true` when the heap contains no elements.
    pub const fn is_empty(self: &BinaryHeap<T, A>) bool
        ensures |r| r == (self.view().len() == 0)
    {
        return self.data.is_empty();
    }

    /// Return the allocated element capacity without reallocating.
    pub const fn capacity(self: &BinaryHeap<T, A>) usize {
        return self.data.capacity();
    }

    /// Reserve capacity for at least `additional` more elements.
    ///
    /// Panics: new capacity exceeds the maximum [`Vector`] length.
    pub fn reserve(self: &mut BinaryHeap<T, A>, additional: usize)
        panics if self.view().len() + additional as int > Vector::<T, A>::max_len()
        ensures self.view() == old(self.view())
    {
        self.data.reserve(additional);
    }

    /// Push `value` onto the heap and sift it up to restore max-heap order.
    ///
    /// Complexity: O(log n) comparisons; amortized O(1) buffer growth.
    pub fn push(self: &mut BinaryHeap<T, A>, value: T)
        panics if true
        ensures self.view().len() == old(self.view()).len() + 1
        ensures seq_perm(self.view(), old(self.view()).push(value))
        ensures seq_heap(old(self.view())) ==> seq_heap(self.view())
    {
        self.data.push(value);
        assert self.data.view().take(self.data.view().len() - 1) == old(self.data.view()) by {};
        self.data.as_mut_slice().push_heap();
    }

    /// Remove and return the greatest element, or `None` if empty.
    ///
    /// Complexity: O(log n).
    pub fn pop(self: &mut BinaryHeap<T, A>) Option<T>
        panics if true
        ensures |r| r.is_some() == old(self.view()).len() > 0
        ensures old(self.view()).len() == 0 ==> self.view() == old(self.view())
        ensures old(self.view()).len() > 0 ==> self.view().len() == old(self.view()).len() - 1
        ensures |r| old(self.view()).len() == 0 ==> r == Option::<T>::None
        ensures |r| old(self.view()).len() > 0 && seq_heap(old(self.view())) ==> r == Some(old(self.view())[0]) && seq_perm(
            self.view().push(old(self.view())[0]),
            old(self.view()),
        ) && seq_heap(self.view())
    {
        if self.data.is_empty() {
            return None;
        }
        ghost let s0 = self.data.view();
        self.data.as_mut_slice().pop_heap();
        ghost let s1 = self.data.view();
        let res = self.data.pop();
        pop_perm_step(s0, s1);
        T::equiv_refl(&s0[0]);
        return res;
    }

    /// Return a reference to the greatest element without removing it, or `None` if empty.
    ///
    /// Complexity: O(1).
    pub const fn peek(self: &BinaryHeap<T, A>) Option<&T>
        ensures |r| r.is_some() == self.view().len() > 0
        ensures |r| switch r {
            Some(p) => *p == self.view()[0],
            None => true,
        }
    {
        if self.data.is_empty() {
            return None;
        }
        return Some(self.data.at(0));
    }

    /// Return a [`PeekMut`] guard to mutate the greatest element; heap order restores on drop.
    ///
    /// Complexity: O(1) to acquire, O(log n) on drop.
    pub const fn peek_mut(self: &mut BinaryHeap<T, A>) Option<PeekMut<T, A>> {
        if self.data.is_empty() {
            return None;
        }
        return Some(PeekMut::<T, A> { heap: self });
    }

    /// Move all elements from `other` into `self`, leaving `other` empty.
    ///
    /// Complexity: O(other.len() * log(self.len() + other.len())).
    pub fn append(self: &mut BinaryHeap<T, A>, other: &mut BinaryHeap<T, A>)
        panics if true
        ensures other.view().len() == 0
        ensures seq_heap(old(self.view())) ==> seq_heap(self.view())
    {
        self.data.reserve(other.data.len());
        while !other.data.is_empty()
            invariant seq_heap(old(self.view())) ==> seq_heap(self.view())
            decreases other.data.view().len()
        {
            if let Some(x) = other.data.pop() {
                self.push(x);
            }
        }
    }

    /// Keep only elements satisfying `keep`, then re-heapify in place.
    ///
    /// Complexity: O(n).
    pub fn retain<F: fn(&T) bool>(self: &mut BinaryHeap<T, A>, keep: F)
        panics if true
        ensures seq_heap(self.view())
    {
        self.data.retain(keep);
        self.data.as_mut_slice().heapify();
    }

    /// Drop all elements, retaining allocated capacity.
    pub fn clear(self: &mut BinaryHeap<T, A>)
        ensures self.view().len() == 0 && seq_heap(self.view())
    {
        self.data.clear();
    }

    /// Return an iterator over elements in arbitrary internal buffer order (not sorted order).
    pub const fn iter(self: &BinaryHeap<T, A>) VecIter<T>
        ensures |r| r.idx == 0 && r.stop == self.len()
    {
        return self.data.iter();
    }

    /// View the underlying heap-ordered buffer as an immutable slice.
    pub const fn as_slice(self: &BinaryHeap<T, A>) []T
        ensures |r| r.view() == self.view()
    {
        return self.data.as_slice();
    }

    /// Consume the heap and return its underlying [`Vector`] in arbitrary heap order.
    pub fn into_vector(self: BinaryHeap<T, A>) Vector<T, A>
        ensures |r| r.view() == old(self.view())
    {
        return switch self {
            BinaryHeap { data: data } => data,
        };
    }

    /// Consume the heap and return a [`Vector`] sorted in ascending order.
    ///
    /// Complexity: O(n log n).
    pub fn into_sorted_vector(self: BinaryHeap<T, A>) Vector<T, A>
        panics if true
        ensures |r| r.view().len() == old(self.view()).len() && seq_perm(r.view(), old(self.view())) && (seq_heap(
            old(self.view()),
        ) ==> seq_sorted(r.view()))
    {
        let mut v = self.into_vector();
        v.as_mut_slice().sort();
        return v;
    }
}

extend<T: Ord, A: Allocator + Default> BinaryHeap<T, A> {
    /// Create an empty heap using the default allocator.
    pub const fn new() BinaryHeap<T, A>
        ensures |r| r.view().len() == 0 && seq_heap(r.view())
    {
        return BinaryHeap::<T, A> { data: Vector::<T, A>::new() };
    }

    /// Create an empty heap with space for at least `cap` elements.
    ///
    /// Panics: `cap` exceeds the maximum [`Vector`] length.
    pub fn with_capacity(cap: usize) BinaryHeap<T, A>
        panics if cap as int > Vector::<T, A>::max_len()
        ensures |r| r.view().len() == 0 && seq_heap(r.view())
    {
        return BinaryHeap::<T, A> { data: Vector::<T, A>::with_capacity(cap) };
    }
}

extend<'a, T: Ord, A: Allocator> PeekMut<'a, T, A> {
    /// Remove and return the guarded top element without running the drop sift-down twice.
    pub fn pop(self: PeekMut<'a, T, A>) T {
        let top = self.heap.pop().unwrap();
        forget(self);
        return top;
    }
}

extend<'a, T: Ord, A: Allocator> PeekMut<'a, T, A> as Deref<T> {
    pub fn deref(self: &PeekMut<'a, T, A>) &T {
        return self.heap.data.at(0);
    }
}

extend<'a, T: Ord, A: Allocator> PeekMut<'a, T, A> as DerefMut<T> {
    pub fn deref_mut(self: &mut PeekMut<'a, T, A>) &mut T {
        return self.heap.data.index_mut(0);
    }
}

extend<'a, T: Ord, A: Allocator> PeekMut<'a, T, A> as Free {
    pub fn free(self: &mut PeekMut<'a, T, A>) {
        heap_restore_top(&mut self.heap.data);
    }
}

extend<T: Ord + Clone, A: Allocator> BinaryHeap<T, A> as Clone {
    pub fn clone(self: &BinaryHeap<T, A>) BinaryHeap<T, A>
        ensures |r| r.view().len() == self.view().len() && (seq_heap(self.view()) ==> seq_heap(r.view()))
    {
        let out = self.data.clone();
        assert seq_heap(self.data.view()) ==> seq_heap(out.view()) by {
            if seq_heap(self.data.view()) {
                seq_heap_clone(self.data.view(), out.view());
            }
        };
        return BinaryHeap::<T, A> { data: out };
    }
}

extend<T: Ord + Format, A: Allocator> BinaryHeap<T, A> as Format {
    pub fn fmt(self: &BinaryHeap<T, A>) String {
        return self.data.fmt();
    }
}

extend<T: Ord, A: Allocator + Default> BinaryHeap<T, A> as Default {
    pub const fn default() BinaryHeap<T, A> {
        return BinaryHeap::<T, A>::new();
    }
}

extend<T: Ord + Clone, A: Allocator + Default> BinaryHeap<T, A> as From<[]T> {
    pub fn from(value: []T) BinaryHeap<T, A> {
        let mut v = Vector::<T, A>::with_capacity(value.len);
        for i in 0..value.len {
            v.push(value[i].clone());
        }
        return BinaryHeap::<T, A>::from_vector(v);
    }
}
