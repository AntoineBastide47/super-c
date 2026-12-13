// A binary max-heap priority queue over a Vector, and `Reverse`, which turns it into a min-heap. Import
// with `import std::collections::heap;`.
//
// `BinaryHeap<T: Ord, A = Global>` keeps its elements in one contiguous buffer through allocator `A` in
// heap order (every element not less than its children), with the shared heap operations of std/slice.spc.
// The largest element is the top. Another order is a wrapper type with its own `Ord` (`Reverse<T>` for
// the smallest first), as C++ `priority_queue` takes a comparator.
//
// Complexity (C++ [priority.queue] and the heap algorithms of [alg.heap.operations]): push is O(log n)
// comparisons (amortized O(1) element moves for the buffer growth), pop and a `peek_mut` change are
// O(log n), peek is O(1), `from` a Vector or slice is O(n) (Floyd's heap construction), and
// `into_sorted_vector` is O(n log n). Iteration (`iter`, `drain`) is in buffer order, not priority order.
//
// Invalidation: push, pop, append, retain and clear end every borrow of the heap (the borrow checker
// enforces it); `peek_mut` holds the heap mutably until its guard drops, then restores the order.
// Allocation: one buffer, grown geometrically, none per element. Thread safety: no internal
// synchronization; a heap is Send / Sync when its elements and allocator are.

import std::spec::seq as *;

/// A max-heap of T through allocator A.
pub struct BinaryHeap<T, A: Allocator = Global> {
    data: Vector<T, A>,
}

/// `T` in the reverse order: a `BinaryHeap<Reverse<T>>` pops the smallest element first.
@derive(Clone, Format, Default)
pub struct Reverse<T> {
    pub v: T,
}

extend<T: Hash> Reverse<T> as Hash {
    /// The value's.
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
    /// Equivalent values.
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
    /// The values' order reversed.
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

/// A writable borrow of a heap's top (`BinaryHeap::peek_mut`); dropping it restores the heap order.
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
    /// The elements in heap order.
    pub spec fn view(self: &BinaryHeap<T, A>) Seq<T> {
        return self.data.view();
    }

    /// An empty heap through `alloc`; no allocation until the first push.
    pub const fn new_in(alloc: A) BinaryHeap<T, A>
        ensures |r| r.view().len() == 0 && seq_heap(r.view())
    {
        return BinaryHeap::<T, A> { data: Vector::<T, A>::new_in(alloc) };
    }

    /// An empty heap with room for `cap` elements through `alloc`.
    pub fn with_capacity_in(alloc: A, cap: usize) BinaryHeap<T, A>
        panics if cap as int > Vector::<T, A>::max_len()
        ensures |r| r.view().len() == 0 && seq_heap(r.view())
    {
        return BinaryHeap::<T, A> { data: Vector::<T, A>::with_capacity_in(alloc, cap) };
    }

    /// The elements of `v` in heap order, built in place in O(n).
    pub fn from_vector(v: Vector<T, A>) BinaryHeap<T, A>
        ensures |r| r.view().len() == old(v.view()).len() && seq_perm(r.view(), old(v.view())) && seq_heap(r.view())
        panics if true
    {
        let mut data = v;
        data.as_mut_slice().heapify();
        return BinaryHeap::<T, A> { data: data };
    }

    /// Number of elements.
    pub const fn len(self: &BinaryHeap<T, A>) usize
        ensures |r| r as int == self.view().len()
    {
        return self.data.len();
    }

    /// True when the heap holds no element.
    pub const fn is_empty(self: &BinaryHeap<T, A>) bool
        ensures |r| r == (self.view().len() == 0)
    {
        return self.data.is_empty();
    }

    /// Elements the buffer holds without growing.
    pub const fn capacity(self: &BinaryHeap<T, A>) usize {
        return self.data.capacity();
    }

    /// Room for `additional` more elements.
    pub fn reserve(self: &mut BinaryHeap<T, A>, additional: usize)
        panics if self.view().len() + additional as int > Vector::<T, A>::max_len()
        ensures self.view() == old(self.view())
    {
        self.data.reserve(additional);
    }

    /// Add `value`. O(log n).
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

    /// Remove and return the largest element, or `None` when empty. O(log n).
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

    /// The largest element, or `None` when empty. O(1).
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

    /// A writable borrow of the largest element, or `None` when empty; the order is restored when the
    /// guard drops (O(log n)).
    pub const fn peek_mut(self: &mut BinaryHeap<T, A>) Option<PeekMut<T, A>> {
        if self.data.is_empty() {
            return None;
        }
        return Some(PeekMut::<T, A> { heap: self });
    }

    /// Move every element of `other` in, leaving it empty. O(m log(n + m)).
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

    /// Keep only the elements for which `keep` holds; the others are freed. O(n).
    pub fn retain<F: fn(&T) bool>(self: &mut BinaryHeap<T, A>, keep: F)
        panics if true
        ensures seq_heap(self.view())
    {
        self.data.retain(keep);
        self.data.as_mut_slice().heapify();
    }

    /// Free every element; the buffer is kept.
    pub fn clear(self: &mut BinaryHeap<T, A>)
        ensures self.view().len() == 0 && seq_heap(self.view())
    {
        self.data.clear();
    }

    /// A borrowing iterator over the elements in buffer order.
    pub const fn iter(self: &BinaryHeap<T, A>) VecIter<T>
        ensures |r| r.idx == 0 && r.stop == self.len()
    {
        return self.data.iter();
    }

    /// The elements as a slice, in heap order.
    pub const fn as_slice(self: &BinaryHeap<T, A>) []T
        ensures |r| r.view() == self.view()
    {
        return self.data.as_slice();
    }

    /// The buffer, in heap order.
    pub fn into_vector(self: BinaryHeap<T, A>) Vector<T, A>
        ensures |r| r.view() == old(self.view())
    {
        return switch self {
            BinaryHeap { data: data } => data,
        };
    }

    /// The elements in ascending order, sorted in place in O(n log n).
    pub fn into_sorted_vector(self: BinaryHeap<T, A>) Vector<T, A>
        panics if true
        ensures |r| r.view().len() == old(self.view()).len() && seq_perm(r.view(), old(self.view())) && (seq_heap(
            old(self.view()),
        ) ==> seq_sorted(r.view()))
    {
        let mut v = self.into_vector();
        v.as_mut_slice().sort_heap();
        return v;
    }
}

extend<T: Ord, A: Allocator + Default> BinaryHeap<T, A> {
    /// An empty heap; no allocation until the first push.
    pub const fn new() BinaryHeap<T, A>
        ensures |r| r.view().len() == 0 && seq_heap(r.view())
    {
        return BinaryHeap::<T, A> { data: Vector::<T, A>::new() };
    }

    /// An empty heap with room for `cap` elements.
    pub fn with_capacity(cap: usize) BinaryHeap<T, A>
        panics if cap as int > Vector::<T, A>::max_len()
        ensures |r| r.view().len() == 0 && seq_heap(r.view())
    {
        return BinaryHeap::<T, A> { data: Vector::<T, A>::with_capacity(cap) };
    }
}

extend<'a, T: Ord, A: Allocator> PeekMut<'a, T, A> {
    /// Remove the top through the guard, returning it. The guard holds only a borrow, so forgetting it
    /// leaks nothing; it skips the order restore, which `pop` already did.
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
    /// `[e0, e1, ...]` in buffer order.
    pub fn fmt(self: &BinaryHeap<T, A>) String {
        return self.data.fmt();
    }
}

extend<T: Ord, A: Allocator + Default> BinaryHeap<T, A> as Default {
    pub const fn default() BinaryHeap<T, A> {
        return BinaryHeap::<T, A>::new();
    }
}

// Build from a list of elements (cloned in, then heapified in O(n)).
extend<T: Ord + Clone, A: Allocator + Default> BinaryHeap<T, A> as From<[]T> {
    pub fn from(value: []T) BinaryHeap<T, A> {
        let mut v = Vector::<T, A>::with_capacity(value.len);
        for i in 0..value.len {
            v.push((unsafe value.ptr[i]).clone());
        }
        return BinaryHeap::<T, A>::from_vector(v);
    }
}
