// Lazy iterator adapters and eager single-pass consumers over `Iterator<T>`.
// Adapters pull values on demand in O(1) amortized work per step; consumers drain the
// iterator once, short-circuiting where specified (`any`, `all`, `find`, `eq`, `cmp`).
// Double-ended adapters that require a known remaining count panic in `next_back` if
// the source `size_hint` is not exact.

/// Lazy adapter yielding `f(x)` for each item `x` from `it`.
///
/// Implements [`Iterator`] and [`DoubleEndedIterator`] when `I` does.
pub struct MapIter<I, T, U, F> {
    /// Underlying source iterator.
    pub it: I,
    /// Mapping function applied to each item.
    pub f: F,
}

/// Returns a lazy iterator applying `f` to each item of `it`.
pub const fn map<I: Iterator<T>, T, U, F: fn(T) U>(it: I, f: F) MapIter<I, T, U, F> {
    return MapIter::<I, T, U, F> { it: it, f: f };
}

extend<I: Iterator<T>, T, U, F: fn(T) U> MapIter<I, T, U, F> as Iterator<U> {
    pub fn next(self: &mut MapIter<I, T, U, F>) Option<U> {
        return switch self.it.next() {
            Some(x) => Some(self.f(x)),
            None => Option::<U>::None,
        };
    }

    pub fn size_hint(self: &MapIter<I, T, U, F>) (usize, Option<usize>) {
        return self.it.size_hint();
    }
}

extend<I: DoubleEndedIterator<T>, T, U, F: fn(T) U> MapIter<I, T, U, F> as DoubleEndedIterator<U> {
    pub fn next_back(self: &mut MapIter<I, T, U, F>) Option<U> {
        return switch self.it.next_back() {
            Some(x) => Some(self.f(x)),
            None => Option::<U>::None,
        };
    }
}

/// Lazy adapter yielding only items of `it` for which `p(&item)` returns `true`.
///
/// Rejected items are dropped immediately. Implements [`DoubleEndedIterator`] when `I` does.
pub struct FilterIter<I, T, P> {
    /// Underlying source iterator.
    pub it: I,
    /// Predicate tested against each item by reference.
    pub p: P,
}

/// Returns a lazy iterator yielding items of `it` that satisfy `p`.
pub const fn filter<I: Iterator<T>, T, P: fn(&T) bool>(it: I, p: P) FilterIter<I, T, P> {
    return FilterIter::<I, T, P> { it: it, p: p };
}

extend<I: Iterator<T>, T, P: fn(&T) bool> FilterIter<I, T, P> as Iterator<T> {
    pub fn next(self: &mut FilterIter<I, T, P>) Option<T> {
        loop {
            switch self.it.next() {
                Some(x) => {
                    if self.p(&x) {
                        return Some(x);
                    }
                },
                None => {
                    return Option::<T>::None;
                },
            }
        }
    }

    pub fn size_hint(self: &FilterIter<I, T, P>) (usize, Option<usize>) {
        let (_, hi) = self.it.size_hint();
        return (0, hi);
    }
}

extend<I: DoubleEndedIterator<T>, T, P: fn(&T) bool> FilterIter<I, T, P> as DoubleEndedIterator<T> {
    pub fn next_back(self: &mut FilterIter<I, T, P>) Option<T> {
        loop {
            switch self.it.next_back() {
                Some(x) => {
                    if self.p(&x) {
                        return Some(x);
                    }
                },
                None => {
                    return Option::<T>::None;
                },
            }
        }
    }
}

/// Lazy adapter pairing each item from `it` with its zero-based step index.
///
/// `DoubleEndedIterator::next_back` panics if `it.size_hint()` is not exact.
pub struct EnumerateIter<I, T> {
    /// Underlying source iterator.
    pub it: I,
    /// Index assigned to the next item yielded from the front.
    pub idx: usize,
}

/// Returns a lazy iterator yielding `(index, item)` pairs starting at index `0`.
pub const fn enumerate<I: Iterator<T>, T>(it: I) EnumerateIter<I, T> {
    return EnumerateIter::<I, T> { it: it, idx: 0 };
}

extend<I: Iterator<T>, T> EnumerateIter<I, T> as Iterator<(usize, T)> {
    pub fn next(self: &mut EnumerateIter<I, T>) Option<(usize, T)> {
        switch self.it.next() {
            Some(x) => {
                let i = self.idx;
                self.idx = self.idx.wrapping_add(1);
                return Some((i, x));
            },
            None => {},
        }
        return None;
    }

    pub fn size_hint(self: &EnumerateIter<I, T>) (usize, Option<usize>) {
        return self.it.size_hint();
    }

    pub fn advance_by(self: &mut EnumerateIter<I, T>, n: usize) bool {
        if n == 0 {
            return true;
        }
        let (lo, hi) = self.it.size_hint();
        if n <= lo || hi == Option::<usize>::Some(lo) {
            if self.it.advance_by(n) {
                self.idx = self.idx.wrapping_add(n);
                return true;
            }
            if hi == Option::<usize>::Some(lo) {
                self.idx = self.idx.wrapping_add(lo);
            }
            return false;
        }
        let mut k: usize = 0;
        while k < n {
            if self.next().is_none() {
                return false;
            }
            k = k + 1;
        }
        return true;
    }
}

extend<I: DoubleEndedIterator<T>, T> EnumerateIter<I, T> as DoubleEndedIterator<(usize, T)> {
    pub fn next_back(self: &mut EnumerateIter<I, T>) Option<(usize, T)> {
        let n = exact_len(&self.it, "enumerate: next_back needs an exact size_hint");
        switch self.it.next_back() {
            Some(x) => {
                return Some((self.idx + n - 1, x));
            },
            None => {},
        }
        return None;
    }
}

/// Lazy adapter pairing items from `a` and `b` until either iterator ends.
///
/// `DoubleEndedIterator::next_back` trims the longer tail and panics if either `size_hint` is not exact.
pub struct ZipIter<A, B, TA, TB> {
    /// First source iterator.
    pub a: A,
    /// Second source iterator.
    pub b: B,
}

/// Returns a lazy iterator pairing corresponding items from `a` and `b`.
pub const fn zip<A: Iterator<TA>, B: Iterator<TB>, TA, TB>(a: A, b: B) ZipIter<A, B, TA, TB> {
    return ZipIter::<A, B, TA, TB> { a: a, b: b };
}

extend<A: Iterator<TA>, B: Iterator<TB>, TA, TB> ZipIter<A, B, TA, TB> as Iterator<(TA, TB)> {
    pub fn next(self: &mut ZipIter<A, B, TA, TB>) Option<(TA, TB)> {
        switch self.a.next() {
            Some(x) => {
                switch self.b.next() {
                    Some(y) => {
                        return Some((x, y));
                    },
                    None => {},
                }
            },
            None => {},
        }
        return None;
    }

    pub fn size_hint(self: &ZipIter<A, B, TA, TB>) (usize, Option<usize>) {
        let (alo, ahi) = self.a.size_hint();
        let (blo, bhi) = self.b.size_hint();
        let hi = switch ahi {
            Some(x) => switch bhi {
                Some(y) => Option::<usize>::Some(x.min(y)),
                None => Option::<usize>::Some(x),
            },
            None => bhi,
        };
        return (alo.min(blo), hi);
    }

    pub fn advance_by(self: &mut ZipIter<A, B, TA, TB>, n: usize) bool {
        if n == 0 {
            return true;
        }
        let (alo, ahi) = self.a.size_hint();
        let (blo, bhi) = self.b.size_hint();
        if n <= alo && n <= blo {
            return self.a.advance_by(n) && self.b.advance_by(n);
        }
        if ahi == Option::<usize>::Some(alo) && bhi == Option::<usize>::Some(blo) {
            if alo <= blo {
                let _ = self.a.advance_by(alo);
                let _ = self.b.advance_by(alo);
            } else {
                let _ = self.a.advance_by(blo + 1);
                let _ = self.b.advance_by(blo);
            }
            return false;
        }
        let mut k: usize = 0;
        while k < n {
            if self.next().is_none() {
                return false;
            }
            k = k + 1;
        }
        return true;
    }
}

extend<A: DoubleEndedIterator<TA>, B: DoubleEndedIterator<TB>, TA, TB> ZipIter<A, B, TA, TB> as DoubleEndedIterator<
    (TA, TB)
> {
    pub fn next_back(self: &mut ZipIter<A, B, TA, TB>) Option<(TA, TB)> {
        let na = exact_len(&self.a, "zip: next_back needs exact size_hints");
        let nb = exact_len(&self.b, "zip: next_back needs exact size_hints");
        if na > nb {
            advance_back(&mut self.a, na - nb);
        } else if nb > na {
            advance_back(&mut self.b, nb - na);
        }
        switch self.a.next_back() {
            Some(x) => {
                switch self.b.next_back() {
                    Some(y) => {
                        return Some((x, y));
                    },
                    None => {},
                }
            },
            None => {},
        }
        return None;
    }
}

/// Lazy adapter yielding at most `n` items from the front of the source iterator.
///
/// `DoubleEndedIterator::next_back` discards excess tail items and panics if `size_hint` is not exact.
pub struct TakeIter<I, T> {
    it: I,
    n: usize,
}

/// Returns a lazy iterator yielding at most the first `n` items of `it`.
pub const fn take<I: Iterator<T>, T>(it: I, n: usize) TakeIter<I, T> {
    return TakeIter::<I, T> { it: it, n: n };
}

extend<I: Iterator<T>, T> TakeIter<I, T> as Iterator<T> {
    pub fn next(self: &mut TakeIter<I, T>) Option<T> {
        if self.n == 0 {
            return None;
        }
        self.n = self.n - 1;
        return self.it.next();
    }

    pub fn size_hint(self: &TakeIter<I, T>) (usize, Option<usize>) {
        if self.n == 0 {
            return (0, Option::<usize>::Some(0));
        }
        let (lo, hi) = self.it.size_hint();
        let top = switch hi {
            Some(h) => h.min(self.n),
            None => self.n,
        };
        return (lo.min(self.n), Option::<usize>::Some(top));
    }

    pub fn advance_by(self: &mut TakeIter<I, T>, n: usize) bool {
        if n <= self.n {
            if self.it.advance_by(n) {
                self.n = self.n - n;
                return true;
            }
            self.n = 0;
            return false;
        }
        let k = self.n;
        self.n = 0;
        let _ = self.it.advance_by(k);
        return false;
    }
}

extend<I: DoubleEndedIterator<T>, T> TakeIter<I, T> as DoubleEndedIterator<T> {
    pub fn next_back(self: &mut TakeIter<I, T>) Option<T> {
        if self.n == 0 {
            return None;
        }
        let len = exact_len(&self.it, "take: next_back needs an exact size_hint");
        if len > self.n {
            advance_back(&mut self.it, len - self.n);
        }
        self.n = self.n - 1;
        return self.it.next_back();
    }
}

/// Lazy adapter discarding the first `n` items of the source iterator on the first pull.
///
/// `DoubleEndedIterator::next_back` panics if the source `size_hint` is not exact.
pub struct SkipIter<I, T> {
    it: I,
    n: usize,
}

/// Returns a lazy iterator that skips the first `n` items of `it`.
pub const fn skip<I: Iterator<T>, T>(it: I, n: usize) SkipIter<I, T> {
    return SkipIter::<I, T> { it: it, n: n };
}

extend<I: Iterator<T>, T> SkipIter<I, T> as Iterator<T> {
    pub fn next(self: &mut SkipIter<I, T>) Option<T> {
        if self.n > 0 {
            let k = self.n;
            self.n = 0;
            if !self.it.advance_by(k) {
                return None;
            }
        }
        return self.it.next();
    }

    pub fn size_hint(self: &SkipIter<I, T>) (usize, Option<usize>) {
        let (lo, hi) = self.it.size_hint();
        let top = switch hi {
            Some(h) => Option::<usize>::Some(h.saturating_sub(self.n)),
            None => Option::<usize>::None,
        };
        return (lo.saturating_sub(self.n), top);
    }

    pub fn advance_by(self: &mut SkipIter<I, T>, n: usize) bool {
        if n == 0 {
            return true;
        }
        let k = self.n;
        self.n = 0;
        if k == 0 {
            return self.it.advance_by(n);
        }
        if n <= usize::MAX - k {
            return self.it.advance_by(k + n);
        }
        return self.it.advance_by(k) && self.it.advance_by(n);
    }
}

extend<I: DoubleEndedIterator<T>, T> SkipIter<I, T> as DoubleEndedIterator<T> {
    pub fn next_back(self: &mut SkipIter<I, T>) Option<T> {
        if exact_len(&self.it, "skip: next_back needs an exact size_hint") > self.n {
            return self.it.next_back();
        }
        return None;
    }
}

/// Lazy adapter yielding all items from `a` followed by all items from `b`.
///
/// Implements [`DoubleEndedIterator`] when both sources do.
pub struct ChainIter<A, B, T> {
    a: A,
    b: B,
    a_done: bool,
    b_done: bool,
}

/// Returns a lazy iterator yielding `a` followed by `b`.
pub const fn chain<A: Iterator<T>, B: Iterator<T>, T>(a: A, b: B) ChainIter<A, B, T> {
    return ChainIter::<A, B, T> { a: a, b: b, a_done: false, b_done: false };
}

extend<A: Iterator<T>, B: Iterator<T>, T> ChainIter<A, B, T> as Iterator<T> {
    pub fn next(self: &mut ChainIter<A, B, T>) Option<T> {
        if !self.a_done {
            let x = self.a.next();
            if x.is_some() {
                return x;
            }
            self.a_done = true;
        }
        if !self.b_done {
            let x = self.b.next();
            if x.is_some() {
                return x;
            }
            self.b_done = true;
        }
        return None;
    }

    pub fn size_hint(self: &ChainIter<A, B, T>) (usize, Option<usize>) {
        let (alo, ahi) = hint_unless(&self.a, self.a_done);
        let (blo, bhi) = hint_unless(&self.b, self.b_done);
        return hint_sum(alo, ahi, blo, bhi);
    }
}

extend<A: DoubleEndedIterator<T>, B: DoubleEndedIterator<T>, T> ChainIter<A, B, T> as DoubleEndedIterator<T> {
    pub fn next_back(self: &mut ChainIter<A, B, T>) Option<T> {
        if !self.b_done {
            let x = self.b.next_back();
            if x.is_some() {
                return x;
            }
            self.b_done = true;
        }
        if !self.a_done {
            let x = self.a.next_back();
            if x.is_some() {
                return x;
            }
            self.a_done = true;
        }
        return None;
    }
}

/// Lazy adapter reversing the iteration direction of a [`DoubleEndedIterator`].
pub struct RevIter<I, T> {
    it: I,
}

/// Returns a lazy iterator traversing `it` from back to front.
pub const fn rev<I: DoubleEndedIterator<T>, T>(it: I) RevIter<I, T> {
    return RevIter::<I, T> { it: it };
}

extend<I: DoubleEndedIterator<T>, T> RevIter<I, T> as Iterator<T> {
    pub fn next(self: &mut RevIter<I, T>) Option<T> {
        return self.it.next_back();
    }

    pub fn size_hint(self: &RevIter<I, T>) (usize, Option<usize>) {
        return self.it.size_hint();
    }
}

extend<I: DoubleEndedIterator<T>, T> RevIter<I, T> as DoubleEndedIterator<T> {
    pub fn next_back(self: &mut RevIter<I, T>) Option<T> {
        return self.it.next();
    }
}

/// Lazy adapter mapping each source item to an inner iterator and yielding its items in order.
///
/// Implements [`DoubleEndedIterator`] when both outer and inner iterators do.
pub struct FlatMapIter<I, T, J, U, F> {
    it: I,
    f: F,
    front: Option<J>,
    back: Option<J>,
    done: bool,
}

/// Lazy adapter flattening one level of nested iterators.
pub type FlattenIter<I, J, U> = FlatMapIter<I, J, J, U, fn(J) J>;

/// Returns a lazy iterator that maps each item of `it` with `f` and yields the resulting inner items.
pub const fn flat_map<I: Iterator<T>, T, J: Iterator<U>, U, F: fn(T) J>(it: I, f: F) FlatMapIter<I, T, J, U, F> {
    return FlatMapIter::<I, T, J, U, F> {
        it: it,
        f: f,
        front: Option::<J>::none(),
        back: Option::<J>::none(),
        done: false,
    };
}

/// Returns a lazy iterator flattening one level of nested iterators from `it`.
pub const fn flatten<I: Iterator<J>, J: Iterator<U>, U>(it: I) FlattenIter<I, J, U> {
    return FlatMapIter::<I, J, J, U, fn(J) J> {
        it: it,
        f: flatten_identity::<J>,
        front: Option::<J>::none(),
        back: Option::<J>::none(),
        done: false,
    };
}

extend<I: Iterator<T>, T, J: Iterator<U>, U, F: fn(T) J> FlatMapIter<I, T, J, U, F> as Iterator<U> {
    pub fn next(self: &mut FlatMapIter<I, T, J, U, F>) Option<U> {
        loop {
            let x = inner_next(&mut self.front);
            if x.is_some() {
                return x;
            }
            if self.done {
                return inner_next(&mut self.back);
            }
            switch self.it.next() {
                Some(t) => {
                    self.front = Some(self.f(t));
                },
                None => {
                    self.done = true;
                },
            }
        }
    }

    pub fn size_hint(self: &FlatMapIter<I, T, J, U, F>) (usize, Option<usize>) {
        let (flo, fhi) = inner_hint(&self.front);
        let (blo, bhi) = inner_hint(&self.back);
        let (lo, hi) = hint_sum(flo, fhi, blo, bhi);
        if self.done {
            return (lo, hi);
        }
        let (slo, shi) = self.it.size_hint();
        if slo == 0 && shi == Option::<usize>::Some(0) {
            return (lo, hi);
        }
        return (lo, Option::<usize>::None);
    }
}

extend<I: DoubleEndedIterator<T>, T, J: DoubleEndedIterator<U>, U, F: fn(T) J> FlatMapIter<I, T, J, U, F> as DoubleEndedIterator<
    U
> {
    pub fn next_back(self: &mut FlatMapIter<I, T, J, U, F>) Option<U> {
        loop {
            let x = inner_next_back(&mut self.back);
            if x.is_some() {
                return x;
            }
            if self.done {
                return inner_next_back(&mut self.front);
            }
            switch self.it.next_back() {
                Some(t) => {
                    self.back = Some(self.f(t));
                },
                None => {
                    self.done = true;
                },
            }
        }
    }
}

/// Lazy adapter yielding items while `p(&item)` is `true`, then stopping permanently.
pub struct TakeWhileIter<I, T, P> {
    it: I,
    p: P,
    done: bool,
}

/// Returns a lazy iterator yielding items from `it` while `p` returns `true`.
pub const fn take_while<I: Iterator<T>, T, P: fn(&T) bool>(it: I, p: P) TakeWhileIter<I, T, P> {
    return TakeWhileIter::<I, T, P> { it: it, p: p, done: false };
}

extend<I: Iterator<T>, T, P: fn(&T) bool> TakeWhileIter<I, T, P> as Iterator<T> {
    pub fn next(self: &mut TakeWhileIter<I, T, P>) Option<T> {
        if self.done {
            return None;
        }
        switch self.it.next() {
            Some(x) => {
                if self.p(&x) {
                    return Some(x);
                }
                self.done = true;
            },
            None => {},
        }
        return None;
    }

    pub fn size_hint(self: &TakeWhileIter<I, T, P>) (usize, Option<usize>) {
        if self.done {
            return (0, Option::<usize>::Some(0));
        }
        let (_, hi) = self.it.size_hint();
        return (0, hi);
    }
}

/// Lazy adapter discarding leading items while `p(&item)` is `true`, then yielding the rest.
pub struct SkipWhileIter<I, T, P> {
    it: I,
    p: P,
    done: bool,
}

/// Returns a lazy iterator skipping leading items of `it` while `p` returns `true`.
pub const fn skip_while<I: Iterator<T>, T, P: fn(&T) bool>(it: I, p: P) SkipWhileIter<I, T, P> {
    return SkipWhileIter::<I, T, P> { it: it, p: p, done: false };
}

extend<I: Iterator<T>, T, P: fn(&T) bool> SkipWhileIter<I, T, P> as Iterator<T> {
    pub fn next(self: &mut SkipWhileIter<I, T, P>) Option<T> {
        if self.done {
            return self.it.next();
        }
        loop {
            switch self.it.next() {
                Some(x) => {
                    if !self.p(&x) {
                        self.done = true;
                        return Some(x);
                    }
                },
                None => {
                    return Option::<T>::None;
                },
            }
        }
    }

    pub fn size_hint(self: &SkipWhileIter<I, T, P>) (usize, Option<usize>) {
        if self.done {
            return self.it.size_hint();
        }
        let (_, hi) = self.it.size_hint();
        return (0, hi);
    }
}

/// Lazy adapter transforming items with `f` until `f` returns `None`.
pub struct MapWhileIter<I, T, U, F> {
    it: I,
    f: F,
}

/// Returns a lazy iterator yielding unwrapped results of `f` until `f` returns `None`.
pub const fn map_while<I: Iterator<T>, T, U, F: fn(T) Option<U>>(it: I, f: F) MapWhileIter<I, T, U, F> {
    return MapWhileIter::<I, T, U, F> { it: it, f: f };
}

extend<I: Iterator<T>, T, U, F: fn(T) Option<U>> MapWhileIter<I, T, U, F> as Iterator<U> {
    pub fn next(self: &mut MapWhileIter<I, T, U, F>) Option<U> {
        return switch self.it.next() {
            Some(x) => self.f(x),
            None => Option::<U>::None,
        };
    }

    pub fn size_hint(self: &MapWhileIter<I, T, U, F>) (usize, Option<usize>) {
        let (_, hi) = self.it.size_hint();
        return (0, hi);
    }
}

/// Lazy adapter yielding every `step`-th item starting with the first.
///
/// `DoubleEndedIterator::next_back` panics if the source `size_hint` is not exact.
pub struct StepByIter<I, T> {
    it: I,
    gap: usize,
    first: bool,
}

/// Returns a lazy iterator yielding every `step`-th item of `it`, starting at the first.
///
/// Panics: if `step == 0`.
pub const fn step_by<I: Iterator<T>, T>(it: I, step: usize) StepByIter<I, T> {
    if step == 0 {
        panic("step_by: step is 0");
    }
    return StepByIter::<I, T> { it: it, gap: step - 1, first: true };
}

extend<I: Iterator<T>, T> StepByIter<I, T> {
    const fn results(self: &StepByIter<I, T>, n: usize) usize {
        if !self.first {
            return n / (self.gap + 1);
        }
        if n == 0 {
            return 0;
        }
        return 1 + (n - 1) / (self.gap + 1);
    }
}

extend<I: Iterator<T>, T> StepByIter<I, T> as Iterator<T> {
    pub fn next(self: &mut StepByIter<I, T>) Option<T> {
        if !self.first && !self.it.advance_by(self.gap) {
            return None;
        }
        self.first = false;
        return self.it.next();
    }

    pub fn size_hint(self: &StepByIter<I, T>) (usize, Option<usize>) {
        let (lo, hi) = self.it.size_hint();
        let top = switch hi {
            Some(h) => Option::<usize>::Some(self.results(h)),
            None => Option::<usize>::None,
        };
        return (self.results(lo), top);
    }
}

extend<I: DoubleEndedIterator<T>, T> StepByIter<I, T> as DoubleEndedIterator<T> {
    pub fn next_back(self: &mut StepByIter<I, T>) Option<T> {
        let n = exact_len(&self.it, "step_by: next_back needs an exact size_hint");
        let rem = n % (self.gap + 1);
        let mut past = rem;
        if self.first {
            past = if rem == 0 {
                self.gap
            } else {
                rem - 1
            };
        }
        if !advance_back(&mut self.it, past) {
            return None;
        }
        return self.it.next_back();
    }
}

/// Lazy adapter buffering one lookahead item for [`PeekableIter::peek`] and [`PeekableIter::next_if`].
pub struct PeekableIter<I, T> {
    it: I,
    peeked: Option<Option<T>>,
}

/// Wraps `it` in a one-element lookahead adapter.
pub const fn peekable<I: Iterator<T>, T>(it: I) PeekableIter<I, T> {
    return PeekableIter::<I, T> { it: it, peeked: Option::<Option<T>>::none() };
}

extend<I: Iterator<T>, T> PeekableIter<I, T> {
    /// Borrows the next item without advancing past it, or returns `None` if exhausted.
    pub fn peek(self: &mut PeekableIter<I, T>) Option<&T> {
        if self.peeked.is_none() {
            self.peeked = Some(self.it.next());
        }
        return switch &self.peeked {
            Some(Some(v)) => Some(v),
            _ => None,
        };
    }

    /// Consumes and returns the next item only if `p` returns `true`; otherwise keeps it buffered.
    pub fn next_if<P: fn(&T) bool>(self: &mut PeekableIter<I, T>, p: P) Option<T> {
        let hit = switch self.peek() {
            Some(v) => p(v),
            None => false,
        };
        if hit {
            return self.next();
        }
        return None;
    }
}

extend<I: Iterator<T>, T> PeekableIter<I, T> as Iterator<T> {
    pub fn next(self: &mut PeekableIter<I, T>) Option<T> {
        return switch self.peeked.take() {
            Some(v) => v,
            None => self.it.next(),
        };
    }

    pub fn size_hint(self: &PeekableIter<I, T>) (usize, Option<usize>) {
        let held: usize = switch &self.peeked {
            Some(Some(_)) => 1,
            Some(None) => {
                return (0, Option::<usize>::Some(0));
            },
            None => 0,
        };
        let (lo, hi) = self.it.size_hint();
        let top = switch hi {
            Some(h) => h.checked_add(held),
            None => Option::<usize>::None,
        };
        return (lo.saturating_add(held), top);
    }
}

extend<I: DoubleEndedIterator<T>, T> PeekableIter<I, T> as DoubleEndedIterator<T> {
    pub fn next_back(self: &mut PeekableIter<I, T>) Option<T> {
        switch &self.peeked {
            Some(Some(_)) => {},
            Some(None) => {
                return Option::<T>::None;
            },
            None => {
                return self.it.next_back();
            },
        }
        let x = self.it.next_back();
        if x.is_some() {
            return x;
        }
        return switch self.peeked.replace(Option::<T>::None) {
            Some(v) => v,
            None => Option::<T>::None,
        };
    }
}

/// Lazy adapter invoking `f(&item)` as a side effect on each yielded item.
pub struct InspectIter<I, T, F> {
    it: I,
    f: F,
}

/// Returns a lazy iterator calling `f(&item)` before yielding each item of `it`.
pub const fn inspect<I: Iterator<T>, T, F: fn(&T) void>(it: I, f: F) InspectIter<I, T, F> {
    return InspectIter::<I, T, F> { it: it, f: f };
}

extend<I: Iterator<T>, T, F: fn(&T) void> InspectIter<I, T, F> as Iterator<T> {
    pub fn next(self: &mut InspectIter<I, T, F>) Option<T> {
        let x = self.it.next();
        switch &x {
            Some(v) => self.f(v),
            None => {},
        }
        return x;
    }

    pub fn size_hint(self: &InspectIter<I, T, F>) (usize, Option<usize>) {
        return self.it.size_hint();
    }
}

extend<I: DoubleEndedIterator<T>, T, F: fn(&T) void> InspectIter<I, T, F> as DoubleEndedIterator<T> {
    pub fn next_back(self: &mut InspectIter<I, T, F>) Option<T> {
        let x = self.it.next_back();
        switch &x {
            Some(v) => self.f(v),
            None => {},
        }
        return x;
    }
}

/// Lazy adapter guaranteed to return `None` permanently after the first `None` from either end.
pub struct FuseIter<I, T> {
    it: I,
    done: bool,
}

/// Wraps `it` so that once it yields `None`, all subsequent calls return `None`.
pub const fn fuse<I: Iterator<T>, T>(it: I) FuseIter<I, T> {
    return FuseIter::<I, T> { it: it, done: false };
}

extend<I: Iterator<T>, T> FuseIter<I, T> as Iterator<T> {
    pub fn next(self: &mut FuseIter<I, T>) Option<T> {
        if self.done {
            return None;
        }
        let x = self.it.next();
        if x.is_none() {
            self.done = true;
        }
        return x;
    }

    pub fn size_hint(self: &FuseIter<I, T>) (usize, Option<usize>) {
        return hint_unless(&self.it, self.done);
    }
}

extend<I: DoubleEndedIterator<T>, T> FuseIter<I, T> as DoubleEndedIterator<T> {
    pub fn next_back(self: &mut FuseIter<I, T>) Option<T> {
        if self.done {
            return None;
        }
        let x = self.it.next_back();
        if x.is_none() {
            self.done = true;
        }
        return x;
    }
}

/// Lazy adapter repeating a `Copy` iterator endlessly from the start whenever it ends.
pub struct CycleIter<I, T> {
    orig: I,
    cur: I,
}

/// Returns an endless iterator repeating `it` from the beginning; yields nothing if `it` is empty.
pub const fn cycle<I: Iterator<T> + Copy, T>(it: I) CycleIter<I, T> {
    return CycleIter::<I, T> { orig: it, cur: it };
}

extend<I: Iterator<T> + Copy, T> CycleIter<I, T> as Iterator<T> {
    pub fn next(self: &mut CycleIter<I, T>) Option<T> {
        let x = self.cur.next();
        if x.is_some() {
            return x;
        }
        self.cur = self.orig;
        return self.cur.next();
    }

    pub fn size_hint(self: &CycleIter<I, T>) (usize, Option<usize>) {
        let (lo, hi) = self.orig.size_hint();
        if lo > 0 {
            return (usize::MAX, Option::<usize>::None);
        }
        if hi == Option::<usize>::Some(0) {
            return (0, hi);
        }
        return (0, Option::<usize>::None);
    }
}

/// Lazy adapter threading mutable state through `f(&mut state, item)` until `f` returns `None`.
pub struct ScanIter<I, T, S, U, F> {
    it: I,
    state: S,
    f: F,
}

/// Returns a lazy stateful transform over `it` initialized with `init`.
pub const fn scan<I: Iterator<T>, T, S, U, F: fn(&mut S, T) Option<U>>(it: I, init: S, f: F) ScanIter<I, T, S, U, F> {
    return ScanIter::<I, T, S, U, F> { it: it, state: init, f: f };
}

extend<I: Iterator<T>, T, S, U, F: fn(&mut S, T) Option<U>> ScanIter<I, T, S, U, F> as Iterator<U> {
    pub fn next(self: &mut ScanIter<I, T, S, U, F>) Option<U> {
        return switch self.it.next() {
            Some(x) => self.f(&mut self.state, x),
            None => Option::<U>::None,
        };
    }

    pub fn size_hint(self: &ScanIter<I, T, S, U, F>) (usize, Option<usize>) {
        let (_, hi) = self.it.size_hint();
        return (0, hi);
    }
}

/// Lazy adapter copying each `&T` item yielded by the source iterator.
pub struct CopiedIter<I, T> {
    it: I,
}

/// Returns a lazy iterator copying every borrowed item of `it`.
pub const fn copied<'a, I: Iterator<&'a T>, T: Copy>(it: I) CopiedIter<I, T> {
    return CopiedIter::<I, T> { it: it };
}

extend<'a, I: Iterator<&'a T>, T: Copy> CopiedIter<I, T> as Iterator<T> {
    pub fn next(self: &mut CopiedIter<I, T>) Option<T> {
        return switch self.it.next() {
            Some(r) => Some(*r),
            None => Option::<T>::None,
        };
    }

    pub fn size_hint(self: &CopiedIter<I, T>) (usize, Option<usize>) {
        return self.it.size_hint();
    }

    pub fn advance_by(self: &mut CopiedIter<I, T>, n: usize) bool {
        return self.it.advance_by(n);
    }
}

extend<'a, I: DoubleEndedIterator<&'a T>, T: Copy> CopiedIter<I, T> as DoubleEndedIterator<T> {
    pub fn next_back(self: &mut CopiedIter<I, T>) Option<T> {
        return switch self.it.next_back() {
            Some(r) => Some(*r),
            None => Option::<T>::None,
        };
    }
}

/// Lazy adapter cloning each `&T` item yielded by the source iterator.
pub struct ClonedIter<I, T> {
    it: I,
}

/// Returns a lazy iterator cloning every borrowed item of `it`.
pub const fn cloned<'a, I: Iterator<&'a T>, T: Clone>(it: I) ClonedIter<I, T> {
    return ClonedIter::<I, T> { it: it };
}

extend<'a, I: Iterator<&'a T>, T: Clone> ClonedIter<I, T> as Iterator<T> {
    pub fn next(self: &mut ClonedIter<I, T>) Option<T> {
        return switch self.it.next() {
            Some(r) => Some(r.clone()),
            None => Option::<T>::None,
        };
    }

    pub fn size_hint(self: &ClonedIter<I, T>) (usize, Option<usize>) {
        return self.it.size_hint();
    }

    pub fn advance_by(self: &mut ClonedIter<I, T>, n: usize) bool {
        return self.it.advance_by(n);
    }
}

extend<'a, I: DoubleEndedIterator<&'a T>, T: Clone> ClonedIter<I, T> as DoubleEndedIterator<T> {
    pub fn next_back(self: &mut ClonedIter<I, T>) Option<T> {
        return switch self.it.next_back() {
            Some(r) => Some(r.clone()),
            None => Option::<T>::None,
        };
    }
}

/// Reduces all items of `it` left-to-right into a single accumulator starting from `init`.
pub fn fold<I: Iterator<T>, T, A, F: fn(A, T) A>(it: I, init: A, f: F) A {
    let mut i = it;
    let mut acc = init;
    loop {
        switch i.next() {
            Some(x) => {
                acc = f(acc, x);
            },
            _ => {
                break;
            },
        }
    }
    return acc;
}

/// Reduces `it` left-to-right using the first item as the initial accumulator, or returns `None` if empty.
pub fn reduce<I: Iterator<T>, T, F: fn(T, T) T>(it: I, f: F) Option<T> {
    let mut i = it;
    let first = i.next();
    if first.is_none() {
        return first;
    }
    let mut acc = first.unwrap();
    loop {
        switch i.next() {
            Some(x) => {
                acc = f(acc, x);
            },
            None => {
                break;
            },
        }
    }
    return Some(acc);
}

/// Drains `it` and calls `f` on every item in order.
pub fn for_each<I: Iterator<T>, T, F: fn(T) void>(it: I, f: F) {
    let mut i = it;
    loop {
        switch i.next() {
            Some(x) => {
                f(x);
            },
            _ => {
                break;
            },
        }
    }
}

/// Drains `it` and returns the number of items yielded.
pub fn count<I: Iterator<T>, T>(it: I) usize {
    let mut i = it;
    let mut n: usize = 0;
    loop {
        switch i.next() {
            Some(_) => {
                n = n + 1;
            },
            _ => {
                break;
            },
        }
    }
    return n;
}

/// Drains `it` into a new [`Vector`] in the default [`Global`] allocator.
///
/// Pre-reserves the lower bound reported by `it.size_hint()`.
pub fn collect<I: Iterator<T>, T>(it: I) Vector<T> {
    return collect_in(it, Global {});
}

/// Drains `it` into a new [`Vector`] backed by `alloc`.
///
/// Pre-reserves the lower bound reported by `it.size_hint()`.
pub fn collect_in<I: Iterator<T>, T, A: Allocator>(it: I, alloc: A) Vector<T, A> {
    let mut i = it;
    let (lo, _) = i.size_hint();
    let mut v = Vector::<T, A>::with_capacity_in(alloc, lo);
    loop {
        switch i.next() {
            Some(x) => {
                v.push(x);
            },
            None => {
                break;
            },
        }
    }
    return v;
}

/// Collects `Ok` values from `it` into a [`Vector`], stopping at and returning the first `Err`.
pub fn try_collect<I: Iterator<Result<T, E>>, T, E>(it: I) Result<Vector<T>, E> {
    let mut i = it;
    let (lo, _) = i.size_hint();
    let mut v = Vector::<T>::with_capacity(lo);
    loop {
        switch i.next() {
            Some(Ok(x)) => {
                v.push(x);
            },
            Some(Err(e)) => {
                return Err(e);
            },
            None => {
                break;
            },
        }
    }
    return Ok(v);
}

/// Collects `Some` values from `it` into a [`Vector`], stopping at and returning `None` on the first `None`.
pub fn try_collect_option<I: Iterator<Option<T>>, T>(it: I) Option<Vector<T>> {
    let mut i = it;
    let (lo, _) = i.size_hint();
    let mut v = Vector::<T>::with_capacity(lo);
    loop {
        switch i.next() {
            Some(Some(x)) => {
                v.push(x);
            },
            Some(None) => {
                return Option::<Vector<T>>::None;
            },
            None => {
                break;
            },
        }
    }
    return Some(v);
}

/// Splits `it` into `(matching, non_matching)` vectors according to predicate `p`.
pub fn partition<I: Iterator<T>, T, P: fn(&T) bool>(it: I, p: P) (Vector<T>, Vector<T>) {
    let mut i = it;
    let mut yes = Vector::<T>::new();
    let mut no = Vector::<T>::new();
    loop {
        switch i.next() {
            Some(x) => {
                if p(&x) {
                    yes.push(x);
                } else {
                    no.push(x);
                }
            },
            None => {
                break;
            },
        }
    }
    return (yes, no);
}

/// Splits an iterator of `(A, B)` pairs into two vectors.
pub fn unzip<I: Iterator<(A, B)>, A, B>(it: I) (Vector<A>, Vector<B>) {
    let mut i = it;
    let (lo, _) = i.size_hint();
    let mut va = Vector::<A>::with_capacity(lo);
    let mut vb = Vector::<B>::with_capacity(lo);
    loop {
        switch i.next() {
            Some((a, b)) => {
                va.push(a);
                vb.push(b);
            },
            None => {
                break;
            },
        }
    }
    return (va, vb);
}

/// Returns `true` if any item of `it` satisfies `p`, stopping at the first match.
pub fn any<I: Iterator<T>, T, P: fn(&T) bool>(it: I, p: P) bool {
    let mut i = it;
    loop {
        switch i.next() {
            Some(x) => {
                if p(&x) {
                    return true;
                }
            },
            None => {
                return false;
            },
        }
    }
}

/// Returns `true` if every item of `it` satisfies `p` (or `it` is empty), stopping at the first mismatch.
pub fn all<I: Iterator<T>, T, P: fn(&T) bool>(it: I, p: P) bool {
    let mut i = it;
    loop {
        switch i.next() {
            Some(x) => {
                if !p(&x) {
                    return false;
                }
            },
            None => {
                return true;
            },
        }
    }
}

/// Returns the first item of `it` satisfying `p`, or `None` if none matches.
pub fn find<I: Iterator<T>, T, P: fn(&T) bool>(it: I, p: P) Option<T> {
    let mut i = it;
    loop {
        switch i.next() {
            Some(x) => {
                if p(&x) {
                    return Some(x);
                }
            },
            None => {
                return Option::<T>::None;
            },
        }
    }
}

/// Returns the first non-`None` result of `f` over `it`, or `None` if all return `None`.
pub fn find_map<I: Iterator<T>, T, U, F: fn(T) Option<U>>(it: I, f: F) Option<U> {
    let mut i = it;
    loop {
        switch i.next() {
            Some(x) => {
                let r = f(x);
                if r.is_some() {
                    return r;
                }
            },
            None => {
                return Option::<U>::None;
            },
        }
    }
}

/// Returns the zero-based index of the first item of `it` satisfying `p`, or `None`.
pub fn position<I: Iterator<T>, T, P: fn(&T) bool>(it: I, p: P) Option<usize> {
    let mut i = it;
    let mut k: usize = 0;
    loop {
        switch i.next() {
            Some(x) => {
                if p(&x) {
                    return Some(k);
                }
            },
            None => {
                return Option::<usize>::None;
            },
        }
        k = k + 1;
    }
}

/// Returns the item at zero-based index `n`, discarding preceding items, or `None` if `it` ends earlier.
pub fn nth<I: Iterator<T>, T>(it: I, n: usize) Option<T> {
    let mut i = it;
    if !i.advance_by(n) {
        return None;
    }
    return i.next();
}

/// Drains `it` and returns its final item, or `None` if empty.
pub fn last<I: Iterator<T>, T>(it: I) Option<T> {
    let mut i = it;
    let mut l = Option::<T>::None;
    loop {
        switch i.next() {
            Some(x) => {
                l = Some(x);
            },
            None => {
                return l;
            },
        }
    }
}

/// Returns the minimum item of `it`, or `None` if empty.
///
/// Returns the first minimum when multiple items compare equal.
pub fn min<I: Iterator<T>, T: Ord>(it: I) Option<T> {
    let mut i = it;
    let first = i.next();
    if first.is_none() {
        return first;
    }
    let mut best = first.unwrap();
    loop {
        switch i.next() {
            Some(x) => {
                if x < best {
                    best = x;
                }
            },
            None => {
                return Some(best);
            },
        }
    }
}

/// Returns the maximum item of `it`, or `None` if empty.
///
/// Returns the last maximum when multiple items compare equal.
pub fn max<I: Iterator<T>, T: Ord>(it: I) Option<T> {
    let mut i = it;
    let first = i.next();
    if first.is_none() {
        return first;
    }
    let mut best = first.unwrap();
    loop {
        switch i.next() {
            Some(x) => {
                if x >= best {
                    best = x;
                }
            },
            None => {
                return Some(best);
            },
        }
    }
}

/// Returns the minimum item of `it` under comparator `cmp`, or `None` if empty.
///
/// Returns the first minimum on ties.
pub fn min_by<I: Iterator<T>, T, C: fn(&T, &T) i32>(it: I, cmp: C) Option<T> {
    let mut i = it;
    let first = i.next();
    if first.is_none() {
        return first;
    }
    let mut best = first.unwrap();
    loop {
        switch i.next() {
            Some(x) => {
                if cmp(&x, &best) < 0 {
                    best = x;
                }
            },
            None => {
                return Some(best);
            },
        }
    }
}

/// Returns the maximum item of `it` under comparator `cmp`, or `None` if empty.
///
/// Returns the last maximum on ties.
pub fn max_by<I: Iterator<T>, T, C: fn(&T, &T) i32>(it: I, cmp: C) Option<T> {
    let mut i = it;
    let first = i.next();
    if first.is_none() {
        return first;
    }
    let mut best = first.unwrap();
    loop {
        switch i.next() {
            Some(x) => {
                if cmp(&x, &best) >= 0 {
                    best = x;
                }
            },
            None => {
                return Some(best);
            },
        }
    }
}

/// Returns the item of `it` with the smallest key computed by `key`, or `None` if empty.
///
/// Returns the first minimum on ties.
pub fn min_by_key<I: Iterator<T>, T, K: Ord, F: fn(&T) K>(it: I, key: F) Option<T> {
    let mut i = it;
    let first = i.next();
    if first.is_none() {
        return first;
    }
    let mut best = first.unwrap();
    let mut best_key = key(&best);
    loop {
        switch i.next() {
            Some(x) => {
                let k = key(&x);
                if k < best_key {
                    best_key = k;
                    best = x;
                }
            },
            None => {
                return Some(best);
            },
        }
    }
}

/// Returns the item of `it` with the largest key computed by `key`, or `None` if empty.
///
/// Returns the last maximum on ties.
pub fn max_by_key<I: Iterator<T>, T, K: Ord, F: fn(&T) K>(it: I, key: F) Option<T> {
    let mut i = it;
    let first = i.next();
    if first.is_none() {
        return first;
    }
    let mut best = first.unwrap();
    let mut best_key = key(&best);
    loop {
        switch i.next() {
            Some(x) => {
                let k = key(&x);
                if k >= best_key {
                    best_key = k;
                    best = x;
                }
            },
            None => {
                return Some(best);
            },
        }
    }
}

/// Returns `true` if `a` and `b` yield equal items in the same order and end together.
pub fn eq<A: Iterator<T>, B: Iterator<T>, T: Eq>(a: A, b: B) bool {
    let mut x = a;
    let mut y = b;
    let (lo_x, hi_x) = x.size_hint();
    let (lo_y, hi_y) = y.size_hint();
    if hi_x == Option::<usize>::Some(lo_x) && hi_y == Option::<usize>::Some(lo_y) && lo_x != lo_y {
        return false;
    }
    loop {
        switch x.next() {
            Some(p) => {
                switch y.next() {
                    Some(q) => {
                        if p != q {
                            return false;
                        }
                    },
                    None => {
                        return false;
                    },
                }
            },
            None => {
                return y.next().is_none();
            },
        }
    }
}

/// Lexicographically compares `a` and `b`, returning negative, `0`, or positive.
pub fn cmp<A: Iterator<T>, B: Iterator<T>, T: Ord>(a: A, b: B) i32 {
    let mut x = a;
    let mut y = b;
    loop {
        switch x.next() {
            Some(p) => {
                switch y.next() {
                    Some(q) => {
                        let c = p.cmp(&q);
                        if c != 0 {
                            return c;
                        }
                    },
                    None => {
                        return 1;
                    },
                }
            },
            None => {
                if y.next().is_none() {
                    return 0;
                }
                return -1;
            },
        }
    }
}

/// Returns `true` if `it` is non-decreasing under `Ord`, stopping at the first descent.
pub fn is_sorted<I: Iterator<T>, T: Ord>(it: I) bool {
    let mut i = it;
    let first = i.next();
    if first.is_none() {
        return true;
    }
    let mut prev = first.unwrap();
    loop {
        switch i.next() {
            Some(x) => {
                if x < prev {
                    return false;
                }
                prev = x;
            },
            None => {
                return true;
            },
        }
    }
}

fn exact_len<I: Iterator<T>, T>(it: &I, msg: str) usize {
    let (lo, hi) = it.size_hint();
    if hi != Option::<usize>::Some(lo) {
        panic(msg);
    }
    return lo;
}

fn advance_back<I: DoubleEndedIterator<T>, T>(it: &mut I, n: usize) bool {
    let mut k: usize = 0;
    while k < n {
        if it.next_back().is_none() {
            return false;
        }
        k = k + 1;
    }
    return true;
}

fn hint_unless<I: Iterator<T>, T>(it: &I, done: bool) (usize, Option<usize>) {
    if done {
        return (0, Option::<usize>::Some(0));
    }
    return it.size_hint();
}

const fn hint_sum(alo: usize, ahi: Option<usize>, blo: usize, bhi: Option<usize>) (usize, Option<usize>) {
    let hi = switch ahi {
        Some(x) => switch bhi {
            Some(y) => x.checked_add(y),
            None => Option::<usize>::None,
        },
        None => Option::<usize>::None,
    };
    return (alo.saturating_add(blo), hi);
}

fn inner_next<J: Iterator<U>, U>(slot: &mut Option<J>) Option<U> {
    let x = switch slot {
        Some(inner) => inner.next(),
        None => Option::<U>::None,
    };
    if x.is_none() {
        *slot = None;
    }
    return x;
}

fn inner_next_back<J: DoubleEndedIterator<U>, U>(slot: &mut Option<J>) Option<U> {
    let x = switch slot {
        Some(inner) => inner.next_back(),
        None => Option::<U>::None,
    };
    if x.is_none() {
        *slot = None;
    }
    return x;
}

fn inner_hint<J: Iterator<U>, U>(slot: &Option<J>) (usize, Option<usize>) {
    switch slot {
        Some(inner) => {
            return inner.size_hint();
        },
        None => {
            return (0, Option::<usize>::Some(0));
        },
    }
}

const fn flatten_identity<J>(x: J) J {
    return x;
}
