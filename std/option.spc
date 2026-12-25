// Optional value enum `Option<T>` (`Some(T)` or `None`) and its borrowing iterator `OptionIter`.
// Value-extracting combinators consume `self` and free discarded payloads; query methods borrow `&self`.
// Implements `Default` (`None`), conditional `Free`, `Clone`, `Eq`, `Ord` (`None` before `Some`),
// `Hash`, and `Format`; all operations are O(1) beyond user closures and payload methods.
import std::spec::seq as *;

/// Optional value representing either presence ([`Some`]) or absence ([`None`]).
///
/// ```superc
/// let x = Option::<i32>::some(20).map(|v: i32| v + 22);
/// assert_eq(x.unwrap(), 42);
/// let y = Option::<i32>::none();
/// assert_eq(y.unwrap_or(7), 7);
/// ```
pub enum Option<T> {
    Some(T), /// present value
    None, /// absent value
}

/// Exact-size, double-ended borrowing iterator over zero or one value (from [`Option::iter`] and [`Result::iter`]).
pub struct OptionIter<'a, T> {
    pub(package) item: Option<&'a T>,
}

extend<T> Option<T> {
    /// Construct a [`Some`] containing `value`.
    pub const fn some(value: T) Option<T> {
        return Some(value);
    }

    /// Construct a [`None`] value.
    pub const fn none() Option<T> {
        return None;
    }

    /// Return true if `self` is [`Some`].
    pub const fn is_some(self: &Option<T>) bool
        ensures |r| r == (switch self {
            Some(_) => true,
            None => false,
        })
    {
        return switch self {
            Some(_) => true,
            None => false,
        };
    }

    /// Return true if `self` is [`None`].
    pub const fn is_none(self: &Option<T>) bool
        ensures |r| r == (switch self {
            Some(_) => false,
            None => true,
        })
    {
        return switch self {
            Some(_) => false,
            None => true,
        };
    }

    /// Return the contained value.
    ///
    /// Panics: `self` is [`None`].
    /// Ownership: consumes `self`.
    pub const fn unwrap(self: Option<T>) T {
        return switch self {
            Some(v) => v,
            None => panic("Option::unwrap on None"),
        };
    }

    /// Return the contained value, or panic with `msg` if [`None`].
    ///
    /// Panics: `self` is [`None`].
    /// Ownership: consumes `self`.
    pub const fn expect(self: Option<T>, msg: str) T {
        return switch self {
            Some(v) => v,
            None => panic(msg),
        };
    }

    /// Return the contained value, or `default` when [`None`].
    ///
    /// Ownership: consumes `self` and frees the unused alternative.
    pub const fn unwrap_or(self: Option<T>, default: T) T {
        return switch self {
            Some(v) => v,
            None => default,
        };
    }

    /// Return the contained value, or compute a fallback via `f()` when [`None`].
    ///
    /// Ownership: consumes `self`.
    pub const fn unwrap_or_else(self: Option<T>, f: fn() T) T {
        return switch self {
            Some(v) => v,
            None => f(),
        };
    }

    /// Replace the stored option with `Some(value)` and return the previous [`Option`].
    pub const fn replace(self: &mut Option<T>, value: T) Option<T> {
        return replace(self, Option::<T>::Some(value));
    }

    /// Take the value out of `self`, leaving [`None`] behind, and return the previous [`Option`].
    pub const fn take(self: &mut Option<T>) Option<T> {
        return replace(self, Option::<T>::None);
    }

    /// Transform the contained value with `f`, leaving [`None`] unchanged.
    ///
    /// Ownership: consumes `self`.
    pub const fn map<U, F: fn(T) U>(self: Option<T>, f: F) Option<U> {
        return switch self {
            Some(v) => Some(f(v)),
            None => Option::<U>::None,
        };
    }

    /// Apply `f` to the contained value, or return `default` when [`None`].
    ///
    /// Ownership: consumes `self` and frees an unused `default`.
    pub const fn map_or<U, F: fn(T) U>(self: Option<T>, default: U, f: F) U {
        return switch self {
            Some(v) => f(v),
            None => default,
        };
    }

    /// Chain a fallible step `f` on the contained value, returning [`None`] if empty.
    ///
    /// Ownership: consumes `self`.
    pub const fn and_then<U, F: fn(T) Option<U>>(self: Option<T>, f: F) Option<U> {
        return switch self {
            Some(v) => f(v),
            None => Option::<U>::None,
        };
    }

    /// Keep `self` if [`Some`] and `pred` returns true for a borrow of its value; otherwise return [`None`].
    ///
    /// Ownership: consumes `self` and frees a rejected payload.
    pub const fn filter<F: fn(&T) bool>(self: Option<T>, pred: F) Option<T> {
        let keep = switch &self {
            Some(v) => pred(v),
            None => false,
        };
        if keep {
            return self;
        }
        return None;
    }

    /// Return `self` if [`Some`], otherwise `other`.
    ///
    /// Ownership: consumes both arguments and frees the unused alternative.
    pub const fn or(self: Option<T>, other: Option<T>) Option<T> {
        return switch self {
            Some(v) => Some(v),
            None => other,
        };
    }

    /// Return [`None`] if `self` is [`None`], otherwise return `other`.
    ///
    /// Ownership: consumes both arguments and frees the discarded value.
    pub const fn and<U>(self: Option<T>, other: Option<U>) Option<U> {
        return switch self {
            Some(v) => {
                other
            },
            None => Option::<U>::None,
        };
    }

    /// Return true if `self` is [`Some`] and `f` returns true for a borrow of its payload.
    pub const fn is_some_and<F: fn(&T) bool>(self: &Option<T>, f: F) bool {
        return switch self {
            Some(v) => f(v),
            None => false,
        };
    }

    /// Return true if `self` is [`None`] or `f` returns true for a borrow of its payload.
    pub const fn is_none_or<F: fn(&T) bool>(self: &Option<T>, f: F) bool {
        return switch self {
            Some(v) => f(v),
            None => true,
        };
    }

    /// Convert `&Option<T>` to `Option<&T>` borrowing the payload.
    pub const fn as_ref(self: &Option<T>) Option<&T> {
        return switch self {
            Some(v) => Some(v),
            None => Option::<&T>::None,
        };
    }

    /// Convert `&mut Option<T>` to `Option<&mut T>` mutably borrowing the payload.
    pub const fn as_mut(self: &mut Option<T>) Option<&mut T> {
        return switch self {
            Some(v) => Some(v),
            None => Option::<&mut T>::None,
        };
    }

    /// Convert `Some(v)` to `Ok(v)` and [`None`] to `Err(err)`.
    ///
    /// Ownership: consumes both arguments and frees an unused `err`.
    pub const fn ok_or<E>(self: Option<T>, err: E) Result<T, E> {
        return switch self {
            Some(v) => Ok(v),
            None => Err(err),
        };
    }

    /// Convert `Some(v)` to `Ok(v)` and [`None`] to `Err(f())` lazily.
    ///
    /// Ownership: consumes `self`.
    pub const fn ok_or_else<E, F: fn() E>(self: Option<T>, f: F) Result<T, E> {
        return switch self {
            Some(v) => Ok(v),
            None => Err(f()),
        };
    }

    /// Apply `f` to the contained value or compute `default()`; exactly one closure runs.
    ///
    /// Ownership: consumes `self`.
    pub const fn map_or_else<U, D: fn() U, F: fn(T) U>(self: Option<T>, default: D, f: F) U {
        return switch self {
            Some(v) => f(v),
            None => default(),
        };
    }

    /// Return `self` if [`Some`], otherwise compute `f()`.
    ///
    /// Ownership: consumes `self`.
    pub const fn or_else<F: fn() Option<T>>(self: Option<T>, f: F) Option<T> {
        return switch self {
            Some(v) => Some(v),
            None => f(),
        };
    }

    /// Return the single [`Some`] value if exactly one of `self` and `other` is [`Some`], else [`None`].
    ///
    /// Ownership: consumes both arguments and frees discarded payloads.
    pub const fn xor(self: Option<T>, other: Option<T>) Option<T> {
        return switch self {
            Some(v) => switch other {
                Some(_) => None,
                None => Some(v),
            },
            None => other,
        };
    }

    /// Combine two options into `Some((a, b))` when both are [`Some`], else [`None`].
    ///
    /// Ownership: consumes both arguments and frees any discarded payload.
    pub const fn zip<U>(self: Option<T>, other: Option<U>) Option<(T, U)> {
        return switch self {
            Some(a) => switch other {
                Some(b) => Some((a, b)),
                None => Option::<(T, U)>::None,
            },
            None => Option::<(T, U)>::None,
        };
    }

    /// Split `Some((a, b))` into `(Some(a), Some(b))` and [`None`] into `(None, None)` (`Option::unzip(o)`).
    pub const fn unzip<B>(o: Option<(T, B)>) (Option<T>, Option<B>) {
        switch o {
            Some((a, b)) => {
                return (Option::<T>::Some(a), Option::<B>::Some(b));
            },
            None => {
                return (Option::<T>::None, Option::<B>::None);
            },
        }
    }

    /// Flatten one level of nested [`Option`] (`Option::flatten(o)`).
    pub const fn flatten(o: Option<Option<T>>) Option<T> {
        return switch o {
            Some(inner) => inner,
            None => Option::<T>::None,
        };
    }

    /// Transpose `Option<Result<T, E>>` into `Result<Option<T>, E>` (`Option::transpose(o)`).
    pub const fn transpose<E>(o: Option<Result<T, E>>) Result<Option<T>, E> {
        return switch o {
            Some(r) => switch r {
                Ok(v) => Ok(Option::<T>::Some(v)),
                Err(e) => Err(e),
            },
            None => Ok(Option::<T>::None),
        };
    }

    /// Insert `value` if [`None`] and return a mutable borrow of the contained value.
    ///
    /// Ownership: frees `value` if `self` was already [`Some`].
    pub const fn get_or_insert(self: &mut Option<T>, value: T) &mut T {
        if self.is_none() {
            *self = Some(value);
        }
        return self.payload_mut();
    }

    /// Insert `f()` if [`None`] and return a mutable borrow of the contained value.
    pub fn get_or_insert_with<F: fn() T>(self: &mut Option<T>, f: F) &mut T {
        if self.is_none() {
            *self = Some(f());
        }
        return self.payload_mut();
    }

    /// Store `Some(value)`, freeing any previous payload, and return a mutable borrow of the new value.
    pub const fn insert(self: &mut Option<T>, value: T) &mut T {
        *self = Some(value);
        return self.payload_mut();
    }

    /// Take the value out (leaving [`None`]) if `pred` holds for a borrow of it; otherwise leave `self` unchanged and return [`None`].
    pub fn take_if<P: fn(&T) bool>(self: &mut Option<T>, pred: P) Option<T> {
        let hit = switch self {
            Some(v) => pred(v),
            None => false,
        };
        if hit {
            return self.take();
        }
        return None;
    }

    /// Call `f` with a borrow of the payload if [`Some`], then return `self` unchanged.
    pub fn inspect<F: fn(&T) void>(self: Option<T>, f: F) Option<T> {
        switch &self {
            Some(v) => f(v),
            None => {},
        }
        return self;
    }

    /// Return a borrowing iterator yielding one `&T` for [`Some`] or zero items for [`None`].
    pub const fn iter(self: &Option<T>) OptionIter<T> {
        return switch self {
            Some(v) => OptionIter::<T> { item: Option::<&T>::some(v) },
            None => OptionIter::<T> { item: Option::<&T>::None },
        };
    }

    const fn payload_mut(self: &mut Option<T>) &mut T {
        return switch self {
            Some(v) => v,
            None => panic("Option: no value"),
        };
    }
}

extend<T: Default> Option<T> {
    /// Return the contained value, or `T::default()` when [`None`].
    ///
    /// Ownership: consumes `self`.
    pub fn unwrap_or_default(self: Option<T>) T {
        return switch self {
            Some(v) => v,
            None => T::default(),
        };
    }
}

extend<T: Copy> Option<T> {
    /// Copy the borrowed value out of `Option<&T>` (`Option::copied(o)`).
    pub const fn copied(o: Option<&T>) Option<T> {
        return switch o {
            Some(r) => Some(*r),
            None => Option::<T>::None,
        };
    }
}

extend<T: Clone> Option<T> {
    /// Clone the borrowed value out of `Option<&T>` (`Option::cloned(o)`).
    pub const fn cloned(o: Option<&T>) Option<T> {
        return switch o {
            Some(r) => Some(r.clone()),
            None => Option::<T>::None,
        };
    }
}

extend<T> Option<T> as Default {
    pub const fn default() Option<T> {
        return Option::<T>::none();
    }
}

extend<T: Free> Option<T> as Free {
    pub fn free(self: &mut Option<T>) {
        switch self {
            Some(v) => v.free(),
            None => {},
        }
    }
}

extend<T: Clone> Option<T> as Clone {
    pub const fn clone(self: &Option<T>) Option<T> {
        return switch self {
            Some(v) => Some(v.clone()),
            None => Option::<T>::None,
        };
    }
}

extend<T: Eq> Option<T> as Eq {
    spec fn equiv(self: &Option<T>, other: &Option<T>) bool {
        return switch self {
            Some(a) => switch other {
                Some(b) => T::equiv(a, b),
                None => false,
            },
            None => switch other {
                Some(_) => false,
                None => true,
            },
        };
    }

    lemma equiv_refl(a: &Option<T>) {
        if let Some(x) = a {
            T::equiv_refl(x);
        }
    }

    lemma equiv_sym(a: &Option<T>, b: &Option<T>) {
        if let Some(x) = a {
            if let Some(y) = b {
                T::equiv_sym(x, y);
            }
        }
    }

    lemma equiv_trans(a: &Option<T>, b: &Option<T>, c: &Option<T>) {
        if let Some(x) = a {
            if let Some(y) = b {
                if let Some(z) = c {
                    T::equiv_trans(x, y, z);
                }
            }
        }
    }

    pub const fn eq(self: &Option<T>, other: &Option<T>) bool {
        return switch self {
            Some(a) => switch other {
                Some(b) => *a == *b,
                None => false,
            },
            None => other.is_none(),
        };
    }
}

extend<T: Ord> Option<T> as Ord {
    spec fn less(self: &Option<T>, other: &Option<T>) bool {
        return switch self {
            Some(a) => switch other {
                Some(b) => T::less(a, b),
                None => false,
            },
            None => other.is_some(),
        };
    }

    pub const fn cmp(self: &Option<T>, other: &Option<T>) i32 {
        return switch self {
            Some(a) => switch other {
                Some(b) => a.cmp(b),
                None => 1,
            },
            None => switch other {
                Some(_) => -1,
                None => 0,
            },
        };
    }

    lemma less_irrefl(a: &Option<T>) {
        if let Some(x) = a {
            T::less_irrefl(x);
        }
    }

    lemma less_trans(a: &Option<T>, b: &Option<T>, c: &Option<T>) {
        if let Some(x) = a {
            if let Some(y) = b {
                if let Some(z) = c {
                    T::less_trans(x, y, z);
                }
            }
        }
    }

    lemma less_total(a: &Option<T>, b: &Option<T>) {
        if let Some(x) = a {
            if let Some(y) = b {
                T::less_total(x, y);
            }
        }
    }

    lemma less_equiv(a: &Option<T>, b: &Option<T>, c: &Option<T>) {
        if let Some(x) = a {
            if let Some(y) = b {
                if let Some(z) = c {
                    T::less_equiv(x, y, z);
                }
            }
        }
    }
}

extend<T: Hash> Option<T> as Hash {
    spec fn hash_chunks(self: &Option<T>) Seq<Seq<u8>> {
        return switch self {
            Some(v) => Seq::<Seq<u8>>::empty().push(Seq::<u8>::empty().push(1)).concat(v.hash_chunks()),
            None => Seq::<Seq<u8>>::empty().push(Seq::<u8>::empty().push(0)),
        };
    }

    lemma hash_equiv(a: &Option<T>, b: &Option<T>) {
        switch a {
            Some(x) => switch b {
                Some(y) => {
                    T::hash_equiv(x, y);
                },
                None => {},
            },
            None => {},
        }
    }

    pub fn hash_into<H: Hasher>(self: &Option<T>, h: &mut H) {
        ghost let h0 = &old(*h);
        switch self {
            Some(v) => {
                after_one(h0, Seq::<u8>::empty().push(1));
                h.write_u8(1);
                ghost let m = &*h;
                v.hash_into(h);
                after_all_concat(h0, m, Seq::<Seq<u8>>::empty().push(Seq::<u8>::empty().push(1)), v.hash_chunks());
            },
            None => {
                after_one(h0, Seq::<u8>::empty().push(0));
                h.write_u8(0);
            },
        }
    }
}

extend<T: Format> Option<T> as Format {
    pub fn fmt(self: &Option<T>) String {
        if self.is_none() {
            return String::from_str("None");
        }
        let inner = switch self {
            Some(v) => v.fmt(),
            None => String::new(),
        };
        let mut s = String::from_str("Some(");
        s.push_string(&inner);
        s.push_str(")");
        return s;
    }
}

extend<T> OptionIter<T> as Iterator<&T> {
    pub const fn next(self: &mut OptionIter<T>) Option<&T> {
        return self.item.take();
    }

    pub const fn size_hint(self: &OptionIter<T>) (usize, Option<usize>) {
        let n: usize = if self.item.is_some() {
            1
        } else {
            0
        };
        return (n, Option::<usize>::Some(n));
    }
}

extend<T> OptionIter<T> as DoubleEndedIterator<&T> {
    pub const fn next_back(self: &mut OptionIter<T>) Option<&T> {
        return self.item.take();
    }
}
