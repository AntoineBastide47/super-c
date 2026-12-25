// Fallible outcome enum `Result<T, E>` representing either success `Ok(T)` or failure `Err(E)`.
// Value-extracting combinators consume `self` and free discarded payloads; query methods borrow `&self`.
// Derives `Free` when `T` or `E` is `Free`, and implements `Clone`, `Eq`, `Ord` (`Ok` before `Err`),
// `Hash`, and `Format` conditionally when both payloads conform.
import std::spec::seq as *;

/// Fallible result holding either a success value [`Ok`] or an error value [`Err`].
///
/// ```superc
/// let ok = Result::<i32, str>::ok(21).map(|x: i32| x * 2);
/// assert_eq(ok.unwrap(), 42);
/// let err = Result::<i32, str>::err("bad");
/// assert_eq(err.unwrap_or(0), 0);
/// ```
pub enum Result<T, E> {
    Ok(T), /// success payload
    Err(E), /// failure payload
}

extend<T, E> Result<T, E> {
    /// Construct an [`Ok`] result containing `value`.
    pub const fn ok(value: T) Result<T, E> {
        return Ok(value);
    }

    /// Construct an [`Err`] result containing `error`.
    pub const fn err(error: E) Result<T, E> {
        return Err(error);
    }

    /// Return true if `self` is [`Ok`].
    pub const fn is_ok(self: &Result<T, E>) bool {
        return switch self {
            Ok(_) => true,
            Err(_) => false,
        };
    }

    /// Return true if `self` is [`Err`].
    pub const fn is_err(self: &Result<T, E>) bool {
        return switch self {
            Ok(_) => false,
            Err(_) => true,
        };
    }

    /// Return the contained [`Ok`] value.
    ///
    /// Panics: `self` is [`Err`].
    /// Ownership: consumes `self`.
    pub const fn unwrap(self: Result<T, E>) T {
        return switch self {
            Ok(v) => v,
            Err(_) => panic("Result::unwrap on Err"),
        };
    }

    /// Return the contained [`Ok`] value, or panic with `msg` on [`Err`].
    ///
    /// Panics: `self` is [`Err`].
    /// Ownership: consumes `self`.
    pub const fn expect(self: Result<T, E>, msg: str) T {
        return switch self {
            Ok(v) => v,
            Err(_) => panic(msg),
        };
    }

    /// Return the contained [`Err`] value.
    ///
    /// Panics: `self` is [`Ok`].
    /// Ownership: consumes `self`.
    pub const fn unwrap_err(self: Result<T, E>) E {
        return switch self {
            Ok(_) => panic("Result::unwrap_err on Ok"),
            Err(e) => e,
        };
    }

    /// Return the contained [`Ok`] value, or `default` on [`Err`].
    ///
    /// Ownership: consumes `self` and frees the unused payload or `default`.
    pub const fn unwrap_or(self: Result<T, E>, default: T) T {
        return switch self {
            Ok(v) => v,
            Err(e) => {
                default
            },
        };
    }

    /// Return the contained [`Err`] value, or `default` on [`Ok`].
    ///
    /// Ownership: consumes `self` and frees the unused payload or `default`.
    pub const fn err_or(self: Result<T, E>, default: E) E {
        return switch self {
            Ok(v) => {
                default
            },
            Err(e) => e,
        };
    }

    /// Return the contained [`Ok`] value, or compute a fallback from the error via `f`.
    ///
    /// Ownership: consumes `self`.
    pub const fn unwrap_or_else(self: Result<T, E>, f: fn(E) T) T {
        return switch self {
            Ok(v) => v,
            Err(e) => f(e),
        };
    }

    /// Transform the [`Ok`] value with `f`, leaving [`Err`] unchanged.
    ///
    /// Ownership: consumes `self`.
    pub const fn map<U, F: fn(T) U>(self: Result<T, E>, f: F) Result<U, E> {
        return switch self {
            Ok(v) => Ok(f(v)),
            Err(e) => Err(e),
        };
    }

    /// Transform the [`Err`] value with `f`, leaving [`Ok`] unchanged.
    ///
    /// Ownership: consumes `self`.
    pub const fn map_err<F, M: fn(E) F>(self: Result<T, E>, f: M) Result<T, F> {
        return switch self {
            Ok(v) => Ok(v),
            Err(e) => Err(f(e)),
        };
    }

    /// Chain a fallible computation `f` on the [`Ok`] value, passing through [`Err`].
    ///
    /// Ownership: consumes `self`.
    pub const fn and_then<U, F: fn(T) Result<U, E>>(self: Result<T, E>, f: F) Result<U, E> {
        return switch self {
            Ok(v) => f(v),
            Err(e) => Err(e),
        };
    }

    /// Return `self` if [`Ok`], otherwise `other`.
    ///
    /// Ownership: consumes both arguments and frees the discarded value.
    pub const fn or(self: Result<T, E>, other: Result<T, E>) Result<T, E> {
        return switch self {
            Ok(v) => Ok(v),
            Err(e) => {
                other
            },
        };
    }

    /// Convert to [`Option`], keeping [`Ok`] as [`Some`] and discarding [`Err`] as [`None`].
    ///
    /// Ownership: consumes `self` and frees any discarded error.
    pub const fn get_ok(self: Result<T, E>) Option<T> {
        return switch self {
            Ok(v) => Some(v),
            Err(e) => {
                None
            },
        };
    }

    /// Convert to [`Option`], keeping [`Err`] as [`Some`] and discarding [`Ok`] as [`None`].
    ///
    /// Ownership: consumes `self` and frees any discarded value.
    pub const fn get_err(self: Result<T, E>) Option<E> {
        return switch self {
            Ok(v) => {
                None
            },
            Err(e) => Some(e),
        };
    }

    /// Return true if `self` is [`Ok`] and `f` returns true for a borrow of its value.
    pub const fn is_ok_and<F: fn(&T) bool>(self: &Result<T, E>, f: F) bool {
        return switch self {
            Ok(v) => f(v),
            Err(_) => false,
        };
    }

    /// Return true if `self` is [`Err`] and `f` returns true for a borrow of its error.
    pub const fn is_err_and<F: fn(&E) bool>(self: &Result<T, E>, f: F) bool {
        return switch self {
            Ok(_) => false,
            Err(e) => f(e),
        };
    }

    /// Convert `&Result<T, E>` to `Result<&T, &E>` borrowing the inner payload.
    pub const fn as_ref(self: &Result<T, E>) Result<&T, &E> {
        return switch self {
            Ok(v) => Ok(v),
            Err(e) => Err(e),
        };
    }

    /// Convert `&mut Result<T, E>` to `Result<&mut T, &mut E>` mutably borrowing the inner payload.
    pub const fn as_mut(self: &mut Result<T, E>) Result<&mut T, &mut E> {
        return switch self {
            Ok(v) => Ok(v),
            Err(e) => Err(e),
        };
    }

    /// Apply `f` to the [`Ok`] value, or return `default` on [`Err`].
    ///
    /// Ownership: consumes `self` and frees the unused payload or `default`.
    pub const fn map_or<U, F: fn(T) U>(self: Result<T, E>, default: U, f: F) U {
        return switch self {
            Ok(v) => f(v),
            Err(e) => {
                default
            },
        };
    }

    /// Apply `f` to the [`Ok`] value or `default` to the [`Err`] value; exactly one closure runs.
    ///
    /// Ownership: consumes `self`.
    pub const fn map_or_else<U, D: fn(E) U, F: fn(T) U>(self: Result<T, E>, default: D, f: F) U {
        return switch self {
            Ok(v) => f(v),
            Err(e) => default(e),
        };
    }

    /// Return `self` if [`Ok`], otherwise invoke `op` on the error value.
    ///
    /// Ownership: consumes `self`.
    pub const fn or_else<G, O: fn(E) Result<T, G>>(self: Result<T, E>, op: O) Result<T, G> {
        return switch self {
            Ok(v) => Ok(v),
            Err(e) => op(e),
        };
    }

    /// Return `other` if `self` is [`Ok`], otherwise return `self`'s error.
    ///
    /// Ownership: consumes both arguments and frees the discarded value.
    pub const fn and<U>(self: Result<T, E>, other: Result<U, E>) Result<U, E> {
        return switch self {
            Ok(v) => {
                other
            },
            Err(e) => Err(e),
        };
    }

    /// Return the contained [`Err`] value, or panic with `msg` on [`Ok`].
    ///
    /// Panics: `self` is [`Ok`].
    /// Ownership: consumes `self`.
    pub const fn expect_err(self: Result<T, E>, msg: str) E {
        return switch self {
            Ok(_) => panic(msg),
            Err(e) => e,
        };
    }

    /// Call `f` with a borrow of the [`Ok`] value if present, then return `self` unchanged.
    pub fn inspect<F: fn(&T) void>(self: Result<T, E>, f: F) Result<T, E> {
        switch &self {
            Ok(v) => f(v),
            Err(_) => {},
        }
        return self;
    }

    /// Call `f` with a borrow of the [`Err`] value if present, then return `self` unchanged.
    pub fn inspect_err<F: fn(&E) void>(self: Result<T, E>, f: F) Result<T, E> {
        switch &self {
            Ok(_) => {},
            Err(e) => f(e),
        }
        return self;
    }

    /// Return a borrowing iterator yielding one `&T` on [`Ok`] or zero items on [`Err`].
    pub const fn iter(self: &Result<T, E>) OptionIter<T> {
        return switch self {
            Ok(v) => OptionIter::<T> { item: Option::<&T>::some(v) },
            Err(_) => OptionIter::<T> { item: Option::<&T>::none() },
        };
    }

    /// Flatten one level of nested [`Result`] (`Result::flatten(r)`).
    pub const fn flatten(r: Result<Result<T, E>, E>) Result<T, E> {
        return switch r {
            Ok(inner) => inner,
            Err(e) => Err(e),
        };
    }

    /// Transpose a `Result<Option<T>, E>` into an `Option<Result<T, E>>` (`Result::transpose(r)`).
    pub const fn transpose(r: Result<Option<T>, E>) Option<Result<T, E>> {
        return switch r {
            Ok(o) => switch o {
                Some(v) => Some(Result::<T, E>::Ok(v)),
                None => Option::<Result<T, E>>::None,
            },
            Err(e) => Some(Result::<T, E>::Err(e)),
        };
    }
}

extend<T: Default, E> Result<T, E> {
    /// Return the contained [`Ok`] value, or `T::default()` on [`Err`].
    ///
    /// Ownership: consumes `self` and frees any discarded error.
    pub fn unwrap_or_default(self: Result<T, E>) T {
        return switch self {
            Ok(v) => v,
            Err(e) => {
                T::default()
            },
        };
    }
}

extend<T: Copy, E> Result<T, E> {
    /// Copy the borrowed [`Ok`] payload out of `Result<&T, E>` (`Result::copied(r)`).
    pub const fn copied(r: Result<&T, E>) Result<T, E> {
        return switch r {
            Ok(v) => Ok(*v),
            Err(e) => Err(e),
        };
    }
}

extend<T: Clone, E> Result<T, E> {
    /// Clone the borrowed [`Ok`] payload out of `Result<&T, E>` (`Result::cloned(r)`).
    pub const fn cloned(r: Result<&T, E>) Result<T, E> {
        return switch r {
            Ok(v) => Ok(v.clone()),
            Err(e) => Err(e),
        };
    }
}

extend<T: Clone, E: Clone> Result<T, E> as Clone {
    pub const fn clone(self: &Result<T, E>) Result<T, E> {
        return switch self {
            Ok(v) => Ok(v.clone()),
            Err(e) => Err(e.clone()),
        };
    }
}

extend<T: Eq, E: Eq> Result<T, E> as Eq {
    spec fn equiv(self: &Result<T, E>, other: &Result<T, E>) bool {
        return switch self {
            Ok(a) => switch other {
                Ok(b) => T::equiv(a, b),
                Err(_) => false,
            },
            Err(a) => switch other {
                Ok(_) => false,
                Err(b) => E::equiv(a, b),
            },
        };
    }

    lemma equiv_refl(a: &Result<T, E>) {
        switch a {
            Ok(x) => {
                T::equiv_refl(x);
            },
            Err(x) => {
                E::equiv_refl(x);
            },
        }
    }

    lemma equiv_sym(a: &Result<T, E>, b: &Result<T, E>) {
        switch a {
            Ok(x) => {
                switch b {
                    Ok(y) => {
                        T::equiv_sym(x, y);
                    },
                    Err(_) => {},
                }
            },
            Err(x) => {
                switch b {
                    Ok(_) => {},
                    Err(y) => {
                        E::equiv_sym(x, y);
                    },
                }
            },
        }
    }

    lemma equiv_trans(a: &Result<T, E>, b: &Result<T, E>, c: &Result<T, E>) {
        switch a {
            Ok(x) => {
                switch b {
                    Ok(y) => {
                        switch c {
                            Ok(z) => {
                                T::equiv_trans(x, y, z);
                            },
                            Err(_) => {},
                        }
                    },
                    Err(_) => {},
                }
            },
            Err(x) => {
                switch b {
                    Ok(_) => {},
                    Err(y) => {
                        switch c {
                            Ok(_) => {},
                            Err(z) => {
                                E::equiv_trans(x, y, z);
                            },
                        }
                    },
                }
            },
        }
    }

    pub const fn eq(self: &Result<T, E>, other: &Result<T, E>) bool {
        return switch self {
            Ok(a) => switch other {
                Ok(b) => *a == *b,
                Err(_) => false,
            },
            Err(a) => switch other {
                Ok(_) => false,
                Err(b) => *a == *b,
            },
        };
    }
}

extend<T: Ord, E: Ord> Result<T, E> as Ord {
    spec fn less(self: &Result<T, E>, other: &Result<T, E>) bool {
        return switch self {
            Ok(a) => switch other {
                Ok(b) => T::less(a, b),
                Err(_) => true,
            },
            Err(a) => switch other {
                Ok(_) => false,
                Err(b) => E::less(a, b),
            },
        };
    }

    pub const fn cmp(self: &Result<T, E>, other: &Result<T, E>) i32 {
        return switch self {
            Ok(a) => switch other {
                Ok(b) => a.cmp(b),
                Err(_) => -1,
            },
            Err(a) => switch other {
                Ok(_) => 1,
                Err(b) => a.cmp(b),
            },
        };
    }

    lemma less_irrefl(a: &Result<T, E>) {
        if let Ok(x) = a {
            T::less_irrefl(x);
        }
        if let Err(x) = a {
            E::less_irrefl(x);
        }
    }

    lemma less_trans(a: &Result<T, E>, b: &Result<T, E>, c: &Result<T, E>) {
        if let Ok(x) = a {
            if let Ok(y) = b {
                if let Ok(z) = c {
                    T::less_trans(x, y, z);
                }
            }
        }
        if let Err(x) = a {
            if let Err(y) = b {
                if let Err(z) = c {
                    E::less_trans(x, y, z);
                }
            }
        }
    }

    lemma less_total(a: &Result<T, E>, b: &Result<T, E>) {
        if let Ok(x) = a {
            if let Ok(y) = b {
                T::less_total(x, y);
            }
        }
        if let Err(x) = a {
            if let Err(y) = b {
                E::less_total(x, y);
            }
        }
    }

    lemma less_equiv(a: &Result<T, E>, b: &Result<T, E>, c: &Result<T, E>) {
        if let Ok(x) = a {
            if let Ok(y) = b {
                if let Ok(z) = c {
                    T::less_equiv(x, y, z);
                }
            }
        }
        if let Err(x) = a {
            if let Err(y) = b {
                if let Err(z) = c {
                    E::less_equiv(x, y, z);
                }
            }
        }
    }
}

extend<T: Hash, E: Hash> Result<T, E> as Hash {
    spec fn hash_chunks(self: &Result<T, E>) Seq<Seq<u8>> {
        return switch self {
            Ok(v) => Seq::<Seq<u8>>::empty().push(Seq::<u8>::empty().push(0)).concat(v.hash_chunks()),
            Err(e) => Seq::<Seq<u8>>::empty().push(Seq::<u8>::empty().push(1)).concat(e.hash_chunks()),
        };
    }

    lemma hash_equiv(a: &Result<T, E>, b: &Result<T, E>) {
        switch a {
            Ok(x) => switch b {
                Ok(y) => {
                    T::hash_equiv(x, y);
                },
                Err(_) => {},
            },
            Err(x) => switch b {
                Ok(_) => {},
                Err(y) => {
                    E::hash_equiv(x, y);
                },
            },
        }
    }

    pub fn hash_into<H: Hasher>(self: &Result<T, E>, h: &mut H) {
        ghost let h0 = &old(*h);
        switch self {
            Ok(v) => {
                after_one(h0, Seq::<u8>::empty().push(0));
                h.write_u8(0);
                ghost let m = &*h;
                v.hash_into(h);
                after_all_concat(h0, m, Seq::<Seq<u8>>::empty().push(Seq::<u8>::empty().push(0)), v.hash_chunks());
            },
            Err(e) => {
                after_one(h0, Seq::<u8>::empty().push(1));
                h.write_u8(1);
                ghost let m = &*h;
                e.hash_into(h);
                after_all_concat(h0, m, Seq::<Seq<u8>>::empty().push(Seq::<u8>::empty().push(1)), e.hash_chunks());
            },
        }
    }
}

extend<T: Format, E: Format> Result<T, E> as Format {
    pub fn fmt(self: &Result<T, E>) String {
        let inner = switch self {
            Ok(v) => v.fmt(),
            Err(e) => e.fmt(),
        };
        let mut s = String::new();
        if self.is_ok() {
            s.push_str("Ok(");
        } else {
            s.push_str("Err(");
        }
        s.push_string(&inner);
        s.push_str(")");
        return s;
    }
}
