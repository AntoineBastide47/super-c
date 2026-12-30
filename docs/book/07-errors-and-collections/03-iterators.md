# 7.3 Lazy Iterators and Transformations

Building three intermediate `Vector`s just to filter a list, transform each item, and sum the first five results is like renting three moving trucks to carry one toaster across the street.

Super-C's iterators are **lazy**: adapters like `iter::filter`, `iter::map`, `iter::take`, `iter::skip`, `iter::zip`, and `iter::enumerate` allocate **zero** intermediate buffers and compile down to tight single loops.

## Composing Lazy Pipelines with `|>`

Remember the pipe operator `|>` from Chapter 3? It pairs with `iter` free functions like espresso pairs with a Monday morning:

```superc
import std::iter;

pub fn main() i32 {
    let total = (1i64..=20)
        |> iter::filter(|x: &i64| *x % 2 == 0)
        |> iter::map(|x: i64| x * x)
        |> iter::take(5)
        |> iter::fold(0i64, |acc: i64, x: i64| acc + x);

    // First 5 even numbers: 2, 4, 6, 8, 10 -> squares: 4 + 16 + 36 + 64 + 100 = 220
    println("Sum of first 5 even squares = {}", total);
    assert_eq(total, 220i64);
    return 0;
}
```

Not a single heap allocation occurred in that entire pipeline.

## Collecting and Inspecting with Consumers

The `iter` module gives you all the classic consumers:

- `iter::fold(it, init, f)`: reduce to a single value.
- `iter::any(it, pred)` / `iter::all(it, pred)`: short-circuiting boolean checks.
- `iter::find(it, pred)`: first matching element (`Option<T>`).
- `iter::count(it)`, `iter::min(it)`, `iter::max(it)`.
- `iter::collect::<_, Vector<T>>(it)`: materialize into a `Vector`.

```superc
import std::iter;

pub fn main() i32 {
    let words = ["cat", "elephant", "dog", "hippopotamus"];
    let mut long_count: usize = 0;

    let mut it = iter::filter(words[0..4].iter(), |w: &&str| w.len() > 3);
    while let Some(w) = it.next() {
        println("long word: {}", *w);
        long_count += 1;
    }
    println("total long words: {}", long_count);
    return 0;
}
```

## Writing Your Own `Iterator<T>`

Any struct becomes a first-class iterator (usable in `for x in my_iter` and every `iter::*` adapter!) by conforming to `Iterator<T>`:

```superc
struct Countdown {
    rem: i32,
}

extend Countdown as Iterator<i32> {
    pub fn next(self: &mut Self) Option<i32> {
        if self.rem <= 0 {
            return None;
        }
        let v = self.rem;
        self.rem -= 1;
        return Some(v);
    }
}

pub fn main() i32 {
    let mut cd = Countdown { rem: 3 };
    while let Some(n) = cd.next() {
        println("T-minus {}...", n);
    }
    println("Liftoff!");
    return 0;
}
```

## Summary

- `iter::*` adapters (`map`, `filter`, `take`, `skip`, `zip`, `enumerate`, `chain`, `rev`) are lazy and zero-allocation.
- Combine them with `|>` for crisp top-to-bottom pipelines.
- Implement `extend MyType as Iterator<T>` with `fn next(self: &mut Self) Option<T>` to plug any custom sequence into the entire ecosystem.
