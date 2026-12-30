# 2.3 Splitting Logic into Functions

A program that counts total words is a nice warm-up. A program that tells you *which* words you overuse in your commit messages (spoiler: it's `"fix"`) is actually useful.

Let's split `wordstat` into clean, single-purpose functions and tally word frequencies in a `Map<String, usize>`, then sort the winners in descending order.

## Building the Frequency Map

Super-C's prelude includes `String`, `Vector<T>`, and `Map<K, V>` out of the box, with no imports required for the core containers. Let's write a helper that extracts words of at least `min_len` bytes, lowercases ASCII letters, and updates a `Map<String, usize>`:

```superc
fn is_word_byte(b: u8) bool {
    return (b >= b'a' && b <= b'z') || (b >= b'A' && b <= b'Z') || (b >= b'0' && b <= b'9') || b == b'-';
}

fn to_ascii_lower(b: u8) u8 {
    if b >= b'A' && b <= b'Z' {
        return b + (b'a' - b'A');
    }
    return b;
}

fn normalize_word(raw: str) String {
    let mut out = String::with_capacity(raw.len());
    for i in 0..raw.len() {
        out.push_byte(to_ascii_lower(raw.byte_at(i)));
    }
    return out;
}

fn tally_words(text: str, min_len: usize) Map<String, usize> {
    let mut counts = Map::<String, usize>::new();
    let mut i: usize = 0;

    while i < text.len() {
        while i < text.len() && !is_word_byte(text.byte_at(i)) {
            i += 1;
        }
        let start = i;
        while i < text.len() && is_word_byte(text.byte_at(i)) {
            i += 1;
        }
        if i - start >= min_len {
            let word = normalize_word(text.slice(start, i));
            let next = switch counts.get(&word) {
                Some(n) => *n + 1,
                None => 1,
            };
            counts.insert(word, next);
        }
    }
    return counts;
}

struct WordCount {
    pub word: String,
    pub count: usize,
}

fn top_words(counts: &Map<String, usize>, limit: usize) Vector<WordCount> {
    let mut list = Vector::<WordCount>::new();
    let mut ks = counts.keys();
    while let Some(k) = ks.next() {
        let c = *counts.get(k).unwrap();
        list.push(WordCount { word: k.clone(), count: c });
    }
    list.sort_by(|a: &WordCount, b: &WordCount| {
        if a.count != b.count {
            return if a.count > b.count { -1 } else { 1 };
        }
        return a.word.cmp(&b.word);
    });
    if list.len() > limit {
        list.truncate(limit);
    }
    return list;
}

pub fn main() i32 {
    let log = "fix bug in parser\nfix bug in lexer\nadd tests for parser\nfix tests\n";
    let counts = tally_words(log, 3);
    let winners = top_words(&counts, 3);

    println("Top words:");
    for i in 0..winners.len() {
        let w = &winners[i];
        println("  {}: {}", w.word, w.count);
    }
    return 0;
}
```

Take a moment to appreciate what just happened without you writing a single `malloc` or `free`:

- `tally_words` allocates a `Map<String, usize>` and normalized `String` keys, then **moves** ownership of the entire map to `main`.
- `top_words(&counts, 3)` **borrows** `counts` immutably (`&Map<String, usize>`), iterates its keys with `while let Some(k) = ks.next()`, sorts with an inline closure, and returns a freshly owned `Vector<WordCount>`.
- When `main` returns `0`, Super-C automatically frees `winners`, every `String` inside `winners`, `counts`, and every key inside `counts`. Zero leaks.

## Borrowing Elements with `&winners[i]`

Notice we wrote `let w = &winners[i];` instead of `let w = winners[i];`.

Because `WordCount` owns a `String`, it is **not** `Copy`. Indexing a `Vector` produces an element place, so `let w = winners[i];` tries to move the `WordCount` out of the `Vector` by value, which the borrow checker rejects to keep the container intact. Adding `&` (`&winners[i]`) borrows a shared `&WordCount` reference directly. You can also read fields directly (`winners[i].word`) or call `winners.get(i)` when you want an `Option<&WordCount>` instead of a bounds check panic.

## Summary

- Break logic into small functions that borrow inputs (`&T`, `str`, `[]T`) and return owned values (`String`, `Vector<T>`, `Map<K, V>`).
- Use `while let Some(k) = iter.next()` for clean iterator loops.
- Use `&v[i]` (or `v.get(i)` for `Option<&T>`) to borrow non-`Copy` elements from a `Vector` without moving them.
