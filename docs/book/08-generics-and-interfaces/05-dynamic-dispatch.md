# 8.5 Dynamic Dispatch (dyn) vs Monomorphization

Generics (`fn draw<T: Drawable>(x: &T)`) compile a separate, ultra-fast specialized copy for every concrete type `T`. That is awesome until you want a single `Vector` that holds *a `Circle`, a `Square`, and a `Dragon` all in the same list*.

A `Vector<Circle>` cannot hold a `Dragon` (no matter how round the dragon is). For heterogeneous collections or runtime plugin boundaries, Super-C gives you **trait objects**: `&dyn I`, `&mut dyn I`, and `Box<dyn I>`.

## What a `dyn I` Actually Is

A `dyn I` is a compact **two-word fat pointer**: `{ data_ptr, vtable_ptr }` (16 bytes on 64-bit targets). Zero hidden object headers on your structs! A plain `Circle` pays zero bytes of vtable overhead until you explicitly erase it behind `&dyn Drawable` or `Box<dyn Drawable>`.

```superc
interface Speaker {
    fn speak(self: &Self) str<'static>;
}

struct Dog { pub name: str<'static> }
struct Robot { pub id: u32 }

extend Dog as Speaker {
    pub fn speak(self: &Dog) str<'static> { return "woof"; }
}

extend Robot as Speaker {
    pub fn speak(self: &Robot) str<'static> { return "beep-boop"; }
}

fn announce(s: &dyn Speaker) {
    println("Speaker says: {}", s.speak());
}

pub fn main() i32 {
    let mut cast = Vector::<Box<dyn Speaker>>::new();
    cast.push(Box::new(Dog { name: "Rex" }));
    cast.push(Box::new(Robot { id: 9 }));

    for i in 0..cast.len() {
        println("Speaker says: {}", cast[i].speak());
    }
    let rex = Dog { name: "Rex" };
    announce(&rex);
    // When `cast` drops, each `Box<dyn Speaker>` invokes its concrete destructor via the vtable!
    return 0;
}
```

And notice an awesome whole-program optimization built into Super-C: during release builds, the compiler trims unused methods out of `dyn` vtables automatically (`trim_tables`), so dead interface methods don't bloat your binary!

## By-Value `self`, `Self` Returns, and Generic Methods on `dyn I`

Unlike traditional object-safety rules that ban by-value receivers, `Self` returns, and generic methods outright, Super-C handles all three through `dyn I`:

- **By-value `self: Self` receivers:** Allowed in `dyn`-compatible interfaces and callable on an owned `Box<dyn I>`. The call consumes the `Box<dyn I>`, moves the concrete value out of the heap slot, releases the box's memory through its allocator without double-dropping the value, and passes `Self` by value to the concrete implementation. Calling a by-value `self: Self` method through `&dyn I`, `&mut dyn I`, or `&Box<dyn I>` is rejected at compile time.
- **`Self` in return types:**
  - `-> &Self` and `-> &mut Self` erase to `&dyn I` and `&mut dyn I`, borrowing from the receiver.
  - `-> Box<Self>` (and `-> Box<Self, A>` where `A: Default`) erases to `Box<dyn I>`.
  - `-> Self` implicitly heap-boxes the returned concrete value into `Box<dyn I>` (zero-sized types use the static ZST sentinel without allocating). Lifetime checking still applies: calling a `-> Self` method on `&'a dyn I` ties the returned `Box<dyn I>` to `'a`, while calling it on `Box<dyn I>` or `&Box<dyn I>` produces an owned `'static` `Box<dyn I>`.
  - Erasable `Self` returns compose inside `Option<...>`, `Result<..., E>`, tuples `(T0, ...)`, and multi-returns.
- **Generic methods (`fn foo<U>(...)`):** Allowed in `dyn`-compatible interfaces when the method's generic bounds and `where` clauses do not mention `Self`. The compiler collects every concrete specialization `(dyn I, method, U...)` called through `dyn` across the whole program and emits one vtable slot per observed specialization (unused generic methods add zero vtable slots).

```superc
interface Pipeline {
    fn tag<U>(self: &Self, meta: U) (i32, U);
    fn duplicate(self: &Self) Self;
    fn finish(self: Self, bonus: i32) i32;
}

struct Job { pub score: i32 }

extend Job as Pipeline {
    pub fn tag<U>(self: &Self, meta: U) (i32, U) { return (self.score, meta); }
    pub fn duplicate(self: &Self) Self { return Job { score: self.score + 1 }; }
    pub fn finish(self: Self, bonus: i32) i32 { return self.score + bonus; }
}

pub fn main() i32 {
    let job: Box<dyn Pipeline> = Box::new(Job { score: 10 });
    let (s, label) = job.tag::<str<'static>>("batch-1");
    let copy: Box<dyn Pipeline> = job.duplicate();
    let total = s + job.finish(5) + copy.finish(1);
    println("{}: {}", label, total);
    return if total == 37 { 0 } else { 1 };
}
```

## When Is an Interface `dyn`-Compatible?

With the compiler implementation limits lifted, only the **fundamental static type-soundness and structural rules** remain. An interface can be used as `dyn I` when:

1. **No non-receiver parameter mentions `Self`** (for example, `fn eq(self: &Self, other: &Self) bool` cannot be `dyn`-compatible: once `Dog` and `Cat` are erased to `&dyn Eq`, the static type system cannot guarantee two `&dyn Eq` values have the same concrete type).
2. **No generic method bound or `where` clause mentions `Self`** (for example, `fn link<U: Peer<Self>>(...)`).
3. **Every `Self` in a return type is in an erasable position**: `Self`, `&Self`, `&mut Self`, `Box<Self>` (`Box<Self, A>` with `A: Default`), or wrapped inside `Option`, `Result`, tuples, or multi-returns. Non-erasable positions such as `*const Self`, `*mut Self`, `[Self; N]`, `&&Self`, `Vector<Self>`, or user structs containing `Self` are rejected.
4. **The superinterface hierarchy is unambiguous**: each superinterface is reached with one `Self`-free argument list and no two interfaces in the hierarchy declare the same method name.

Static methods (methods with no `self` parameter) do not disqualify an interface from `dyn I`; they remain usable with static generics (`<T: I>`) and are simply omitted from the vtable. If an interface violates one of the four rules above, it still works with static generics (`<T: I>`); it just cannot be erased to `dyn I`.

## Choosing Between Generics and `dyn`

| Pick **Generics (`<T: I>`)** when... | Pick **`dyn I`** when... |
|---|---|
| Hot inner loops (inlining + SIMD matter) | Heterogeneous collections (`Vector<Box<dyn I>>`) |
| Types are known at compile time | Runtime plugin / handler registries |
| Zero indirect call overhead is required | Reducing code-size duplication across dozens of types |
| Methods compare two `Self` parameters (`Eq`, `Ord`) | Passing erased values across dynamic boundaries |

## Summary

- `&dyn I`, `&mut dyn I`, and `Box<dyn I>` are 2-word `{ data, vtable }` fat pointers with zero per-struct overhead.
- `Box<dyn I>` supports by-value `self: Self` methods and deep-frees its concrete value through the vtable on drop.
- Erasable `Self` returns (`Self`, `&Self`, `&mut Self`, `Box<Self>`, and `Option`/`Result`/tuple/multi-return wrappers) and generic methods (via closed-world whole-program vtable slots) all work through `dyn I`.
- The remaining `dyn`-compatibility boundaries are static type-soundness rules (`Self` in non-receiver parameters or generic method bounds, non-erasable `Self` return containers, and superinterface conflicts).
