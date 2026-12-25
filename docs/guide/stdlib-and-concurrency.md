# Standard Library, SIMD, Math, Crypto, and Concurrency

## Prelude Types and Custom Allocators

The following types, functions, and constants are always in scope without an `import`:

- **Core and collections:** `Box<T>`, `Option<T>`, `Result<T, E>`, `Error`, `Vector<T>`,
  `Map<K, V>`, `Set<T>`, `String`, `str`, ranges, and iterators.
- **Inline fixed-capacity containers:** `Array<T, N>` and `StaticVector<T, N>` store elements
  inline with no heap allocation.
- **Arbitrary-width integers:** `UInt<N>` and `Int<N>`, with aliases `u128` to `u1024` and `i128`
  to `i1024`.
- **Arbitrary-width floats:** `Float<E, F>`, with aliases `f16`, `bf16`, `f128`, `f256`, `f8e5m2`,
  and `f8e4m3fn` (for example `f16::from_f64(1.5)`).
- **Vectors:** `Simd<T, N>` and `Mask<N>` plus aliases `f32x4`, `i8x16`, `u64x8`, and so on.
- **Utilities and build constants:** `print`, `println`, `eprint`, `eprintln`, `format`, `assert`,
  `assert_eq`, `assert_ne`, `panic`, `likely`, `unlikely`, and build constants (`PLATFORM`, `ARCH`,
  `ENDIAN`, `TEST`, `PROFILE`, ...).

Using a module-qualified path (such as `iter::count`) still requires `import std::iter;`, while the
plain prelude name (`count`) does not.

- `panic("msg")` halts execution with a message. `unwrap()`, `expect(msg)`, and `unwrap_err()`
  panic when the expected variant is absent.
- Diverging expressions (such as `panic(...)`) satisfy any expected result type, for example in an
  arm of a `switch`.
- Containers and `String` accept custom allocators: implement the `Allocator` interface and pass an
  allocator instance to `new_in`, `with_capacity_in`, or `from_str_in`.
- `print`, `println`, and `stdio::File` use C stdio; filesystem access uses C bindings
  (`ffi/filesystem.spc`).

```superc
fn main() i32 {
    let mut v = Vector::<i32>::new();
    v.push(1);
    v.push(2);
    v.push(3);

    let mut s = String::from_str("hi");
    s.push_str("!");
    assert_eq(s.as_str(), "hi!");

    let o = Option::<i32>::some(v.len() as i32);
    assert_eq(o.unwrap_or(0), 3);

    let half = f16::from_f64(1.5);
    assert_eq(half.to_f64(), 1.5);
    return 0;
}
```

## Lazy Iterators

Iterators chain lazily with zero heap allocation and direct closure calls:

- **Adapters:** `map`, `filter`, `enumerate`, and `zip` build pipelines without allocating.
- **Consumers:** `for`, `fold`, `for_each`, `count`, and `collect` drive the pipeline.
- `v.iter()` yields `&T`, so `filter` passes `&&T` to its predicate.

```superc
fn main() i32 {
    let mut v = Vector::<i32>::new();
    v.push(1);
    v.push(2);
    v.push(3);
    v.push(4);

    let doubled_sum = fold(map(v.iter(), |x: &i32| *x * 2), 0, |a: i32, x: i32| a + x);
    let odd = count(filter(v.iter(), |x: &&i32| **x % 2 == 1));
    let mut idx_sum: usize = 0;
    for p in enumerate(v.iter()) {
        idx_sum += p.0;
    }
    let picked: Vector<i32> = collect(map(v.iter(), |x: &i32| *x + 1));

    assert_eq(doubled_sum, 20);
    assert_eq(odd, 2);
    assert_eq(idx_sum, 6);
    assert_eq(*picked.at(0), 2);
    assert_eq(*picked.at(3), 5);
    return 0;
}
```

## Proved Constant-Time Cryptography (`std::crypto`)

`std::crypto` provides formally proved cryptographic primitives:

- **SHA-256** (`std::crypto::sha256`, FIPS 180-4)
- **SHA-3 and SHAKE** (`std::crypto::sha3`)
- **ChaCha20-Poly1305** (`std::crypto::chacha20poly1305`)
- **X25519** (`std::crypto::x25519`)
- **ML-KEM-512, ML-KEM-768, and ML-KEM-1024** (`std::crypto::mlkem`, FIPS 203)
- **`Secret<T>`** (`std::crypto::secret`): wraps secret scalars and forbids secret-dependent
  branches, secret-indexed memory accesses, and variable-time division or modulo.

During compilation, the prover verifies functional equivalence against each algorithm's
specification and panic freedom, and the backend verifies constant-time machine code for every
`@constant_time` function operating on `Secret<T>`. With `--emit-c`, `@constant_time` functions are
compiled by Super-C's native backend into `__sc_ct.o` so external C compilers cannot introduce
secret-dependent branches.

```superc
import std::crypto::secret as *;
import std::crypto::sha256;

fn main() i32 {
    let msg: [Secret<u8>; 3] = [
        Secret::<u8>::new(b'a'),
        Secret::<u8>::new(b'b'),
        Secret::<u8>::new(b'c'),
    ];
    let digest = sha256::sha256(msg);
    // SHA-256("abc") starts with 0xba 0x78 0x16 0xbf
    assert_eq(digest[0].declassify(), 0xba);
    assert_eq(digest[1].declassify(), 0x78);
    assert_eq(digest[2].declassify(), 0x16);
    assert_eq(digest[3].declassify(), 0xbf);
    return 0;
}
```

## Portable SIMD, Vector Math, Matrix Math, and `std::math`

`Simd<T, N>` holds `N` lanes (power of two, up to 512 bits total) of `i8`..`u64`, `f32`, or `f64`.
`Mask<N>` holds one predicate bit per lane. Aliases (`f32x4`, `i8x16`, `u64x8`, ...) are in the
prelude.

- Lane operators follow scalar rules (integer overflow traps when enabled; scalar operands broadcast
  across all lanes, as in `v * 2.0`).
- Comparisons return a `Mask<N>`.
- Every SIMD operation produces bit-identical lanes on every target and during compile-time
  evaluation.

```superc
import std::simd;
import std::simd::math as vm;
import std::simd::math::fast as fast;

fn dot(a: []f32, b: []f32) f32 {
    let mut acc = f32x4::splat(0.0);
    let n = a.len() - a.len() % 4;
    let mut i = 0usize;
    while i < n {
        acc = simd::load::<f32, 4>(a, i).fma(simd::load::<f32, 4>(b, i), acc);
        i += 4;
    }
    let mut s = simd::reduce_add_ordered(acc);
    for j in n..a.len() {
        s += a[j] * b[j];
    }
    return s;
}

fn main() i32 {
    let a: [f32; 6] = [1.0, 2.0, 3.0, 4.0, 5.0, 6.0];
    let b: [f32; 6] = [1.0, 1.0, 1.0, 1.0, 1.0, 1.0];
    assert_eq(dot(a, b), 21.0);

    let v: f32x4 = [0.0, 1.0, 2.0, 3.0];
    let e = v.exp();                           // precise: <= 1 ULP
    let f = fast::exp(v);                      // fast: relative error <= 2^-11
    let m = v.greater_than(f32x4::splat(1.5)); // Mask<4>: lanes 2 and 3
    assert(e[1] > 2.718 && e[1] < 2.719);
    assert(f[1] > 2.71 && f[1] < 2.73);
    assert_eq(m.count(), 2);
    return 0;
}
```

### SIMD Operations, Math Tiers, Matrix Products, and CPU Detection

- **Operations:** lane math (`min`, `max`, `abs`, `sqrt`, `fma`, saturating and wrapping forms, bit
  counts), conversions (`cast`, `widen`, `narrow`, `bitcast`), lane rearrangement (`swizzle`,
  `shuffle`, `reverse`, `interleave_low`, `compress`, `expand`), and reductions (`reduce_add`,
  `reduce_add_ordered`, `reduce_min`, `arg_max`, `simd::dot`). Floating-point reductions specify
  their evaluation order explicitly.
- **Memory operations:** `simd::load` and `simd::store` bounds-check the slice once.
  `load_masked`, `store_masked`, `gather`, and `scatter` never touch inactive lanes.
  `compress_store` writes only inside `s[start..start + N]`.
- **Three-tier vector math:** `std::simd::math` (`exp`, `log`, `pow`, `sin`, `atan2`, `erf`, ...)
  provides three bit-reproducible accuracy classes across all targets:
  - `std::simd::math` — precise (`<= 1 ULP`)
  - `std::simd::math::balanced` — balanced (`<= 3.5 ULP`)
  - `std::simd::math::fast` — fast (relative error `<= 2^-11` for `f32`, `<= 2^-22` for `f64`)
- **Matrix multiplication:** `std::simd::matrix::mul_f32`, `mul_f64`, `mul_i8`, `mul_f16`, and
  `mul_bf16` multiply row-major matrices, dispatching to SME2 kernels on Arm CPUs with SME2.
- **Backends and target-specific intrinsics:** native and C emission map portable vectors to SSE2
  through AVX-512 on `x86_64`, Neon on `aarch64`, and `simd128` on `wasm32`, falling back to
  scalar lane loops when an operation has no single instruction. Architecture-specific operations
  (AES, CRC, `sdot`, `relaxed-simd`) live in `std::simd::x86`, `std::simd::aarch64`, and
  `std::simd::wasm`.
- **CPU feature detection:** `std::cpu::detect` queries runtime hardware support
  (`detect::has(cpu::Feature::Sme2)`, `detect::has_level(cpu::Level::V3)`).
  `@target_feature([..])` enables extra ISA features for a single function; calling it from outside
  a matching feature context requires `unsafe` after a runtime check.

### `std::math` (GLM 1.1 Port and Fused Large Matrices)

`import std::math::all as *;` imports a port of GLM 1.1 (MIT license, `std/math/LICENSE`):

- Fixed-size types: `Vec<T, N>`, `Mat<T, C, R>`, `Quat<T>`, `DualQuat<T>`, with aliases (`vec3`,
  `vec4`, `mat4`, `dvec2`, `ivec4`, ...). Element types accept built-in numbers, `Int<N>`,
  `UInt<N>`, and `Float<E, F>`.
- Transforms, projections, noise, color spaces, packing, easing, splines, and random numbers.
- `std::math::fused` adds dynamically sized `LargeVec<T>` and `LargeMat<T>` whose floating-point
  products fuse and dispatch to SME tiles when available.

```superc
import std::math::all as *;

fn main() i32 {
    let model = translate(mat4::identity(), vec3::new(2.0, 0.0, 0.0));
    let p = model * vec4::new(1.0, 1.0, 1.0, 1.0);
    assert_eq(p.x(), 3.0);
    assert_eq(p.y(), 1.0);
    let a = LargeMat::<f32>::identity(8);
    let b = LargeMat::<f32>::identity(8);
    let c = a * b;
    assert_eq(c.get(0, 0), 1.0);
    assert_eq(c.get(0, 1), 0.0);
    return 0;
}
```

## Concurrency (`std::parallel`)

The `std::parallel` modules layer an M:N coroutine scheduler, channels, async I/O, and data
parallelism over OS threads.

```superc
import std::parallel::atomics as *;
import std::parallel::channel as *;
import std::parallel::runtime as runtime;

fn main() i32 {
    let ch = Channel::<i32>::bounded(8);
    let rx = ch.receiver();
    for i in 0..4 {
        let tx = ch.sender();
        launch || {
            let _ = tx.send(i * i);
        };
    }
    let mut sum = 0;
    for _ in 0..4 {
        sum += rx.recv().unwrap_or(0);
    }

    let total = Atomic::<u64>::new(0);
    let t = &total;
    parallel for i in 0..1000 {
        let _ = t.fetch_add(i as u64, MemoryOrder::Relaxed);
    }

    assert_eq(sum, 14);
    assert_eq(total.load(MemoryOrder::SeqCst), 499500);
    runtime::shutdown();
    return 0;
}
```

### Primitives and Semantics

- **Atomics:** `Atomic<T>` for `i32`, `i64`, `u32`, `u64`, `isize`, and `usize` with explicit
  `MemoryOrder` (`Relaxed` to `SeqCst`) on every operation, plus `fence(order)`.
- **OS threads and shared ownership:** `thread::spawn` returns a `JoinHandle<T>` (`join`,
  `is_finished`). `Arc<T>` shares ownership across threads.
- **`Send` and `Sync`:** the compiler verifies that only thread-safe values cross thread
  boundaries. Raw pointers are neither `Send` nor `Sync`. Share via `Arc<T>` and mutate through
  atomics or locks.
- **Synchronization:** `Mutex<T>`, `RwLock<T>`, `Condvar`, `Once`, `WaitGroup`, `Barrier`, and
  `Semaphore`. Lock guards unlock automatically on scope exit. Waiting coroutines park without
  blocking their OS worker thread. Timed waits and `time::sleep` are supported.
- **Channels:** `Channel::<T>::bounded(n)` and `Channel::<T>::unbounded()` produce clonable
  `sender()` and `receiver()` handles. Sends and receives support blocking, timed, and non-blocking
  forms. Receiving returns `None` once all senders close and the buffer drains; sending fails when no
  receiver remains. `Sender::close()` closes explicitly.
- **`select`:** waits on up to 16 channel operations at once and executes the first ready arm, with
  optional `timeout(d)` or `default` arms.
- **Cooperative preemption:** the compiler inserts yield checks into loops reachable from tasks
  (counted loops check once every 2048 iterations) so CPU-bound coroutines cannot starve workers.
- **Async I/O:** `net::TcpStream` and UDP sockets support IPv4 and IPv6 across platform backends:
  - macOS and iOS: `kqueue` readiness reactor plus blocking pool for files.
  - Linux and Android: per-worker `io_uring` completion rings with automatic fallback to `epoll`.
  - Windows: overlapped `IOCP` with fallback to `WSAPoll`.
  - `std::parallel::ring` exposes `AsyncFile` and batched `IoBatch` file I/O.
  - `bind`, `connect`, `accept`, and UDP operations return `Result<T, IoError>`; `read` and `write`
    return byte counts (`0` on peer close, negative on error). `io::wait_readable` and
    `io::wait_writable` park on raw descriptors. WASI has no sockets.
- **Blocking calls:** `blocking::call` (or `@blocking` on an `extern "C"` function) runs blocking
  work on a dedicated thread pool. Panic messages include the task ID, `SC_TASK_TRACE=1` traces
  scheduler events, and `runtime::live_tasks()` reports unfinished tasks.
- **Data parallelism:** `parallel for i in a..b { .. }`, `parallel::range`, `each`, `each_mut`,
  `chunks_mut`, `reduce`, and `sections` partition work across cores and join before returning.
  `_with` variants accept `parallel::Options` (`Static`, `Dynamic`, or `Guided` schedule and grain
  size). The compiler rejects closures that could race. (For compile-time unrolling, use
  `inline for`.)
- **`launch` coroutines:** `launch || { ... };` schedules a task on the work-stealing worker pool
  (one OS thread per CPU by default; configure with `runtime::set_worker_count(n)`). Each task gets
  a guarded 256 KiB stack (`runtime::set_stack_size`). Launched tasks cannot borrow local stack
  data from their caller and may capture only `Send` values.
- **Cancellation:** `task::CancelSource`, `CancelToken::bind_current()`, and `task::TaskGroup`
  (`spawn`, `join`) support structured cancellation. Interruptible operations use the `_c` forms:
  `lock_c`, `read_c`, `write_c`, and `blocking::call_c`.
- **Shutdown protocol:** programs using `launch` or data parallelism must call
  `runtime::shutdown()` before `main` returns (call `blocking::shutdown()` and `io::shutdown()`
  first when used). `runtime::shutdown()` cancels live tasks, waits up to 1 second for cleanup, and
  aborts if a task fails to stop; `runtime::try_shutdown(..)` returns a `ShutdownResult` instead.
- **Lock-order checking, deadlock detection, and deterministic replay:** build with
  `lockdep = true` and run with `SC_LOCK_ORDER=1` (or `fatal`) to detect lock-order inversions at
  run time. Set `SC_DEADLOCK_DETECT=1` to detect coroutine wait cycles. Use
  `runtime::set_deterministic(seed)`, `SC_SCHED_SEED`, or `SC_TASK_SEED` to replay schedules
  deterministically.
