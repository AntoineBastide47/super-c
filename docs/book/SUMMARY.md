# The Super-C Book

Welcome to **The Super-C Book**: the complete, hands-on guide to writing fast, memory-safe, compile-time-verified systems software in Super-C without losing your mind or your weekends to undefined behavior.

Every runnable code block in this book is compiled and executed by `super-c doc --test`. Hit **Run** on any snippet to execute it inline and see its output right below the code, or click **Edit** to open it in the browser playground, tweak it, and inspect its LIR and native assembly.

---

## Part I: Foundations

- **Chapter 1: Getting Started**
  - [1.1 Installation and Toolchain](01-getting-started/01-installation.md)
  - [1.2 Hello, World!](01-getting-started/02-hello-world.md)
  - [1.3 Projects with build.toml](01-getting-started/03-build-toml.md)
- **Chapter 2: Project 1: A Small CLI Program**
  - [2.1 Reading Input and Arguments](02-project-cli/01-reading-input.md)
  - [2.2 Loops, switch, and Error Handling](02-project-cli/02-loops-switch-errors.md)
  - [2.3 Splitting Logic into Functions](02-project-cli/03-functions.md)
  - [2.4 Testing and Formatting the Program](02-project-cli/04-testing-and-formatting.md)
- **Chapter 3: Core Programming Concepts**
  - [3.1 Variables, Mutability, and Shadowing](03-core-concepts/01-variables-and-mutability.md)
  - [3.2 Scalar Types, Literals, and Conversions](03-core-concepts/02-scalar-types.md)
  - [3.3 Functions, Parameters, and Return Values](03-core-concepts/03-functions.md)
  - [3.4 Control Flow](03-core-concepts/04-control-flow.md)
  - [3.5 Local Type Inference and Numeric Rules](03-core-concepts/05-type-inference.md)
- **Chapter 4: Composite Data and Pattern Matching**
  - [4.1 Structs, Layout, and extend Methods](04-composite-data/01-structs-and-methods.md)
  - [4.2 Enums, Payloads, and Exhaustive switch](04-composite-data/02-enums-and-switch.md)
  - [4.3 Tuples, Unions, Pattern Types, and Aliases](04-composite-data/03-tuples-unions-aliases.md)
  - [4.4 Slices, Arrays, Strings, and Matchertext](04-composite-data/04-slices-arrays-strings.md)

## Part II: Ownership, Abstraction, and Architecture

- **Chapter 5: Ownership, Borrowing, and Lifetimes**
  - [5.1 RAII, Moves, and Copy](05-ownership/01-raii-moves-copy.md)
  - [5.2 Shared and Mutable Borrows](05-ownership/02-borrowing.md)
  - [5.3 Slices, Views, and Aliasing Rules](05-ownership/03-slices-and-aliasing.md)
  - [5.4 Lifetimes in Functions and Structs](05-ownership/04-lifetimes.md)
  - [5.5 Drop Semantics, defer, and Leak Checking](05-ownership/05-drop-defer-leaks.md)
- **Chapter 6: Modules, Packages, and Visibility**
  - [6.1 Files, Directory Modules, and import](06-modules/01-modules-and-imports.md)
  - [6.2 Visibility (pub, pub(package), pub(module))](06-modules/02-visibility.md)
  - [6.3 Structuring Multi-Module Projects and Libraries](06-modules/03-project-structure.md)
- **Chapter 7: Error Handling and Collections**
  - [7.1 Option<T> and Result<T, E>](07-errors-and-collections/01-option-and-result.md)
  - [7.2 Vector<T>, Map<K, V>, and Set<T>](07-errors-and-collections/02-vector-map-set.md)
  - [7.3 Lazy Iterators and Transformations](07-errors-and-collections/03-iterators.md)
  - [7.4 Custom Allocators](07-errors-and-collections/04-allocators.md)
- **Chapter 8: Generics, Interfaces, and Polymorphism**
  - [8.1 Generics and Const Generics](08-generics-and-interfaces/01-generics-and-const-generics.md)
  - [8.2 Interfaces, Bounds, and @derive](08-generics-and-interfaces/02-interfaces-and-derive.md)
  - [8.3 Keyed Extends, Blanket Conformances, and Operators](08-generics-and-interfaces/03-extends-and-operators.md)
  - [8.4 Closures and Function Types](08-generics-and-interfaces/04-closures-and-fn-types.md)
  - [8.5 Dynamic Dispatch (dyn) vs Monomorphization](08-generics-and-interfaces/05-dynamic-dispatch.md)
- **Chapter 9: Testing, Documentation, and Tooling**
  - [9.1 Unit Tests, Fixtures, and Benchmarks](09-testing-and-tooling/01-testing.md)
  - [9.2 Doc Comments, super-c doc, and Doc-Tests](09-testing-and-tooling/02-documentation.md)
  - [9.3 Static Analysis: lint, audit, and hotspot](09-testing-and-tooling/03-lint-audit-hotspot.md)
  - [9.4 Inspecting LIR and Assembly with super-c inspect](09-testing-and-tooling/04-inspect-lir-asm.md)
  - [9.5 Profiling Workflow: hotspot, inspect, and bench](09-testing-and-tooling/05-profiling-workflow.md)

## Part III: Super-C's Systems Superpowers

- **Chapter 10: Compile-Time Evaluation and Conditional Compilation**
  - [10.1 const fn and Compile-Time Computation](10-compile-time/01-const-fn.md)
  - [10.2 Target Selection (@platform, @arch, @when)](10-compile-time/02-conditional-compilation.md)
  - [10.3 Compile-Time Reflection and Generative Types](10-compile-time/03-reflection.md)
- **Chapter 11: Contracts and Compile-Time Proofs**
  - [11.1 Preconditions, Postconditions, and Loop Invariants](11-contracts-and-proofs/01-contracts-and-invariants.md)
  - [11.2 Termination, @prove_exhaustive, and panics if](11-contracts-and-proofs/02-termination-and-exhaustive.md)
  - [11.3 Struct Invariants and Verified APIs](11-contracts-and-proofs/03-struct-invariants.md)
  - [11.4 Ghost Code: spec fn, lemma, calc, and Seq](11-contracts-and-proofs/04-ghost-code-and-specs.md)
  - [11.5 Proved Heap Ownership (owns and @counter)](11-contracts-and-proofs/05-heap-proofs.md)
- **Chapter 12: Concurrency and Parallelism**
  - [12.1 launch Coroutines and the M:N Scheduler](12-concurrency/01-launch-coroutines.md)
  - [12.2 Channels and select](12-concurrency/02-channels-and-select.md)
  - [12.3 Shared State: Arc, Mutex, RwLock, Send, and Sync](12-concurrency/03-shared-state.md)
  - [12.4 Data Parallelism (std::parallel)](12-concurrency/04-data-parallelism.md)
  - [12.5 Async I/O, Cancellation, and Shutdown](12-concurrency/05-async-io-and-cancellation.md)
- **Chapter 13: Portable SIMD and Performance**
  - [13.1 Simd<T, N> and Mask<N> Basics](13-simd-and-performance/01-simd-and-masks.md)
  - [13.2 Vector Math, Reductions, and Masking](13-simd-and-performance/02-vector-math-and-masking.md)
  - [13.3 Runtime Dispatch (@target_feature and detect)](13-simd-and-performance/03-runtime-dispatch.md)
  - [13.4 Verifying and Measuring SIMD Performance](13-simd-and-performance/04-verifying-simd-codegen.md)
- **Chapter 14: Unsafe Super-C, Raw Pointers, and Constant-Time Code**
  - [14.1 Raw Pointers, unsafe, and @unsafe](14-unsafe-and-crypto/01-raw-pointers-and-unsafe.md)
  - [14.2 Atomics and Memory Ordering](14-unsafe-and-crypto/02-atomics.md)
  - [14.3 Inline and Module-Level Assembly](14-unsafe-and-crypto/03-inline-assembly.md)
  - [14.4 Constant-Time Cryptography (Secret and @constant_time)](14-unsafe-and-crypto/04-constant-time-crypto.md)
- **Chapter 15: C Interoperability and Targets**
  - [15.1 extern "C" Blocks, Headers, and @link](15-c-ffi-and-targets/01-extern-and-link.md)
  - [15.2 str vs C Strings, Opaque Types, and ffi/ Modules](15-c-ffi-and-targets/02-strings-opaque-ffi.md)
  - [15.3 Generating Bindings with bindgen](15-c-ffi-and-targets/03-bindgen.md)
  - [15.4 Cross-Compilation, WebAssembly, and --emit-c](15-c-ffi-and-targets/04-cross-wasm-and-c11.md)

## Part IV: For the Compiler Nerds

- **Chapter 16: Inside the Super-C Compiler**
  - [16.1 The Pipeline: Dense Arenas, Core IR, the Freeze Contract, and Zero LLVM](16-for-the-compiler-nerds/01-pipeline-and-ir.md)
  - [16.2 How the LIR Optimizer Turns Safe Code Into Bare Metal](16-for-the-compiler-nerds/02-lir-optimizer.md)
  - [16.3 Native Codegen, Greedy RA, Custom ABIs, and the Built-In Linker](16-for-the-compiler-nerds/03-native-codegen-and-linker.md)
  - [16.4 Caches, Determinism, Standalone LIR, Validation, and the Fixpoint](16-for-the-compiler-nerds/04-caches-determinism-and-fixpoint.md)

## Part V: Capstone & Appendices

- **Chapter 17: Project 2: A Verified, Concurrent, SIMD-Accelerated Log Scanner**
  - [17.1 A Proved Core with Contracts and Custom Allocators](17-project-verified-simd/01-checked-core.md)
  - [17.2 Fanning Out Work with launch and Channels](17-project-verified-simd/02-parallel-pipeline.md)
  - [17.3 Vectorizing the Hot Loop and Inspecting Assembly](17-project-verified-simd/03-simd-and-inspection.md)
- **Chapter 18: Reference: CLI, Environment Variables, and Compiler API**
  - [18.1 CLI, Build System, Targets, and Emitted C](18-reference/01-cli-and-build.md)
  - [18.2 Environment Variables](18-reference/02-env-vars.md)
  - [18.3 Super-C Compiler API and SDK](18-reference/03-compiler-api.md)
- **Appendices**
  - [Appendix A: Keywords, Operators, and Syntax Cheatsheet](appendices/appendix-a-syntax.md)
  - [Appendix B: Attributes Reference](appendices/appendix-b-attributes.md)
  - [Appendix C: Coming to Super-C from C, C++, and Rust](appendices/appendix-c-migration.md)
