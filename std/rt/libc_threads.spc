// WASI-threads assembly primitives loaded only when compiling for WebAssembly with `+atomics`.
// Overrides the weak non-atomic stubs in `std::rt::libc` with real `wasi:thread-spawn`,
// `memory.atomic.wait32`, `memory.atomic.notify`, `atomic.fence`, and `wasi_thread_start`.
@platform(wasm)
asm(M"(.functype sc_wasi_thread_spawn (i32) -> (i32)
.import_module sc_wasi_thread_spawn, wasi
.import_name sc_wasi_thread_spawn, thread-spawn
.functype __wasm_init_tls (i32) -> ()
.functype sc_wasi_thread_entry (i32, i32) -> ()
.globl sc_wasm_thread_spawn
.type sc_wasm_thread_spawn,@function
sc_wasm_thread_spawn:
.functype sc_wasm_thread_spawn (i32) -> (i32)
local.get 0
call sc_wasi_thread_spawn
end_function
.globl sc_wasm_wait32
.type sc_wasm_wait32,@function
sc_wasm_wait32:
.functype sc_wasm_wait32 (i32, i32, i64) -> (i32)
local.get 0
local.get 1
local.get 2
memory.atomic.wait32 0
end_function
.globl sc_wasm_notify
.type sc_wasm_notify,@function
sc_wasm_notify:
.functype sc_wasm_notify (i32, i32) -> (i32)
local.get 0
local.get 1
memory.atomic.notify 0
end_function
.globl sc_wasm_fence
.type sc_wasm_fence,@function
sc_wasm_fence:
.functype sc_wasm_fence () -> ()
atomic.fence
end_function
.globl wasi_thread_start
.type wasi_thread_start,@function
wasi_thread_start:
.functype wasi_thread_start (i32, i32) -> ()
local.get 1
i32.load 0
global.set __stack_pointer
local.get 1
i32.load 4
call __wasm_init_tls
local.get 0
local.get 1
call sc_wasi_thread_entry
local.get 1
i32.const 1
i32.atomic.store 8
local.get 1
i32.const 8
i32.add
i32.const -1
memory.atomic.notify 0
drop
end_function
)");
