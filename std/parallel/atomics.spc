// Typed atomic integer cells (`Atomic<T>`) and standalone memory fences (`fence`).
// Wraps compiler atomic intrinsics (`ffi/atomic.spc`) over `UnsafeCell<T>` with explicit
// [`MemoryOrder`] semantics; `Atomic<T>` has identical size to `T` and is `Send + Sync`.
import atomic;

/// Memory ordering constraint for atomic operations and [`fence`].
///
/// Discriminants match the runtime wire codes (`order as i32`). Passing an invalid order for an
/// operation (`Release`/`AcqRel` on load or CAS failure; `Acquire`/`AcqRel` on store) panics.
pub enum MemoryOrder {
    Relaxed, /// atomicity only, no cross-memory ordering
    Acquire, /// prevents subsequent accesses from moving before this load/RMW
    Release, /// prevents prior accesses from moving after this store/RMW
    AcqRel, /// combined Acquire and Release semantics on an RMW
    SeqCst, /// single global total order across all SeqCst operations
}

/// Low-level atomic operations implemented for built-in integer scalars (`i32`, `i64`, `u32`, `u64`,
/// `usize`, `isize`).
pub interface AtomicOps {
    /// Load atomically using wire ordering code `mo`.
    fn atomic_load(p: *const Self, mo: i32) Self;
    /// Store `v` atomically using wire ordering code `mo`.
    fn atomic_store(p: *mut Self, v: Self, mo: i32);
    /// Atomically replace `*p` with `v` and return the previous value.
    fn atomic_swap(p: *mut Self, v: Self, mo: i32) Self;
    /// Atomically add `v` to `*p` and return the previous value.
    fn atomic_add(p: *mut Self, v: Self, mo: i32) Self;
    /// Atomically subtract `v` from `*p` and return the previous value.
    fn atomic_sub(p: *mut Self, v: Self, mo: i32) Self;
    /// Atomically bitwise-AND `v` into `*p` and return the previous value.
    fn atomic_and(p: *mut Self, v: Self, mo: i32) Self;
    /// Atomically bitwise-OR `v` into `*p` and return the previous value.
    fn atomic_or(p: *mut Self, v: Self, mo: i32) Self;
    /// Atomically bitwise-XOR `v` into `*p` and return the previous value.
    fn atomic_xor(p: *mut Self, v: Self, mo: i32) Self;
    /// Compare-and-swap `*p` from `expected` to `desired`, returning `true` on exchange.
    fn atomic_cas(p: *mut Self, expected: Self, desired: Self, weak: bool, so: i32, fo: i32) bool;
}

extend i32 as AtomicOps {
    fn atomic_load(p: *const i32, mo: i32) i32 {
        return unsafe atomic::load_i32(p, mo);
    }
    fn atomic_store(p: *mut i32, v: i32, mo: i32) {
        unsafe atomic::store_i32(p, v, mo);
    }
    fn atomic_swap(p: *mut i32, v: i32, mo: i32) i32 {
        return unsafe atomic::swap_i32(p, v, mo);
    }
    fn atomic_add(p: *mut i32, v: i32, mo: i32) i32 {
        return unsafe atomic::add_i32(p, v, mo);
    }
    fn atomic_sub(p: *mut i32, v: i32, mo: i32) i32 {
        return unsafe atomic::sub_i32(p, v, mo);
    }
    fn atomic_and(p: *mut i32, v: i32, mo: i32) i32 {
        return unsafe atomic::and_i32(p, v, mo);
    }
    fn atomic_or(p: *mut i32, v: i32, mo: i32) i32 {
        return unsafe atomic::or_i32(p, v, mo);
    }
    fn atomic_xor(p: *mut i32, v: i32, mo: i32) i32 {
        return unsafe atomic::xor_i32(p, v, mo);
    }
    fn atomic_cas(p: *mut i32, expected: i32, desired: i32, weak: bool, so: i32, fo: i32) bool {
        return unsafe atomic::cas_i32(p, expected, desired, weak, so, fo);
    }
}

extend i64 as AtomicOps {
    fn atomic_load(p: *const i64, mo: i32) i64 {
        return unsafe atomic::load_i64(p, mo);
    }
    fn atomic_store(p: *mut i64, v: i64, mo: i32) {
        unsafe atomic::store_i64(p, v, mo);
    }
    fn atomic_swap(p: *mut i64, v: i64, mo: i32) i64 {
        return unsafe atomic::swap_i64(p, v, mo);
    }
    fn atomic_add(p: *mut i64, v: i64, mo: i32) i64 {
        return unsafe atomic::add_i64(p, v, mo);
    }
    fn atomic_sub(p: *mut i64, v: i64, mo: i32) i64 {
        return unsafe atomic::sub_i64(p, v, mo);
    }
    fn atomic_and(p: *mut i64, v: i64, mo: i32) i64 {
        return unsafe atomic::and_i64(p, v, mo);
    }
    fn atomic_or(p: *mut i64, v: i64, mo: i32) i64 {
        return unsafe atomic::or_i64(p, v, mo);
    }
    fn atomic_xor(p: *mut i64, v: i64, mo: i32) i64 {
        return unsafe atomic::xor_i64(p, v, mo);
    }
    fn atomic_cas(p: *mut i64, expected: i64, desired: i64, weak: bool, so: i32, fo: i32) bool {
        return unsafe atomic::cas_i64(p, expected, desired, weak, so, fo);
    }
}

extend u32 as AtomicOps {
    fn atomic_load(p: *const u32, mo: i32) u32 {
        return unsafe atomic::load_u32(p, mo);
    }
    fn atomic_store(p: *mut u32, v: u32, mo: i32) {
        unsafe atomic::store_u32(p, v, mo);
    }
    fn atomic_swap(p: *mut u32, v: u32, mo: i32) u32 {
        return unsafe atomic::swap_u32(p, v, mo);
    }
    fn atomic_add(p: *mut u32, v: u32, mo: i32) u32 {
        return unsafe atomic::add_u32(p, v, mo);
    }
    fn atomic_sub(p: *mut u32, v: u32, mo: i32) u32 {
        return unsafe atomic::sub_u32(p, v, mo);
    }
    fn atomic_and(p: *mut u32, v: u32, mo: i32) u32 {
        return unsafe atomic::and_u32(p, v, mo);
    }
    fn atomic_or(p: *mut u32, v: u32, mo: i32) u32 {
        return unsafe atomic::or_u32(p, v, mo);
    }
    fn atomic_xor(p: *mut u32, v: u32, mo: i32) u32 {
        return unsafe atomic::xor_u32(p, v, mo);
    }
    fn atomic_cas(p: *mut u32, expected: u32, desired: u32, weak: bool, so: i32, fo: i32) bool {
        return unsafe atomic::cas_u32(p, expected, desired, weak, so, fo);
    }
}

extend u64 as AtomicOps {
    fn atomic_load(p: *const u64, mo: i32) u64 {
        return unsafe atomic::load_u64(p, mo);
    }
    fn atomic_store(p: *mut u64, v: u64, mo: i32) {
        unsafe atomic::store_u64(p, v, mo);
    }
    fn atomic_swap(p: *mut u64, v: u64, mo: i32) u64 {
        return unsafe atomic::swap_u64(p, v, mo);
    }
    fn atomic_add(p: *mut u64, v: u64, mo: i32) u64 {
        return unsafe atomic::add_u64(p, v, mo);
    }
    fn atomic_sub(p: *mut u64, v: u64, mo: i32) u64 {
        return unsafe atomic::sub_u64(p, v, mo);
    }
    fn atomic_and(p: *mut u64, v: u64, mo: i32) u64 {
        return unsafe atomic::and_u64(p, v, mo);
    }
    fn atomic_or(p: *mut u64, v: u64, mo: i32) u64 {
        return unsafe atomic::or_u64(p, v, mo);
    }
    fn atomic_xor(p: *mut u64, v: u64, mo: i32) u64 {
        return unsafe atomic::xor_u64(p, v, mo);
    }
    fn atomic_cas(p: *mut u64, expected: u64, desired: u64, weak: bool, so: i32, fo: i32) bool {
        return unsafe atomic::cas_u64(p, expected, desired, weak, so, fo);
    }
}

extend usize as AtomicOps {
    fn atomic_load(p: *const usize, mo: i32) usize {
        return unsafe atomic::load_usize(p, mo);
    }
    fn atomic_store(p: *mut usize, v: usize, mo: i32) {
        unsafe atomic::store_usize(p, v, mo);
    }
    fn atomic_swap(p: *mut usize, v: usize, mo: i32) usize {
        return unsafe atomic::swap_usize(p, v, mo);
    }
    fn atomic_add(p: *mut usize, v: usize, mo: i32) usize {
        return unsafe atomic::add_usize(p, v, mo);
    }
    fn atomic_sub(p: *mut usize, v: usize, mo: i32) usize {
        return unsafe atomic::sub_usize(p, v, mo);
    }
    fn atomic_and(p: *mut usize, v: usize, mo: i32) usize {
        return unsafe atomic::and_usize(p, v, mo);
    }
    fn atomic_or(p: *mut usize, v: usize, mo: i32) usize {
        return unsafe atomic::or_usize(p, v, mo);
    }
    fn atomic_xor(p: *mut usize, v: usize, mo: i32) usize {
        return unsafe atomic::xor_usize(p, v, mo);
    }
    fn atomic_cas(p: *mut usize, expected: usize, desired: usize, weak: bool, so: i32, fo: i32) bool {
        return unsafe atomic::cas_usize(p, expected, desired, weak, so, fo);
    }
}

extend isize as AtomicOps {
    fn atomic_load(p: *const isize, mo: i32) isize {
        return unsafe atomic::load_isize(p, mo);
    }
    fn atomic_store(p: *mut isize, v: isize, mo: i32) {
        unsafe atomic::store_isize(p, v, mo);
    }
    fn atomic_swap(p: *mut isize, v: isize, mo: i32) isize {
        return unsafe atomic::swap_isize(p, v, mo);
    }
    fn atomic_add(p: *mut isize, v: isize, mo: i32) isize {
        return unsafe atomic::add_isize(p, v, mo);
    }
    fn atomic_sub(p: *mut isize, v: isize, mo: i32) isize {
        return unsafe atomic::sub_isize(p, v, mo);
    }
    fn atomic_and(p: *mut isize, v: isize, mo: i32) isize {
        return unsafe atomic::and_isize(p, v, mo);
    }
    fn atomic_or(p: *mut isize, v: isize, mo: i32) isize {
        return unsafe atomic::or_isize(p, v, mo);
    }
    fn atomic_xor(p: *mut isize, v: isize, mo: i32) isize {
        return unsafe atomic::xor_isize(p, v, mo);
    }
    fn atomic_cas(p: *mut isize, expected: isize, desired: isize, weak: bool, so: i32, fo: i32) bool {
        return unsafe atomic::cas_isize(p, expected, desired, weak, so, fo);
    }
}

/// Thread-safe atomic integer cell providing interior mutability through `&self`.
@no_const
pub struct Atomic<T: AtomicOps> {
    cell: UnsafeCell<T>,
}

// Safety: every access to `cell` goes through an atomic hardware operation.
unsafe extend<T: AtomicOps + Send> Atomic<T> as Send {}

unsafe extend<T: AtomicOps + Send> Atomic<T> as Sync {}

extend<T: AtomicOps> Atomic<T> {
    /// Create an atomic cell initialized to `v`.
    pub fn new(v: T) Atomic<T> {
        return Atomic::<T> { cell: UnsafeCell::<T>::new(v) };
    }
    /// Atomically load the current value with ordering `order`.
    ///
    /// Panics: `order` is `Release` or `AcqRel`.
    pub fn load(self: &Atomic<T>, order: MemoryOrder) T {
        return T::atomic_load(self.cell.get(), order as i32);
    }
    /// Atomically store `v` with ordering `order`.
    ///
    /// Panics: `order` is `Acquire` or `AcqRel`.
    pub fn store(self: &Atomic<T>, v: T, order: MemoryOrder) {
        T::atomic_store(self.cell.get(), v, order as i32);
    }
    /// Atomically replace the stored value with `v` and return the previous value.
    pub fn swap(self: &Atomic<T>, v: T, order: MemoryOrder) T {
        return T::atomic_swap(self.cell.get(), v, order as i32);
    }
    /// Atomically add `v` and return the previous value.
    pub fn fetch_add(self: &Atomic<T>, v: T, order: MemoryOrder) T {
        return T::atomic_add(self.cell.get(), v, order as i32);
    }
    /// Atomically subtract `v` and return the previous value.
    pub fn fetch_sub(self: &Atomic<T>, v: T, order: MemoryOrder) T {
        return T::atomic_sub(self.cell.get(), v, order as i32);
    }
    /// Atomically bitwise-AND `v` into the value and return the previous value.
    pub fn fetch_and(self: &Atomic<T>, v: T, order: MemoryOrder) T {
        return T::atomic_and(self.cell.get(), v, order as i32);
    }
    /// Atomically bitwise-OR `v` into the value and return the previous value.
    pub fn fetch_or(self: &Atomic<T>, v: T, order: MemoryOrder) T {
        return T::atomic_or(self.cell.get(), v, order as i32);
    }
    /// Atomically bitwise-XOR `v` into the value and return the previous value.
    pub fn fetch_xor(self: &Atomic<T>, v: T, order: MemoryOrder) T {
        return T::atomic_xor(self.cell.get(), v, order as i32);
    }
    /// Atomically store `desired` if the current value equals `expected`, returning `true` on swap.
    ///
    /// Strong form: never fails spuriously.
    /// Panics: `failure` is `Release` or `AcqRel`.
    pub fn compare_exchange(self: &Atomic<T>, expected: T, desired: T, success: MemoryOrder, failure: MemoryOrder) bool {
        return T::atomic_cas(self.cell.get(), expected, desired, false, success as i32, failure as i32);
    }
    /// Weak compare-and-exchange that may fail spuriously on LL/SC architectures; use inside a retry loop.
    ///
    /// Panics: `failure` is `Release` or `AcqRel`.
    pub fn compare_exchange_weak(self: &Atomic<T>, expected: T, desired: T, success: MemoryOrder, failure: MemoryOrder) bool {
        return T::atomic_cas(self.cell.get(), expected, desired, true, success as i32, failure as i32);
    }
}

/// Emit a standalone memory fence with ordering `order`.
pub fn fence(order: MemoryOrder) {
    atomic::fence(order as i32);
}
